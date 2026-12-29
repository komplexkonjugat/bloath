import Oath.X64.NumericEmit

/- A row commits at its outgoing edge. Read the actual destination at
   that point, before another row can inspect it. Only the arithmetic
   cases below can change a canonical encoding. In particular a mask
   and a selected lane are always checked against the exact dispatcher. -/
namespace Oath.X64.Structural.Numeric
open Oath.BIR (Loc)
open Oath.BIR.Generic (FP Simd Datum Produced Paired Wide Config)
set_option backward.match.sparseCases false

def allowed (f : FP) (a b : Nat) :=
  decide (a = b ∨ (a = f.nan ∧ b < 2^f.width ∧ f.nan ≤ f.mag b))

theorem allowed_iff : allowed f a b = true ↔ Produced f a b := decide_eq_true_iff

def paired (f : FP) : List Nat → List Nat → Bool
  | [],[] => true
  | a::xs,b::ys => allowed f a b && paired f xs ys
  | _,_ => false

theorem paired_iff : paired f xs ys = true ↔ Paired (Produced f) xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil => cases ys <;> intro ok; exact .nil; contradiction
    | cons a xs ih =>
      cases ys with
      | nil => intro ok; contradiction
      | cons =>
        intro ok
        obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
        exact .cons (allowed_iff.mp h) (ih t)
  · intro h
    induction h with
    | nil => rfl
    | cons rel _ ih => exact Bool.and_eq_true_iff.mpr ⟨allowed_iff.mpr rel,ih⟩

def choices (op : FP.Op) (a b : Nat) :=
  match op.arithmetic with
  | some f => allowed f a b
  | none => decide (a = b)

theorem choices_iff {op : FP.Op} : choices op a b = true ↔ op.Choice a b := by
  unfold choices FP.Op.Choice
  cases op.arithmetic with
  | none => exact decide_eq_true_iff
  | some => exact allowed_iff

theorem clamp_exact (ok : choices (.toInt f t x) (f.toInt t.bits t.signed a) b = true) :
    b = f.toInt t.bits t.signed a := Eq.symm (choices_iff.mp ok)

def readLanes (m : ByteMap) (addr w n : Nat) :=
  (List.range n).mapM fun i => m.load (addr+i*Storage.stride w) (Storage.stride w)

def destination (p : Plan) (m : Machine) (fn : Nat) (loc : Loc) : Option Nat := do
  let home ← (← p.find fn).get loc
  return (← m.core.regs.read GP.rsp)+home.off

def lanes (m : ByteMap) (addr : Nat) (t : Simd) (op : Simd.Op) (v : Datum) : Option Datum := do
  match op with
  | .binary tag _ _ =>
    if 16 ≤ tag ∧ tag ≤ 19 then do
      let .lanes f xs := v | none
      let ys ← readLanes m addr t.format.width t.count
      guard (f = t.format ∧ paired t.format xs ys = true)
      return .lanes t.format ys
    else return v
  | .reduceAdd _ =>
    if 2 ≤ t.count then do
      let .word a := v | none
      let b ← m.load addr 8
      guard (allowed t.format a b)
      return .word b
    else return v
  | _ => return v

theorem lanes_ok (ok : lanes m addr t op v = some u) : t.Choice op v u := by
  cases op with
  | binary tag x y =>
    unfold lanes at ok
    dsimp only at ok
    split at ok
    · next range =>
      split at ok
      · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        simp only [guard] at ok
        split at ok
        · next h =>
          cases ok
          rw [h.1]
          exact .binary rfl range (paired_iff.mp h.2)
        · contradiction
      · contradiction
    · cases ok; exact .same
  | reduceAdd x =>
    unfold lanes at ok
    dsimp only at ok
    split at ok
    · next multi =>
      split at ok
      · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        simp only [guard] at ok
        split at ok
        · next h => cases ok; exact .sum rfl multi (allowed_iff.mp h)
        · contradiction
      · contradiction
    · cases ok; exact .same
  | _ => cases ok; exact .same

def commit (p : Plan) (m : Machine) (i : Config) : Option Config := do
  let (.run s,w) := i | none
  let row ← BIR.Generic.fetch p.program.code (BIR.Generic.point s)
  match row.action with
  | .fp d op =>
    let a ← op.eval s
    let b ← m.core.mem.load (← destination p m s.id d) 8
    guard (choices op a b)
    return (.run (s.write d (.word b) op.kill),w)
  | .simd d t op _ =>
    let v ← t.eval s op
    let u ← lanes m.core.mem (← destination p m s.id d) t op v
    return (.run (s.write d u op.kill),w)
  | _ => Storage.dispatched p.program i

theorem committed (ok : commit p m i = some j) : Wide p.program.code i j := by
  rcases i with ⟨c,w⟩
  cases c with
  | stop => contradiction
  | run s =>
    obtain ⟨ins,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next d op act =>
      obtain ⟨_,eval,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      simp only [guard] at ok
      split at ok
      · next h => cases ok; exact .scalar hit act eval (choices_iff.mp h)
      · contradiction
    · next d t op _ act =>
      obtain ⟨_,eval,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,choice,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact .lanes hit act eval (lanes_ok choice)
    · obtain ⟨⟨_,step⟩,all⟩ := tick (Storage.dispatch_ok ok).1
      exact .canonical (all _ step ▸ step)

def represents (p : Plan) (m : ByteMap) (sp : Nat) (home : Storage.Place) : Datum → Bool
  | .lanes f xs =>
    decide (home.fmt = .owned f.width xs.length ∧
      readLanes m (sp+home.off) f.width xs.length = some xs)
  | .slice 1 xs =>
    decide (home.fmt = .owned 1 xs.length ∧ readLanes m (sp+home.off) 1 xs.length = some xs)
  | v => Storage.represents p.types [] m sp home v

def live (p : Plan) (m : ByteMap) (a : Activation) (get : BIR.Generic.Values) :=
  (p.find a.fn.id).any fun l => l.homes.all fun (loc,home) =>
    match get loc with
    | none => true
    | some v => represents p m a.alloc.bottom home v

theorem location {get : BIR.Generic.Values} (ok : live p m a get = true)
    (find : p.find a.fn.id = some l) (mem : (loc,home) ∈ l.homes) (value : get loc = some v) :
    represents p m a.alloc.bottom home v = true := by
  obtain ⟨_,found,hit⟩ := (Option.any_eq_true _ _).mp ok
  cases Option.some.inj (found.symm.trans find)
  have h := List.all_eq_true.mp hit _ mem
  simp only [value] at h
  exact h

theorem live_vector (ok : represents p m sp home (.lanes f xs) = true) :
    home.fmt = .owned f.width xs.length ∧
    readLanes m (sp+home.off) f.width xs.length = some xs := of_decide_eq_true ok

structure Context where
  plan : Plan
  image : Image
  binary : Binary
  signature : Signature

def suspended (ctx : Context) (m : ByteMap) (child : Activation) :
    List Activation → List (BIR.Saved Datum) → Bool
  | [],[] => true
  | a::as,c::cs =>
    let slot := child.alloc.bottom+(child.fn.frame ctx.image.program).locals
    let key := Label.resume ⟨c.id,c.frame.block,c.frame.pc⟩
    a.fn.id == c.id && slot+8 == a.alloc.bottom &&
      (m.load slot 8).any (fun pc => decide (ctx.image.label pc = some key)) &&
      live ctx.plan m a c.frame.get && suspended ctx m a as cs
  | _,_ => false

structure Cursor extends Structural.Cursor where
  started : Bool

def cut (ctx : Context) (c : Cursor) (k : BIR.Generic.Site) :=
  match c.frames.stack,c.source.1 with
  | a::rest,.run s =>
    decide (BIR.Generic.point s = k) && a.fn.id == k.definition &&
      a.intact ctx.image.program c.machine && Storage.isolated ctx.image [] a &&
      live ctx.plan c.machine.core.mem a s.frame.get &&
      suspended ctx c.machine.core.mem a rest s.saved
  | _,_ => false

theorem at_site (ok : cut ctx c k = true) :
    ∃ a rest s, c.frames.stack = a::rest ∧ c.source.1 = .run s ∧ BIR.Generic.point s = k ∧
      a.fn.id = k.definition ∧ (a.fn.frame ctx.image.program).Compliant a.initial a.alloc c.machine ∧
      Storage.isolated ctx.image [] a = true ∧ live ctx.plan c.machine.core.mem a s.frame.get = true ∧
      suspended ctx c.machine.core.mem a rest s.saved = true := by
  unfold cut at ok
  split at ok
  · next a rest s stack src =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
    exact ⟨a,rest,s,stack,src,ok.1.1.1.1.1,ok.1.1.1.1.2,compliant ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩
  · contradiction

end Oath.X64.Structural.Numeric
