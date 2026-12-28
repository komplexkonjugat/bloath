import Oath.BIR.Generic.Immutable

/- Keep the scalar agreement and the original borrowed bindings separate.
   Binding an observation shifts only the scalar inputs. A loop transfer
   simultaneously snapshots the live scalar cells and restores captures. -/
namespace Oath.BIR.Generic.Immutable
open Loops (Word Cond Item Store)
open Recursion (extend)
set_option backward.match.sparseCases false

def Borrowed (p : Main) (xs : Views) (u : State) :=
  ∀ i extent, V31.nth p.params i = some (.view extent) →
    u.frame.get (.slot i) = some (.slice 32 (xs i)) ∧
    represented (xs i) = true ∧ (xs i).length < 2^64 ∧
    (extent = none ∨ extent = some (xs i).length)

def immutable (p : Main) (op : Action) :=
  (List.range p.params.length).all fun j =>
    !((V31.nth p.params j).any borrowed) || Loops.keeps j op

theorem Borrowed.stable (h : Borrowed p xs u) (safe : immutable p op = true)
    (step : Loops.Stable op u v) : Borrowed p xs v := by
  intro i e atSlot
  have mem := List.mem_range.mpr (nth_mem atSlot).1
  have keep := List.all_eq_true.mp safe i mem
  have view : borrowed (.view e) = true := rfl
  simp only [atSlot,Option.any_some,view,Bool.not_true,Bool.false_or] at keep
  rw [step i keep]
  exact h i e atSlot

theorem Borrowed.write (h : Borrowed p xs u) (d n) : Borrowed p xs (write u d n) := by
  intro i e atSlot
  rw [(write_frame u d n).2.2.2.2.2 _ (by nofun)]
  exact h i e atSlot

def initial (p : Main) : Store :=
  ⟨0,0,fun
    | .reg _ => none
    | .slot j => do
      let t ← V31.nth p.params j
      if borrowed t then none else some (.num t (.input j))⟩

theorem initial_sound (ty : xs.map Arg.ty = p.params) (ok : xs.all Arg.valid = true) :
    Loops.Agrees p.layout (scalars xs) emptyValues (initial p) (state xs) ∧
    Borrowed p (views xs) (state xs) := by
  have valid (j : Nat) (a : Arg) (e : V31.nth xs j = some a) :=
    List.all_eq_true.mp ok a (nth_mem e).2
  constructor
  · refine ⟨rfl,rfl,?_⟩
    intro j v read
    cases j with
    | reg => contradiction
    | slot j =>
      simp only [initial,← ty,nth_map] at read
      cases found : V31.nth xs j with
      | none => rw [found] at read; contradiction
      | some a =>
        rw [found] at read
        have small := valid j a found
        cases a <;> cases read <;>
          simp only [Item.Valid,Word.eval,scalars,found,Option.map_some,Option.getD_some,
            state,Item.datum] <;> exact ⟨of_decide_eq_true small,rfl⟩
  · intro j e read
    rw [← ty,nth_map] at read
    obtain ⟨a,found,kind⟩ := Option.map_eq_some_iff.mp read
    have small := valid j a found
    cases a <;> cases kind
    simp only [views,state,found,Option.map_some,Option.getD_some,Arg.datum,Arg.elements]
    obtain ⟨h,extent⟩ := Bool.and_eq_true_iff.mp small
    obtain ⟨words,len⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨trivial,words,of_decide_eq_true len,?_⟩
    cases e with
    | none => exact .inl rfl
    | some n => exact .inr (congrArg some (of_decide_eq_true extent).symm)

mutual
def liftWord : Word → Word
  | .input i => .input (i+2)
  | .field i => .field i
  | .lit n => .lit n
  | .scalar op a b => .scalar op (liftWord a) (liftWord b)
  | .load a i => .load (liftBytes a) (liftWord i)
def liftBytes : Loops.Bytes → Loops.Bytes
  | .buffer i => .buffer i
  | .fill a => .fill (liftWord a)
  | .put a i v => .put (liftBytes a) (liftWord i) (liftWord v)
end

def liftCond : Cond → Cond
  | .field i => .field i
  | .clause c => .clause (Recursion.liftPred c)
  | .scalar c a b => .scalar c (liftWord a) (liftWord b)
  | .neg c => .neg (liftCond c)

def liftItem : Item → Option Item
  | .num t a => some (.num t (liftWord a))
  | .bit c => some (.bit (liftCond c))
  | .bytes .. | .flags .. => none

def shiftFrame (f : Store) : Store := ⟨f.block,f.pc,fun j => (f.get j).bind liftItem⟩

def bindFrame (f : Store) (d : Nat) (t : Ty) :=
  (shiftFrame f).write (.reg d) (.num t (.input 0))

theorem lift_word (a : Word) : (liftWord a).eval (extend n 0 x) s = a.eval x s := by
  induction a using Word.rec (motive_2 := fun t =>
      (liftBytes t).eval (extend n 0 x) s = t.eval x s) <;>
    simp only [liftWord,liftBytes,Word.eval,Loops.Bytes.eval, *] <;> rfl

theorem lift_cond (c : Cond) : (liftCond c).eval (extend n 0 x) s = c.eval x s := by
  induction c <;> simp only [liftCond,Cond.eval,Recursion.lifted_pred,lift_word, *]

theorem bind_sound (h : Loops.Agrees l x s f u) (small : n < 2^t.bits) (d : Nat) :
    Loops.Agrees l (extend n 0 x) s (bindFrame f d t) (write u d n) := by
  have prev : Loops.Agrees l (extend n 0 x) s (shiftFrame f) u := by
    refine ⟨h.here,h.top,?_⟩
    intro j v read
    obtain ⟨a,old,eq⟩ := Option.bind_eq_some_iff.mp read
    have val := h.live _ _ old
    cases a <;> cases eq <;> simp only [Item.Valid,Item.datum,lift_word,lift_cond] <;> exact val
  exact prev.write (v := .num t (.input 0)) small _ none

def snapshot (cut : Loops.Cut) (f : Store) (offset : Nat) : Option Loops.Transfer :=
  if cut.arrays.isEmpty && cut.cells.all (fun (_,k) => k matches .num _ | .bit) &&
      cut.captures.all (fun (j,i,t) => Loops.capture f (j,i+offset,t))
    then Loops.gather f cut.cells else none

local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true

theorem snapshot_sound {cut : Loops.Cut} (h : Loops.Agrees l x s f u)
    (ok : snapshot cut f offset = some xs) (outer : ∀ i, x (i+offset) = original i) :
    Loops.Agrees l original (Loops.transfer x s xs) cut.frame (u.goto cut.header) := by
  unfold snapshot at ok
  split at ok
  · next valid =>
    obtain ⟨valid,params⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨noArrays,cells⟩ := Bool.and_eq_true_iff.mp valid
    have empty := List.isEmpty_iff.mp noArrays
    refine ⟨(h.goto cut.header).here,h.top,?_⟩
    intro j v read
    cases j with
    | reg => contradiction
    | slot j =>
      simp only [Loops.Cut.frame,empty,List.lookup_nil] at read
      split at read
      · next k get =>
        cases read
        obtain ⟨a,old,rfl,value⟩ := Loops.gather_read (x := x) (s := s) ok get
        have live := h.live _ _ old
        obtain ⟨left,_,eq,_⟩ := List.lookup_eq_some_iff.mp get
        rw [eq] at cells
        have scalar := List.all_eq_true.mp cells (j,a.kind) (List.mem_append_right left (.head _))
        cases a with
        | flags | bytes => contradiction
        | _ =>
          simp only [Item.kind,Loops.Kind.variable,Item.Valid,Word.eval,Cond.eval,
            Item.datum,value,Item.value]
          exact live
      · obtain ⟨⟨i,t⟩,get,rfl⟩ := Option.map_eq_some_iff.mp read
        obtain ⟨left,_,eq,_⟩ := List.lookup_eq_some_iff.mp get
        rw [eq] at params
        have found := List.all_eq_true.mp params (j,i,t) (List.mem_append_right left (.head _))
        have old := Loops.capture_read (cs := [(j,i+offset,t)]) (f := f) (j := j)
          (i := i+offset) (t := t) (Bool.and_eq_true_iff.mpr ⟨found,rfl⟩) (by simp)
        have val := h.live _ _ old
        simp only [Item.Valid,Item.datum,Word.eval,outer] at val
        exact val
  · contradiction

end Oath.BIR.Generic.Immutable
