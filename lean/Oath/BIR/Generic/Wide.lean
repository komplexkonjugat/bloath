import Oath.BIR.Generic.FloatSteps
import Oath.BIR.Generic.Simd

/- The choice belongs to the instruction that produced a float. Later
   instructions read the chosen encoding from the ordinary machine.
   The environment still controls every reply to a request. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

def Quiet (f : FP) (b : Nat) := b < 2^f.width ∧ f.nan ≤ f.mag b

def Produced (f : FP) (a b : Nat) := a = b ∨ (a = f.nan ∧ Quiet f b)

theorem Produced.bounds (h : Produced f f.nan b) : f.nan ≤ b ∧ b < 2^f.width := by
  rcases h with rfl|⟨_,small,high⟩
  · exact ⟨Nat.le_refl _,by cases f <;> decide⟩
  · exact ⟨Nat.le_trans high (Nat.mod_le ..),small⟩

theorem Produced.nonzero (h : Produced f f.nan b) : 0 < b :=
  Nat.lt_of_lt_of_le (by cases f <;> decide : 0 < f.nan) h.bounds.1

theorem Produced.exact (h : Produced f a b) (other : a ≠ f.nan) : a = b :=
  h.elim id fun e => False.elim (other e.1)

theorem Produced.quiet : Produced f f.nan b ↔ Quiet f b := by
  constructor
  · rintro (rfl|⟨_,q⟩)
    · cases f <;> constructor <;> decide
    · exact q
  · exact fun q => .inr ⟨rfl,q⟩

theorem Produced.alternative (f : FP) :
    Produced f f.nan (f.nan + 1) ∧ Produced f f.nan (f.signBit + f.nan + 1) := by
  rw [Produced.quiet,Produced.quiet]
  cases f <;> exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩

def FP.Op.arithmetic : FP.Op → Option FP
  | .binary f tag .. => if 16 ≤ tag ∧ tag ≤ 19 then some f else none
  | .math f tag _ => if tag ≠ 1 then some f else none
  | .convert _ f _ => some f
  | _ => none

def FP.Op.Choice (op : FP.Op) (a b : Nat) : Prop :=
  match op.arithmetic with
  | none => a = b
  | some f => Produced f a b

theorem FP.Op.same (op : FP.Op) (a : Nat) : op.Choice a a := by
  unfold Choice
  split
  · rfl
  · exact .inl rfl

-- Even an exact canonical encoding is not a new choice point on a
-- store, reload, bitcast or sign operation.
theorem FP.Op.transport (f : FP) (x : Nat) (src : Loc) (take : Bool) (a b : Nat) :
    ((move f src take).Choice a b ↔ a = b) ∧
    ((bitcast f x).Choice a b ↔ a = b) ∧
    ((neg f x).Choice a b ↔ a = b) ∧
    ((math f 1 x).Choice a b ↔ a = b) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem FP.Op.choice_width {op : FP.Op} (got : op.eval s = some a)
    (choice : op.Choice a b) : b < 2^op.width := by
  have small := eval_width got
  unfold Choice at choice
  split at choice
  · exact choice ▸ small
  · next f h =>
    rcases choice with rfl|⟨_,quiet⟩
    · exact small
    have eq : op.width = f.width := by
      unfold arithmetic at h
      split at h
      · split at h
        · next range => cases h; exact ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le
            (Nat.le_trans range.2 (by decide : 19 ≤ 20))))
        · contradiction
      · split at h <;> cases h; rfl
      · cases h; rfl
      · contradiction
    rw [eq]; exact quiet.1

inductive Paired {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : Paired r [] []
  | cons : r a b → Paired r xs ys → Paired r (a::xs) (b::ys)

theorem Paired.length_eq {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Paired r xs ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

-- A comparison writes a mask. A select transports the chosen lane's
-- actual word. A singleton fold has performed no arithmetic at all.
inductive Simd.Choice (t : Simd) (op : Simd.Op) : Datum → Datum → Prop
  | same : Choice t op v v
  | binary (kind : op = .binary tag x y) (arithmetic : 16 ≤ tag ∧ tag ≤ 19)
      (lanes : Paired (Produced t.format) xs ys) :
      Choice t op (.lanes t.format xs) (.lanes t.format ys)
  | sum (kind : op = .reduceAdd x) (multi : 2 ≤ t.count) (result : Produced t.format a b) :
      Choice t op (.word a) (.word b)

theorem Simd.Choice.exact {t : Simd} {op : Simd.Op} (h : t.Choice op v u)
    (plain : ∀ tag x y, op = .binary tag x y → ¬ (16 ≤ tag ∧ tag ≤ 19))
    (single : ∀ x, op = .reduceAdd x → t.count < 2) : v = u := by
  cases h with
  | same => rfl
  | binary k range => exact False.elim (plain _ _ _ k range)
  | sum k multi => exact False.elim (Nat.not_lt_of_ge multi (single _ k))

theorem Simd.Choice.reduce {t : Simd} :
    t.Choice (.reduceAdd x) (.word a) (.word b) ↔
      a = b ∨ (2 ≤ t.count ∧ a = t.format.nan ∧ Quiet t.format b) := by
  constructor
  · intro h
    cases h with
    | same => exact .inl rfl
    | sum _ n result => exact result.imp_right (fun q => ⟨n,q⟩)
  · rintro (rfl|⟨multi,q⟩)
    · exact .same
    · exact .sum rfl multi (.inr q)

theorem Simd.Choice.typed {t : Simd} {op : Simd.Op} (ok : t.eval s op = some v)
    (choice : t.Choice op v u) : t.Result u op := by
  have hv := (eval_typed ok).2
  cases choice with
  | same => exact hv
  | @binary tag _ _ xs ys kind range pairs =>
    subst op
    have lt : ¬21 ≤ tag := Nat.not_le_of_lt (Nat.lt_of_le_of_lt range.2 (by decide))
    simp only [Result,ite_eq_right lt] at hv ⊢
    obtain ⟨_,eq,words⟩ := hv
    cases eq
    refine ⟨ys,rfl,pairs.length_eq.symm.trans words.1,?_⟩
    have small := words.2
    clear words ok
    induction pairs with
    | nil => exact fun _ h => nomatch h
    | cons rel _ ih =>
      intro z mem
      rcases List.mem_cons.mp mem with rfl|tail
      · rcases rel with rfl|h
        · exact small _ (.head _)
        · exact h.2.1
      · exact ih (fun a h => small a (.tail _ h)) z tail
  | sum kind _ result =>
    subst op
    obtain ⟨_,eq,small⟩ := hv
    cases eq
    rcases result with rfl|h
    · exact ⟨_,rfl,small⟩
    · exact ⟨_,rfl,h.2.1⟩

-- Only a successful evaluation can add a successor. Memory, history,
-- scope, destinations and consumption come from the original operation.
inductive Wide (p : Code) : Config → Config → Prop
  | canonical : Step (dispatch p) i j → Wide p i j
  | scalar (hit : fetch p (point s) = some i) (act : i.action = .fp d op)
      (ok : op.eval s = some a) (choice : op.Choice a b) :
      Wide p (.run s,w) (.run (s.write d (.word b) op.kill),w)
  | lanes (hit : fetch p (point s) = some i) (act : i.action = .simd d t op bytes)
      (ok : t.eval s op = some v) (choice : t.Choice op v u) :
      Wide p (.run s,w) (.run (s.write d u op.kill),w)

def Action.floating : Action → Bool
  | .fp .. | .simd .. => true
  | _ => false

theorem Wide.ordinary (hit : fetch p (point s) = some i) (other : i.action.floating = false)
    (step : Wide p (.run s,w) j) : Step (dispatch p) (.run s,w) j := by
  cases step with
  | canonical h => exact h
  | scalar h op | lanes h op =>
    cases Option.some.inj (h.symm.trans hit)
    rw [op] at other; contradiction

-- A scalar failure remains unsupported. A malformed SIMD operation
-- retains precisely the original request and all its possible replies.
theorem Wide.failed (hit : fetch p (point s) = some i)
    (bad : (∀ d op, i.action = .fp d op → op.eval s = none) ∧
      (∀ d t op bytes, i.action = .simd d t op bytes → t.eval s op = none)) :
    Wide p (.run s,w) j ↔ Step (dispatch p) (.run s,w) j := by
  refine ⟨?_,Wide.canonical⟩
  intro h
  cases h with
  | canonical step => exact step
  | scalar row act ok =>
    cases Option.some.inj (row.symm.trans hit)
    rw [bad.1 _ _ act] at ok; contradiction
  | lanes row act ok =>
    cases Option.some.inj (row.symm.trans hit)
    rw [bad.2 _ _ _ _ act] at ok; contradiction

theorem Wide.float_iff (hit : fetch p (point s) = some i) (act : i.action = .fp d op)
    (ok : op.eval s = some a) (w : World) :
    Wide p (.run s,w) j ↔ ∃ b, op.Choice a b ∧ j = (.run (s.write d (.word b) op.kill),w) := by
  constructor
  · intro step
    cases step with
    | canonical h => exact ⟨a,op.same a,((FP.Op.step hit act ok w).1 _).mp h⟩
    | scalar h op' got choice =>
      cases Option.some.inj (h.symm.trans hit)
      cases act.symm.trans op'
      cases Option.some.inj (ok.symm.trans got)
      exact ⟨_,choice,rfl⟩
    | lanes h op' =>
      cases Option.some.inj (h.symm.trans hit)
      cases act.symm.trans op'
  · rintro ⟨_,choice,rfl⟩; exact .scalar hit act ok choice

theorem Wide.simd_iff (hit : fetch p (point s) = some i) (act : i.action = .simd d t op bytes)
    (ok : t.eval s op = some v) (w : World) :
    Wide p (.run s,w) j ↔ ∃ u, t.Choice op v u ∧ j = (.run (s.write d u op.kill),w) := by
  constructor
  · intro step
    cases step with
    | canonical h => exact ⟨v,.same,((Simd.step hit act ok w).1 _).mp h⟩
    | scalar h op' =>
      cases Option.some.inj (h.symm.trans hit)
      cases act.symm.trans op'
    | lanes h op' got choice =>
      cases Option.some.inj (h.symm.trans hit)
      cases act.symm.trans op'
      cases Option.some.inj (ok.symm.trans got)
      exact ⟨_,choice,rfl⟩
  · rintro ⟨_,choice,rfl⟩; exact .lanes hit act ok choice

theorem Wide.copy (hit : fetch p (point s) = some i) (act : i.action = .fp d (.move f src take))
    (read : s.frame.get src = some (.word v)) (small : v < 2^f.width) :
    Wide p (.run s,w) j ↔ j = (.run (s.write d (.word v) (if take then some src else none)),w) := by
  rw [Wide.float_iff hit act ((FP.move_iff ..).mpr ⟨read,small⟩)]
  constructor
  · rintro ⟨b,eq,rfl⟩
    change v = b at eq
    cases eq
    cases take <;> rfl
  · intro step
    refine ⟨v,rfl,?_⟩
    cases take <;> exact step

theorem Wide.select (hit : fetch p (point s) = some i) (act : i.action = .simd d t (.select r x y) bytes)
    (ok : t.eval s (.select r x y) = some v) :
    Wide p (.run s,w) j ↔ j = (.run (s.write d v),w) := by
  rw [Wide.simd_iff hit act ok]
  constructor
  · rintro ⟨_,choice,rfl⟩
    cases choice.exact (fun _ _ _ bad => nomatch bad) (fun _ bad => nomatch bad)
    rfl
  · exact fun eq => ⟨_,.same,eq⟩

-- A reduction starts at lane zero. The only possible change to the
-- left fold is the payload of a quiet arithmetic result.
theorem Wide.reduction (hit : fetch p (point s) = some i)
    (act : i.action = .simd d t (.reduceAdd x) bytes) (valid : t.valid (.reduceAdd x))
    (read : t.read s (.reg x) = some (a::rest)) (w : World) :
    let v := rest.foldl (t.format.binary 16) a
    Wide p (.run s,w) j ↔ ∃ b,
      (v = b ∨ (2 ≤ t.count ∧ v = t.format.nan ∧ Quiet t.format b)) ∧
      j = (.run (s.write d (.word b)),w) := by
  intro v
  have run : t.eval s (.reduceAdd x) = some (.word v) :=
    Simd.reduce_iff.mpr ⟨valid,a,rest,read,rfl⟩
  rw [Wide.simd_iff hit act run w]
  constructor
  · rintro ⟨u,choice,rfl⟩
    obtain ⟨b,rfl,_⟩ := Simd.Choice.typed run choice
    exact ⟨b,Simd.Choice.reduce.mp choice,rfl⟩
  · rintro ⟨b,choice,rfl⟩
    exact ⟨_,Simd.Choice.reduce.mpr choice,rfl⟩

theorem Wide.singleton (hit : fetch p (point s) = some i)
    (act : i.action = .simd d ⟨f,1⟩ (.reduceAdd x) bytes)
    (read : (Simd.mk f 1).read s (.reg x) = some [a]) :
    Wide p (.run s,w) j ↔ j = (.run (s.write d (.word a)),w) := by
  have h := Wide.reduction (j := j) hit act rfl read w
  simpa using h

theorem Wide.external (hit : fetch p (point s) = some i) (op : i.action = .effect bytes)
    (w : World) (r : Reply) : Wide p (.run s,w)
      ((r.resolve w.memory).1.next s,⟨r.update w.memory,.interaction (point s) bytes r.events::w.history,w.mode⟩) :=
  .canonical (opaque_step hit op w r)

inductive Visits (move : Config → Config → Prop) (entry : Config) : Config → Prop
  | start : Visits move entry entry
  | step : Visits move entry i → move i j → Visits move entry j

abbrev WideReachable (p : Code) := Visits (Wide p)

theorem WideReachable.append (before : WideReachable p e i) (after : WideReachable p i j) :
    WideReachable p e j := by
  induction after with
  | start => exact before
  | step _ move ih => exact .step ih move

theorem Reachable.wide (seen : Reachable p e j) : WideReachable p e j := by
  induction seen with
  | start => exact .start
  | step _ move ih => exact .step ih (.canonical move)

end Oath.BIR.Generic
