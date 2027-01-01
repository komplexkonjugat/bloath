import Oath.BIR.Generic.ImmutableSimulation
import Oath.BIR.Generic.ScalarExecution

/- Recover the scalar helper at its linked definition id. The same
   closed path serves both the scalar contract and the suspended
   Library caller, including the return destination and saved frames. -/
namespace Oath.BIR.Generic.Immutable
set_option backward.match.sparseCases false

def leaf (p : Image) (id : Nat) (q : Helper) : Option Scalar.Path := do
  let l := q.layout id
  let (t,_) ← Recursion.walk p.code [(id,l)] none false .u32 128 128 (Recursion.initial l)
  Recursion.close t

def pair (a b : α) (z : α) := Recursion.extend a b (fun _ => z)

def leafRun (t : Scalar.Path) : Oracle := fun i j => Scalar.observe .contract (pair i j 0) t

theorem pair_repr (hx : x < 2^32) (hy : y < 2^32) :
    Scalar.Represents [.u32,.u32] (pair x y 0) := by
  constructor
  · intro j t get
    cases j with
    | zero => cases get; exact hx
    | succ j =>
      cases j with
      | zero => cases get; exact hy
      | succ => contradiction
  · intro j bound
    cases j with
    | zero => contradiction
    | succ j => cases j <;> first | rfl | exact False.elim (Nat.not_succ_le_self 1 bound)

theorem leaf_implements {id : Nat} (linked : leaf p id q = some t) :
    Implements p (some id) (leafRun t) := by
  rintro _ eq x y n hx hy _ success u w d e cont
  cases eq
  obtain ⟨⟨path,_⟩,walk,closed⟩ := Option.bind_eq_some_iff.mp linked
  let l := q.layout id
  let tail : Recursion.Tail := ⟨u.id,u.frame,d⟩::u.saved
  let args := pair x y 0
  have valid : Recursion.Valid args (Recursion.initial l) :=
    (Recursion.initial_valid (l := l) (pair_repr hx hy).1).1
  have startEq : Recursion.realize args tail (Recursion.initial l) =
      enter u d id (operands x y) := by
    simp only [Recursion.realize,Recursion.initial,Recursion.mapFrame,Scalar.initial,l,Helper.layout,
      List.map_nil,List.nil_append,enter,tail]
    congr 2
    funext j
    cases j with
    | reg => rfl
    | slot j => cases j with
      | zero => rfl
      | succ j => cases j <;> rfl
  rw [← startEq]
  apply Recursion.walk_sound (w := {w with memory := w.memory.enter}) (tail := tail)
    (more := fun _ => .fault) walk valid (fun _ bad => nomatch bad)
  have same (mode : Mode) : Scalar.observe .contract args t = .returned n →
      Scalar.observe mode args t = .returned n := by
    clear success walk closed linked
    induction t with
    | returned => exact fun h => h
    | trap => simp only [Scalar.observe]; split <;> nofun
    | guard _ _ _ ih => simp only [Scalar.observe]; split <;> first | exact ih | nofun
    | branch _ _ _ _ ih jh => simp only [Scalar.observe]; split <;> assumption
    | enter _ e | resume _ e => nomatch e
  have ret := same w.mode success
  rw [← Recursion.close_sound (more := fun _ => .fault) closed] at ret
  change Recursion.After _ _ _ _ _ (Recursion.observe w.mode false args (fun _ => .fault) path)
  cases answer : Recursion.observe w.mode false args (fun _ => .fault) path <;> rw [answer] at ret
  · cases ret; exact cont
  all_goals contradiction

inductive Callee where
  | absent
  | linked (target : Nat) (helper : Helper) (path : Scalar.Path) (slot : Nat)

namespace Callee

def Selected (p : Image) : Callee → Prop
  | .absent => p.leaves = []
  | .linked j q t _ => p.leaves = [(j,q)] ∧ leaf p j q = some t

def id : Callee → Option Nat
  | .absent => none
  | .linked j .. => some j

def run : Callee → Oracle
  | .absent => fun _ _ => .fault
  | .linked _ _ t _ => leafRun t

def Verified (p : Image) : Callee → Prop
  | .absent => p.leaves = []
  | .linked j q t _ => p.leaves = [(j,q)] ∧ ∀ x y, x < 2^32 → y < 2^32 →
      let a := leafRun t x y
      (x < y → ∃ n, a = .returned n ∧ Mean x y n) ∧
      (y ≤ x → a = .denied) ∧
      ∀ e, Scalar.Answers a e → Execution p.code (Scalar.start (q.layout j) (pair x y 0) .contract) e

theorem covered (v : Verified p (.linked j q t i)) (hx : x < 2^32) (hy : y < 2^32)
    (lt : x < y) : ∃ n, Execution p.code (Scalar.start (q.layout j) (pair x y 0) .contract)
      (.returned (.word n)) ∧ Mean x y n := by
  obtain ⟨yes,_,exec⟩ := v.2 x y hx hy
  obtain ⟨n,ret,mean⟩ := yes lt
  exact ⟨n,exec _ (by rw [ret]; rfl),mean⟩

end Callee

structure Request where
  name : List Nat
  leaf : Option (List Nat)
  witness : Inputs

def Callee.name : Callee → Option (List Nat)
  | .absent => none
  | .linked _ q .. => some q.name

theorem normal (r : recover p target = some b) (calls : Implements p target call)
    (ty : xs.map Arg.ty = p.main.params) (valid : xs.all Arg.valid = true)
    (ok : (b.run (views xs) call (scalars xs) k).normal = true) :
    returns p xs (b.run (views xs) call (scalars xs) k).value := by
  cases e : b.run (views xs) call (scalars xs) k <;> rw [e] at ok
  · exact recover_sound r calls ty valid e
  all_goals contradiction

namespace Total

def eligible (p : Image) (xs : Inputs) := xs.map Arg.ty = p.main.params ∧ xs.all Arg.valid = true

instance (p : Image) (xs : Inputs) : Decidable (eligible p xs) := by unfold eligible; infer_instance

structure Adequate (r : Request) (p : Image) : Prop where
  selected : p.main.name = r.name ∧ ∃ c : Callee, c.name = r.leaf ∧ c.Verified p
  all : ∀ xs, eligible p xs → ∃ n, returns p xs n
  admitted : eligible p r.witness ∧ ∃ n, returns p r.witness n

end Total
end Oath.BIR.Generic.Immutable
