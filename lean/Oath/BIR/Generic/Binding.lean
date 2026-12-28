import Oath.BIR.Generic.Specification

/- A digest identifies a claim, not its use. In particular two approvals
   of the same public definitions can have different admission witnesses.
   The operation and typed arguments below belong to the consumer. -/
namespace Oath.BIR.Generic
open Recursion
set_option backward.match.sparseCases false

inductive Purpose where
  | contract | total | mathematical | immutable | reference | equiv | swap
  | violation | point | viewPoint | difference
  deriving DecidableEq

inductive Arguments where
  | words (params : List Ty) (result : Ty) (values : List Nat)
  | views (xs : Immutable.Inputs)
  deriving DecidableEq

structure Selection where
  purpose : Purpose
  arguments : Arguments
  other : Option Arguments := none
  interval : Option Reference.Interval := none
  deriving DecidableEq

def Arguments.signed (n : Nat) : Arguments := .words [.i64] .i64 [n]

def Selection.direct (c : Reference.Request) : Selection :=
  ⟨.reference,.words [c.input] c.result [c.witness],none,some c.interval⟩

namespace Specification

def selection : Specification → Selection
  | .contract c => {purpose := .contract, arguments := .words c.params c.result c.witness}
  | .total r => {purpose := .total, arguments := .views r.witness}
  | .mathematical c => {purpose := .mathematical, arguments := .signed c.witness}
  | .immutable _ r => {purpose := .immutable, arguments := .views r.witness}
  | .reference c _ => .direct c
  | .equiv c => ⟨.equiv,.signed c.rightWitness,some (.signed c.left.witness),none⟩
  | .swap _ l r => ⟨.swap,.views r.witness,some (.views l.witness),none⟩
  | .counterexample (.contract c xs ..) =>
    {purpose := .violation, arguments := .words c.params c.result xs}
  | .counterexample (.mathematical _ x _) => {purpose := .point, arguments := .signed x}
  | .counterexample (.immutable _ r _) => {purpose := .viewPoint, arguments := .views r.witness}
  | .counterexample (.reference c _ x ..) =>
    ⟨.difference,.words [c.input] c.result [x],some (.words [c.input] c.result [c.witness]),some c.interval⟩

-- Hash calculation stays outside the logical argument. No collision
-- assumption or implication from equal digests to equal terms is used.
def bind (s : Specification) (requested : Selection) (expected actual : String)
    (a : Application) (g : Graph) (m : Module) :=
  decide (requested = s.selection ∧ expected = actual) && s.validateWith a g m

variable {expected actual : String}

theorem bound {s : Specification} (ok : s.bind request expected actual a g m = true) :
    request = s.selection ∧ expected = actual ∧ s.validateWith a g m = true := by
  obtain ⟨sealed,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨kind,digest⟩ := of_decide_eq_true sealed
  exact ⟨kind,digest,accepted⟩

theorem sound {s : Specification} (h : Checked m D)
    (ok : s.bind request expected actual a g m = true) :
    request = s.selection ∧ expected = actual ∧ s.Adequate a :=
  ⟨(bound ok).1,(bound ok).2.1,adequate h (bound ok).2.2⟩

variable {s : Specification} {request : Selection} {a : Application}

theorem wrong_constructor (wrong : request.purpose ≠ s.selection.purpose) :
    s.bind request expected actual a g m = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (congrArg Selection.purpose (bound ok).1)

theorem wrong_admission (wrong : request.arguments ≠ s.selection.arguments ∨ request.other ≠ s.selection.other) :
    s.bind request expected actual a g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact wrong.elim (fun h => h (congrArg Selection.arguments (bound ok).1))
    (fun h => h (congrArg Selection.other (bound ok).1))

theorem wrong_domain (wrong : request.interval ≠ s.selection.interval) :
    s.bind request expected actual a g m = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (congrArg Selection.interval (bound ok).1)

theorem wrong_digest (wrong : expected ≠ actual) :
    s.bind request expected actual a g m = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (bound ok).2.1

theorem wrong_bodies {c : Scalar.Bounded}
    (wrong : bodyAt m 202 ≠ some c.domain ∨ bodyAt m 203 ≠ some c.function) :
    (mathematical c).validateWith a g m = false ∧
    (counterexample (.mathematical c x bad)).validateWith a g m = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro ok
  · obtain ⟨_,_,_,_,good⟩ := Side.linked ok
    obtain ⟨_,_,d,f,_⟩ := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).2).2
    exact wrong.elim (· d) (· f)
  · obtain ⟨_,_,_,_,good⟩ := Counter.linked ok
    obtain ⟨_,_,d,f,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
    exact wrong.elim (· d) (· f)

theorem wrong_roots {c : Scalar.Bounded}
    (link : Side.recover a.wire c.name a.budget = some l)
    (wrong : let j := Graph.start g (g.length-1)
             rootAt m j ≠ some (l.roots c).entry ∨ rootAt m (j+1) ≠ some (l.roots c).live) :
    (mathematical c).validateWith a g m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validateWith,link,Option.any_some]
  intro ok
  obtain ⟨_,_,_,_,entry,live⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  exact wrong.elim (· entry) (· live)

theorem wrong_equality {c : Reference.Request}
    (first : Side.recover ref c.reference a.budget = some l)
    (second : Side.recover a.wire c.implementation a.budget = some r)
    (wrong : rootAt m (m.length-1) ≠ some (Direct.equality c (Direct.family c l) (Direct.family c r))) :
    (reference c ref).validateWith a g m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validateWith,Direct.validate,first,Option.any_some,second,Option.any_some]
  exact fun ok => wrong (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2)

end Specification
end Oath.BIR.Generic
