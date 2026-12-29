import Oath.BIR.Generic.LoopRefusal
import Oath.BIR.Generic.CallRefusal
import Oath.BIR.Generic.CallReference
import Oath.BIR.Generic.Binding

/- The existing core soundness proof uses the full logical relation.
   Instantiate the smaller constructive interface at its interpretation,
   with both roots and all definition bodies from one derivation. -/
namespace Oath.BIR
open Model Generic

private theorem index_eq (xs : List α) (i : Nat) : V31.nth xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [V31.nth,Wire.itemAt]
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.getElem?_cons_succ]; exact ih i

theorem bodyAt_eq (m : Module) (i : Nat) : bodyAt m i = definitionAt m i := by
  rw [bodyAt,index_eq]
  rfl

theorem checked_interface (d : Derives [] m ps E) : Generic.Checked m (interpretation E) := by
  refine ⟨?_,?_,Has.applyPi,?_,fun h => canonical_number h.number,path_bit,path_number⟩
  · intro i a eq
    rw [bodyAt_eq] at eq
    exact checked_def d eq
  · intro i a eq
    rw [rootAt,index_eq] at eq
    exact checked_root d eq
  · intro t A P h
    obtain ⟨x,y,hx,hy,_⟩ := canonical_pair h
    exact ⟨x,y,hx,hy⟩

theorem checked_contract {c : Scalar.Contract} (ok : checkModule gas m ps = true)
    (accept : c.validate bytes fuel m = true) :
    ∃ p l, V31.decodeModule bytes = some p ∧ Scalar.layout p c.name = some l ∧ c.Adequate p l := by
  obtain ⟨_,_,d⟩ := checkModule_sound _ _ _ ok
  exact c.adequate (checked_interface d) accept

theorem checked_specification {s : Specification} (ok : checkGraph gas g = true)
    (accept : s.bind request expected digest a g (Graph.statements g) = true) :
    request = s.selection ∧ expected = digest ∧ s.Adequate a := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact s.sound (checked_interface d) accept

theorem checked_source {c : Scalar.Contract} (ok : checkModule gas m ps = true)
    (accept : (Specification.contract c).validateWith a [] m = true) :
    Specification.Linked a c.name c.Adequate := by
  obtain ⟨_,_,d⟩ := checkModule_sound _ _ _ ok
  exact Specification.adequate (checked_interface d) accept

theorem checked_bounded {c : Scalar.Bounded} (spec : c.Interprets dom value)
    (ok : checkGraph gas g = true) (accept : c.validate bytes fuel (Graph.statements g) = true) :
    ∃ p l, V31.decodeModule bytes = some p ∧ Scalar.layout p c.name = some l ∧
      c.Adequate dom value p l := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact c.adequate (checked_interface d) spec accept

theorem checked_loop_contract {c : Scalar.Contract} (ok : checkModule gas m ps = true)
    (accept : Loops.Contract.validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ Loops.layout p c.name = some plan ∧
      c.Adequate p plan.signature := by
  obtain ⟨_,_,d⟩ := checkModule_sound _ _ _ ok
  exact Loops.Contract.adequate c (checked_interface d) accept

theorem checked_loop_bounded {c : Scalar.Bounded} (spec : c.Interprets dom value)
    (ok : checkGraph gas g = true)
    (accept : Loops.Bounded.validate c wire budget (Graph.statements g) = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ Loops.layout p c.name = some plan ∧
      c.Adequate dom value p plan.signature := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact Loops.Bounded.adequate c (checked_interface d) spec accept

theorem checked_recursive_contract {c : Scalar.Contract} (ok : checkModule gas m ps = true)
    (accept : Recursion.Contract.validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ Recursion.layout p c.name = some plan ∧
      c.Adequate p plan.signature := by
  obtain ⟨_,_,d⟩ := checkModule_sound _ _ _ ok
  exact Recursion.Contract.adequate c (checked_interface d) accept

def validateRecursive (c : Scalar.Bounded) (wire : List Nat) (budget : Nat) (g : Graph) :=
  Recursion.Bounded.validate c wire budget g (Graph.statements g)

def validateRecursivePair (c : Recursion.Comparison) (a b : List Nat) (budget : Nat) (g : Graph) :=
  c.validate a b budget g (Graph.statements g)

theorem checked_recursive_bounded {c : Scalar.Bounded} (spec : c.Interprets dom value)
    (ok : checkGraph gas g = true) (accept : validateRecursive c wire budget g = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ Recursion.layout p c.name = some plan ∧
      c.Adequate dom value p plan.signature := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact Recursion.Bounded.adequate c (checked_interface d) spec accept

theorem checked_recursive_equiv {c : Recursion.Comparison} (spec : c.left.Interprets dom value)
    (ok : checkGraph gas g = true) (accept : validateRecursivePair c first second budget g = true) :
    ∃ p q l r, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Recursion.Side.Linked p c.left.name budget l ∧ Recursion.Side.Linked q c.right.name budget r ∧
      c.Adequate p q l.signature r.signature dom value := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact c.adequate (checked_interface d) spec accept

def validateRecursiveReference (c : Reference.Request) (a b : List Nat) (budget : Nat) (g : Graph) :=
  Recursion.Direct.validate c a b budget g (Graph.statements g)

theorem checked_recursive_reference {c : Reference.Request} (ok : checkGraph gas g = true)
    (accept : validateRecursiveReference c first second budget g = true) :
    ∃ p q l r, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Recursion.Side.Linked p c.reference budget l ∧ Recursion.Side.Linked q c.implementation budget r ∧
      Recursion.Direct.Adequate c p q l.signature r.signature := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact Recursion.Direct.adequate c (checked_interface d) accept

namespace Generic.Scalar.Bounded
variable (c : Bounded)

def verifyWith (wire : List Nat) (g : Graph) (m : Module) (budget : Nat) :=
  (Specification.mathematical c).validateWith {wire,budget} g m

def verify (wire : List Nat) (g : Graph) (budget := 256) :=
  c.verifyWith wire g (Graph.statements g) budget

def counter (x : Nat) (bad : Failure) (wire : List Nat) (g : Graph) (steps : Nat) (budget := 256) :=
  Counter.mathematical c x bad wire budget steps g (Graph.statements g)

end Generic.Scalar.Bounded
end Oath.BIR
