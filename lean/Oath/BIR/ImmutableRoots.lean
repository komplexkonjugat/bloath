import Oath.BIR.CheckedRoots
import Oath.BIR.Generic.ImmutableEquiv
import Oath.BIR.Generic.ImmutableCounter
import Oath.BIR.Generic.ImmutableTotal

/- The roots of each closure and the relocated leaf belong to one
   checked statement table. Instantiate the constructive interface only
   here, at the core checker's interpretation of that table. -/
namespace Oath.BIR
open Generic

namespace Generic.Immutable

def Spec.validate (c : Spec) (r : Request) (bytes : List Nat) (g : Graph) :=
  c.validateWith r bytes g (Graph.statements g)

def Spec.validateSwap (c : Spec) (a b : Request) (left right : List Nat) (g : Graph) :=
  c.swapWith a b left right g (Graph.statements g)

def Spec.validateCounter (c : Spec) (point : Request) (failure : Failure) (bytes : List Nat)
    (g : Graph) (steps : Nat) := c.counterWith point failure bytes (Graph.statements g) steps

def Total.validate (r : Request) (bytes : List Nat) (g : Graph) :=
  validateWith r bytes g (Graph.statements g)

end Generic.Immutable

theorem checked_immutable {c : Immutable.Spec} (spec : c.Interprets s)
    (ok : checkGraph fuel g = true) (accepted : c.validate req bytes g = true) :
    ∃ p, Immutable.decode bytes = some p ∧ c.Adequate req s p := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact c.adequate (checked_interface d) spec accepted

theorem checked_immutable_pair {c : Immutable.Spec} (spec : c.Interprets s)
    (ok : checkGraph fuel g = true) (accepted : c.validateSwap a b left right g = true) :
    ∃ p q, Immutable.decode left = some p ∧ Immutable.decode right = some q ∧ c.Swap a b s p q := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact c.substitution (checked_interface d) spec accepted

theorem checked_immutable_total (ok : checkGraph fuel g = true)
    (accepted : Immutable.Total.validate r bytes g = true) :
    ∃ p, Immutable.decode bytes = some p ∧ Immutable.Total.Adequate r p := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact Immutable.Total.adequate (checked_interface d) accepted

theorem checked_immutable_counter {c : Immutable.Spec} {failure : Failure}
    (spec : c.Interprets s) (ok : checkGraph fuel g = true)
    (accepted : c.validateCounter req failure bytes g steps = true) :
    (∃ p e, Immutable.decode bytes = some p ∧ s.safe req.witness = true ∧
      Generic.Execution p.code (Immutable.start req.witness) e ∧
      Immutable.outcome e = some failure.outcome ∧
      ∀ n, s.post req.witness n → failure.outcome ≠ .normal n) ∧
    ∀ r k candidate, checkGraph k candidate = true → c.validate r bytes candidate = false := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  obtain ⟨bad,reject⟩ := c.refutes spec (checked_interface d) accepted
  refine ⟨bad,?_⟩
  intro r k candidate valid
  obtain ⟨_,_,_,_,h⟩ := checkGraph_sound _ _ valid
  exact reject r candidate _ _ (checked_interface h)

end Oath.BIR
