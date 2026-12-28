import Oath.BIR.Generic.LoopRefusal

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

theorem checked_interface (d : Derives [] m ps E) : Generic.Checked m (interpretation E) := by
  refine ⟨?_,?_,Has.applyPi,?_,fun h => canonical_number h.number,path_bit,path_number⟩
  · intro i a eq
    rw [bodyAt,index_eq] at eq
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

end Oath.BIR
