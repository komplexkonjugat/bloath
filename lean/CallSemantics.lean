import CallContract
import PairReplay
import Checks.CallCertificates
import LinkReplay

/- Bind all four certificates to literal linked envelopes. The combined
   theorem uses both roles and the equality in the combined graph alone. -/
open Oath Oath.BIR Oath.BIR.Generic Checks.CallCertificates Replay
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def recedeBIR : List Nat := oathBir% "recede"
def bisectBIR : List Nat := oathBir% "bisect"
def splitBIR : List Nat := oathBir% "split"

theorem recede_validated : Recursion.Contract.validate recede recedeBIR 128 recedeTables.1 = true :=
  by decide +kernel
theorem bisect_validated : validateRecursive bisect bisectBIR 128 frozenBisect = true :=
  by decide +kernel
theorem split_validated : validateRecursive split splitBIR 128 frozenSplit = true :=
  by decide +kernel
theorem recursive_equiv_validated :
    validateRecursivePair comparison bisectBIR splitBIR 128 recursivePair = true :=
  validatePair (i := 7) (j := 9) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem recede_semantics :
    ∃ p plan, V31.decodeModule recedeBIR = some p ∧ Recursion.layout p recede.name = some plan ∧
      Execution p.image.code (Scalar.start plan.signature (Scalar.values [1]) .contract) (.returned (.word 1)) ∧
      ∀ n, n < 256 →
        (0 < n → Execution p.image.code (Scalar.start plan.signature (Scalar.values [n]) .contract)
          (.returned (.word 1))) ∧
        (n = 0 ↔ Execution p.image.code (Scalar.start plan.signature (Scalar.values [n]) .contract) .denied) := by
  obtain ⟨p,plan,h,sig,ok⟩ := checked_recursive_contract recede_checked recede_validated
  exact ⟨p,plan,h,sig,(recede_point ok 1 (by decide)).1 (by decide),recede_point ok⟩

theorem bisect_semantics :
    ∃ p plan, V31.decodeModule bisectBIR = some p ∧ Recursion.layout p bisect.name = some plan ∧
      Scalar.Bounded.Returns p plan.signature 5 10 ∧
      ∀ n, n ≤ 1000000 → Scalar.Bounded.Returns p plan.signature n (2*n) := by
  obtain ⟨p,plan,h,sig,ok⟩ := checked_recursive_bounded (c := bisect) Checks.Certificates.double_spec
    bisect_graph_checked bisect_validated
  exact ⟨p,plan,h,sig,ok.admitted.2,fun n d => ok.point n (decide_eq_true d)⟩

theorem split_semantics :
    ∃ p plan, V31.decodeModule splitBIR = some p ∧ Recursion.layout p split.name = some plan ∧
      Scalar.Bounded.Returns p plan.signature 5 10 ∧
      ∀ n, n ≤ 1000000 → Scalar.Bounded.Returns p plan.signature n (2*n) := by
  obtain ⟨p,plan,h,sig,ok⟩ := checked_recursive_bounded (c := split) Checks.Certificates.double_spec
    split_graph_checked split_validated
  exact ⟨p,plan,h,sig,ok.admitted.2,fun n d => ok.point n (decide_eq_true d)⟩

theorem recursive_equiv_semantics :
    ∃ p q l r, V31.decodeModule bisectBIR = some p ∧ V31.decodeModule splitBIR = some q ∧
      Recursion.Side.Linked p bisect.name 128 l ∧ Recursion.Side.Linked q split.name 128 r ∧
      Scalar.Bounded.Returns p l.signature 5 10 ∧ Scalar.Bounded.Returns q r.signature 5 10 ∧
      ∀ n, n ≤ 1000000 → ∃ v, Scalar.Bounded.Returns p l.signature n v ∧
        Scalar.Bounded.Returns q r.signature n v ∧ v = 2*n := by
  obtain ⟨p,q,l,r,a,b,u,v,ok⟩ := checked_recursive_equiv (c := comparison) Checks.Certificates.double_spec
    recursive_equiv_checked recursive_equiv_validated
  exact ⟨p,q,l,r,a,b,u,v,ok.first.admitted.2,ok.second.admitted.2,
    fun n d => ok.substitute n (decide_eq_true d)⟩

#print axioms recede_validated
#print axioms bisect_validated
#print axioms split_validated
#print axioms recursive_equiv_validated
#print axioms recede_semantics
#print axioms bisect_semantics
#print axioms split_semantics
#print axioms recursive_equiv_semantics

open Lean in
run_cmd
  for thm in [``recede_checked, ``bisect_graph_checked, ``split_graph_checked,
              ``recursive_equiv_checked, ``recede_validated, ``bisect_validated,
              ``split_validated, ``recursive_equiv_validated, ``recede_semantics,
              ``bisect_semantics, ``split_semantics, ``recursive_equiv_semantics] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
