import LoopReplay
import ScalarReplay
import Checks.Loops

/- Reduce the independent reader and statement comparisons on literal
   v32 octets. The final execution results have no checker premises. -/
open Oath Oath.BIR Checks Generic LoopCertificates
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

def countdownBIR : List Nat := oathBir% "countdown"
def repeatedBIR : List Nat := oathBir% "repeated"

theorem countdown_validated : Loops.Contract.validate countdown countdownBIR 256 countdownTables.1 = true :=
  by decide +kernel
theorem repeated_validated : repeated.verify repeatedBIR frozenRepeated = true :=
  by decide +kernel
theorem equiv_validated : validateRecursivePair substitution repeatedBIR doubleBIR 256 combined = true :=
  by decide +kernel

theorem countdown_adequate :
    ∃ p plan, V31.decodeModule countdownBIR = some p ∧ Loops.layout p countdown.name = some plan ∧
      countdown.Adequate p plan.signature :=
  checked_loop_contract countdown_checked countdown_validated

theorem repeated_adequate :
    ∃ p l, V31.decodeModule repeatedBIR = some p ∧ Recursion.Side.signatureAt p repeated.name = some l ∧
      repeated.Adequate (fun n => decide (n ≤ 1000000)) (fun n => 2*n) p l :=
  checked_claim repeated_spec repeated_graph_checked repeated_validated

theorem equiv_adequate :
    ∃ p q l r, V31.decodeModule repeatedBIR = some p ∧ V31.decodeModule doubleBIR = some q ∧
      Recursion.Side.Linked p substitution.left.name 256 l ∧
      Recursion.Side.Linked q substitution.right.name 256 r ∧
      substitution.Adequate p q l.signature r.signature (fun n => decide (n ≤ 1000000)) (fun n => 2*n) :=
  checked_recursive_equiv (c := substitution) repeated_spec equiv_graph_checked equiv_validated

theorem countdown_semantics :
    ∃ p plan, V31.decodeModule countdownBIR = some p ∧ Loops.layout p countdown.name = some plan ∧
      contractExit p plan.signature [1] (.returned (.word 0)) ∧
      ∀ n, n < 256 →
        (0 < n → contractExit p plan.signature [n] (.returned (.word 0))) ∧
        (n = 0 ↔ contractExit p plan.signature [n] .denied) := by
  obtain ⟨p,plan,h,sig,ok⟩ := countdown_adequate
  have point (n : Nat) (hn : n < 256) :
      (0 < n → contractExit p plan.signature [n] (.returned (.word 0))) ∧
      (n = 0 ↔ contractExit p plan.signature [n] .denied) := by
    have fits : Scalar.witnessOk countdown.params [n] = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hn,rfl⟩
    obtain ⟨_,yes,no⟩ := ok.point _ (Scalar.witness_represents fits)
    change (some (decide (0 < n)) = some false ↔ _) at no
    refine ⟨fun pos => ?_,by simpa using no⟩
    obtain ⟨v,fin,post⟩ := yes (congrArg some (decide_eq_true pos))
    change some (decide (v = 0)) = some true at post
    rw [of_decide_eq_true (Option.some.inj post)] at fin
    exact fin
  exact ⟨p,plan,h,sig,(point 1 (by decide)).1 (by decide),point⟩

theorem repeated_semantics :
    ∃ p l, V31.decodeModule repeatedBIR = some p ∧ Recursion.Side.signatureAt p repeated.name = some l ∧
      Scalar.Bounded.Returns p l 3 6 ∧ ∀ n, n ≤ 1000000 → Scalar.Bounded.Returns p l n (2*n) := by
  obtain ⟨p,l,h,sig,ok⟩ := repeated_adequate
  exact ⟨p,l,h,sig,ok.admitted.2,fun n d => ok.point n (decide_eq_true d)⟩

-- Only the combined graph supplies the two independently linked runs.
theorem equiv_semantics :
    ∃ p q l r, V31.decodeModule repeatedBIR = some p ∧ V31.decodeModule doubleBIR = some q ∧
      Recursion.Side.Linked p substitution.left.name 256 l ∧
      Recursion.Side.Linked q substitution.right.name 256 r ∧
      Scalar.Bounded.Returns p l.signature 3 6 ∧ Scalar.Bounded.Returns q r.signature 5 10 ∧
      ∀ n, n ≤ 1000000 → ∃ v, Scalar.Bounded.Returns p l.signature n v ∧
        Scalar.Bounded.Returns q r.signature n v ∧ v = 2*n := by
  obtain ⟨p,q,l,r,a,b,left,right,ok⟩ := equiv_adequate
  exact ⟨p,q,l,r,a,b,left,right,ok.first.admitted.2,ok.second.admitted.2,
    fun n d => ok.substitute n (decide_eq_true d)⟩

#print axioms countdown_validated
#print axioms repeated_validated
#print axioms equiv_validated
#print axioms countdown_adequate
#print axioms repeated_adequate
#print axioms equiv_adequate
#print axioms countdown_semantics
#print axioms repeated_semantics
#print axioms equiv_semantics

open Lean in
run_cmd
  for thm in [``countdown_validated, ``repeated_validated, ``equiv_validated,
              ``countdown_adequate, ``repeated_adequate, ``equiv_adequate,
              ``countdown_semantics, ``repeated_semantics, ``equiv_semantics] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
