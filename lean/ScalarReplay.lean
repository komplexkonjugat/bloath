import KernelReplay
import Refusal
import Checks.Translator

/- Reify the entire linked envelopes, including v32 framing and ownership
   metadata. The kernel itself decodes the octets, reconstructs the runs
   and compares the theorem statements and pinned definitions. -/
open Oath Oath.BIR Checks Generic Certificates

def remainingBIR : List Nat := oathBir% "remaining"
def midpointBIR : List Nat := oathBir% "midpoint_u32"
def doubleBIR : List Nat := oathBir% "double"

set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

theorem remaining_validated : remaining.validate remainingBIR 256 remainingTables.1 = true :=
  by decide +kernel
theorem midpoint_validated : midpoint.validate midpointBIR 256 midpoint_u32.1 = true :=
  by decide +kernel
theorem double_validated : double.verify doubleBIR frozenDouble = true :=
  by decide +kernel

theorem remaining_adequate :
    ∃ p l, V31.decodeModule remainingBIR = some p ∧ Scalar.layout p remaining.name = some l ∧
      remaining.Adequate p l :=
  checked_contract remaining_checked remaining_validated

theorem midpoint_adequate :
    ∃ p l, V31.decodeModule midpointBIR = some p ∧ Scalar.layout p midpoint.name = some l ∧
      midpoint.Adequate p l :=
  checked_contract midpoint_u32_checked midpoint_validated

theorem double_adequate :
    ∃ p l, V31.decodeModule doubleBIR = some p ∧ Recursion.Side.signatureAt p double.name = some l ∧
      double.Adequate (fun n => decide (n ≤ 1000000)) (fun n => 2*n) p l :=
  checked_claim double_spec double_graph_checked double_validated

abbrev contractExit (p : V31.Module) (l : Scalar.Layout) (xs : List Nat) (e : Generic.Exit) :=
  Execution p.image.code (Scalar.start l (Scalar.values xs) .contract) e

private theorem remaining_value (h : remaining.Adequate p l) (a b : Nat)
    (ha : a < 256) (hb : b < 256) :
    (a+b ≤ 60 → contractExit p l [a,b] (.returned (.word (60-a-b)))) ∧
      (60 < a+b ↔ contractExit p l [a,b] .denied) := by
  have fits : Scalar.witnessOk remaining.params [a,b] = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ha,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb,rfl⟩⟩
  obtain ⟨ok,ret,exc⟩ := h.point _ (Scalar.witness_represents fits)
  unfold Scalar.Clause.eval at ret exc
  rw [ite_eq_left ok] at ret exc
  change (some (decide (a+b ≤ 60)) = some false ↔ _) at exc
  refine ⟨fun d => ?_,by simpa only [Option.some.injEq,decide_eq_false_iff_not,Nat.not_le] using exc⟩
  obtain ⟨n,fin,post⟩ := ret (congrArg some (decide_eq_true d))
  change (if _ then some (decide (n+a+b = 60)) else none) = some true at post
  split at post
  · have eq := of_decide_eq_true (Option.some.inj post)
    rw [show 60-a-b = n by omega]
    exact fin
  · contradiction

private theorem midpoint_value (h : midpoint.Adequate p l) (lo hi : Nat)
    (a : lo < 2^32) (b : hi < 2^32) :
    (lo < hi → contractExit p l [lo,hi] (.returned (.word ((lo+hi)/2))) ∧
      Mean lo hi ((lo+hi)/2)) ∧ (hi ≤ lo ↔ contractExit p l [lo,hi] .denied) := by
  have fits : Scalar.witnessOk midpoint.params [lo,hi] = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,Bool.and_eq_true_iff.mpr ⟨decide_eq_true b,rfl⟩⟩
  obtain ⟨_,ret,exc⟩ := h.point _ (Scalar.witness_represents fits)
  change (some (decide (lo < hi)) = some false ↔ _) at exc
  refine ⟨fun d => ?_,by simpa only [Option.some.injEq,decide_eq_false_iff_not,Nat.not_lt] using exc⟩
  obtain ⟨n,fin,post⟩ := ret (congrArg some (decide_eq_true d))
  change Mean lo hi n at post
  rw [← post.2.2.1]
  exact ⟨fin,post⟩

theorem remaining_semantics :
    ∃ p l, V31.decodeModule remainingBIR = some p ∧ Scalar.layout p remaining.name = some l ∧
      contractExit p l [0,0] (.returned (.word 60)) ∧
      ∀ a b, a < 256 → b < 256 →
        (a+b ≤ 60 → contractExit p l [a,b] (.returned (.word (60-a-b)))) ∧
        (60 < a+b ↔ contractExit p l [a,b] .denied) := by
  obtain ⟨p,l,h,sig,ok⟩ := remaining_adequate
  exact ⟨p,l,h,sig,(remaining_value ok 0 0 (by decide) (by decide)).1 (by decide),remaining_value ok⟩

theorem midpoint_semantics :
    ∃ p l, V31.decodeModule midpointBIR = some p ∧ Scalar.layout p midpoint.name = some l ∧
      contractExit p l [0,1] (.returned (.word 0)) ∧
      ∀ lo hi, lo < 2^32 → hi < 2^32 →
        (lo < hi → contractExit p l [lo,hi] (.returned (.word ((lo+hi)/2))) ∧
          Mean lo hi ((lo+hi)/2)) ∧ (hi ≤ lo ↔ contractExit p l [lo,hi] .denied) := by
  obtain ⟨p,l,h,sig,ok⟩ := midpoint_adequate
  exact ⟨p,l,h,sig,((midpoint_value ok 0 1 (by decide) (by decide)).1 (by decide)).1,midpoint_value ok⟩

theorem double_semantics :
    ∃ p l, V31.decodeModule doubleBIR = some p ∧ Recursion.Side.signatureAt p double.name = some l ∧
      Scalar.Bounded.Returns p l 5 10 ∧
      ∀ n, n ≤ 1000000 → Scalar.Bounded.Returns p l n (2*n) := by
  obtain ⟨p,l,h,sig,ok⟩ := double_adequate
  exact ⟨p,l,h,sig,ok.admitted.2,fun n d => ok.point n (decide_eq_true d)⟩

/- Certify the corrupted translator controls too. The altered graph reuses
   the real library, specification, private lemmas, dependencies and labels.
   The test-only frame writer separately regenerates all digests for both
   raw CLIs. Only the arithmetic guard is absent from the two new goals. -/
elab "guardFaultTables%" : term => do return Lean.toExpr (← guardFaultTables)

def missingGuard := guardFault frozenDouble guardFaultTables%
private def badBlocks := Graph.layout missingGuard
private theorem bad0 : Segments.ThroughBlocks badBlocks 0 2000000 := rfl
private theorem bad1 : Segments.ThroughBlocks badBlocks 1 1719877 := double1
private theorem bad2 : Segments.ThroughBlocks badBlocks 2 1719689 := double2
private theorem bad3 : Segments.ThroughBlocks badBlocks 3 1677297 := double3

theorem guard_fault_checked : checkGraph 2000000 missingGuard = true := by
  have ok : Graph.admissible missingGuard = true := by decide +kernel
  have run : Segments.remainingGraph .start badBlocks 2000000 = some 1668257 :=
    Segments.afterBlock bad0 bad1 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    Segments.afterBlock bad1 bad2 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    Segments.afterBlock bad2 bad3 (by decide +kernel) (by decide +kernel) (by decide) (by decide) <|
    by decide +kernel
  unfold badBlocks at run
  rw [checkGraph,ok,run]
  rfl

theorem guard_fault_refused :
    checkGraph 2000000 missingGuard = true ∧
    alteredRoots double doubleBIR missingGuard omitGuard (2^62) 0 (2^63) = true ∧
    double.verify doubleBIR missingGuard = false ∧
    Refusal.Trace doubleBIR double.name (2^62) (.trap .overflow (some 0)) :=
  ⟨guard_fault_checked,by decide +kernel,by decide +kernel,Refusal.guard_refused.1⟩

theorem branch_fault_refused :
    checkModule 2000000 midpoint_u32.1 midpoint_u32.2 = true ∧
    midpoint.validate (flipBranch midpointBIR) 256 midpoint_u32.1 = false ∧
    (∃ p l, V31.decodeModule (flipBranch midpointBIR) = some p ∧ Scalar.layout p midpoint.name = some l ∧
      contractExit p l [0,1] .denied) ∧
    ∀ fuel m ps budget, checkModule fuel m ps = true →
      midpoint.validate (flipBranch midpointBIR) budget m = false :=
  ⟨midpoint_u32_checked,by decide +kernel,Refusal.branch_refused⟩

#print axioms remaining_validated
#print axioms midpoint_validated
#print axioms double_validated
#print axioms remaining_adequate
#print axioms midpoint_adequate
#print axioms double_adequate
#print axioms remaining_semantics
#print axioms midpoint_semantics
#print axioms double_semantics
#print axioms guard_fault_checked
#print axioms guard_fault_refused
#print axioms branch_fault_refused

open Lean in
run_cmd
  for thm in [``remaining_validated, ``midpoint_validated, ``double_validated,
              ``remaining_adequate, ``midpoint_adequate, ``double_adequate,
              ``remaining_semantics, ``midpoint_semantics, ``double_semantics,
              ``guard_fault_checked, ``guard_fault_refused, ``branch_fault_refused] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
