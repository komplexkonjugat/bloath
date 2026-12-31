import OathKernel.KernelApplication

open OathKernel
namespace Paper

theorem service_passes : ∀ ω x,
    Pass (immediateDevice ω).immediate (historyDevice ω).suspended Eq 2 x (false, history x) ∧
    Pass (historyDevice ω).suspended (immediateDevice ω).immediate Eq 1 (false, history x) x :=
  @OathKernel.service_passes

theorem service_build : ∀ {t : Table} {rs : List Row} {i : Nat} {F : Operator},
    readNodes genericBase rs = some (t,[]) → (rs.length+821 ≤ cap → Small rs) →
    formula t i = true → absent t i 62 →
    (∀ ω d, Model ω t d → ∀ ρ, (d i ρ).2 ↔ F (ω 0) (reg false ρ)) → WitnessProof F rs i :=
  @OathKernel.service_build

theorem finite_pin_gap : ∀ {C : Operator} {t : Table} {i : Nat} {pin : Bytes} {g : Grants} {a s : Nat},
    request pin = some (goal t g a i s) → absent t i 62 → t.size ≤ 64687 →
    (∀ ω d, Model ω t d → ∀ ρ, (d i ρ).2 ↔ C (ω 0) (reg false ρ)) → defeats C t.size :=
  @OathKernel.finite_pin_gap

theorem proof_directory : ∀ u v p,
    (∃ C, Level v C ∧ ValidFamily C ∧ servesProofs u C p) ↔ lowerWord u v :=
  @OathKernel.proof_directory

theorem producer_bytes : servicePin.length = 756 ∧ privateCert.length = 8079 ∧
    wholeCert.length = 11043 := @OathKernel.producer_bytes

theorem fanout_controls :
    Fan.Measurement serviceBase privateCert wholeCert 1 8131 11095 ∧
    Fan.Measurement serviceBase privateCert wholeCert 8 8677 11641 ∧
    Fan.Measurement serviceBase privateCert wholeCert 64 13045 16009 := @OathKernel.fanout_controls

theorem proposal_control : ∀ b, tracks stateEquality (constantProposal b) 298 ∧
    couplingPin.length+(serviceRows (constantProposal b) 298).length = 822 ∧
    check 822 (statement couplingPin)
      (certificate couplingPin (serviceRows (constantProposal b) 298)) = .closed ∧
    (statement couplingPin).length = 756 ∧
    (certificate couplingPin (serviceRows (constantProposal b) 298)).length = 10692 :=
  @OathKernel.proposal_control

theorem different_proposals :
    certificate couplingPin (serviceRows (constantProposal true) 298) ≠
    certificate couplingPin (serviceRows (constantProposal false) 298) := @OathKernel.different_proposals

theorem whole_relation : tracks (fun _ => wholeHistory zeroMarker) wholeHeads 325 :=
  @OathKernel.whole_relation

end Paper
