import OathKernel.GamesSupplement

open OathKernel
namespace Paper

theorem binary_universal : ∀ {X A : Type} (r : Board X A) (e : Listing X) (q : Listing A) (x : X),
    AllObservations (enumeratedSystem r e q) (entryPoint x) ∧
    (Answers (enumeratedSystem r e q) (entryPoint x) ↔ Win r x) := @OathKernel.binary_universal

theorem binary_listed_failure : ∃ (S : System (Location Unit) Bool Unit) (x : Location Unit),
    Listed S ∧ AllObservations S x ∧ ¬Answers S x := @OathKernel.binary_listed_failure

theorem signed_extraction : (ExtractSigned ↔ GraphSteps) ∧ (ChooseGraphs ↔ GraphSteps) ∧
    ∃ c, Template c ∧ (ExtractTable c ↔ GraphSteps) := @OathKernel.signed_extraction

theorem interpret_cost : InterpretSigned ↔ ExcludedMiddle := @OathKernel.interpret_cost

theorem signed_jump : (together id simulationQuery = jump 0) ↔ ExcludedMiddle := @OathKernel.signed_jump

theorem strategy_code_cost : StrategyCodes ↔ GraphSteps ∧ GraphCodes := @OathKernel.strategy_code_cost

theorem coded_collapse : GraphSteps → GraphCodes → ∀ k F, GameVisits k F ↔ Describes 0 F :=
  @OathKernel.coded_collapse

theorem coded_gap : GraphSteps → GraphCodes → ∀ p, ∃ F, Native true 1 1 F ∧
    ∀ k G, GameVisits k G → G p ≠ F p := @OathKernel.coded_gap

theorem definite_no_codes : ∀ {p}, Definite p → ¬GraphCodes := @OathKernel.definite_no_codes

end Paper
