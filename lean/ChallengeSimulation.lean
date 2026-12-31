import OathKernel.SimulationPaper

open OathKernel
namespace Paper

theorem one_silent : ∀ {X : Type} {S : System X Bool Unit} {x : X},
    OneSilent S → BinaryTurns S → (∀ y, S.done y ()) →
    (Answers S x ↔ TraceTotal S x) ∧ (Answers S x ↔ Behavior S broadcast Eq x ()) ∧
    (Answers S x ↔ FinitePass S broadcast Eq 1 x ()) := @OathKernel.one_silent

theorem silent_general : (SilentLimit TwoSilent false ↔ CountableCD) ∧
    (SilentLimit AccessibleSilent false ↔ CountableCD) := @OathKernel.silent_general

theorem silent_decidable : (SilentLimit TwoSilent true ↔ LLPO) ∧
    (SilentLimit AccessibleSilent true ↔ LLPO) := @OathKernel.silent_decidable

theorem finite_silent : ∀ {X : Type} {S : System X Bool Unit} {x : X}
    {f : X → Option Bool → List X}, LLPO → ListsTurns S f → (∀ y, S.done y ()) →
    WellFounded (SilentOrder S) → FinitePass S broadcast Eq 1 x () → Answers S x :=
  @OathKernel.finite_silent

theorem pointwise_depth : ∀ {X : Type} {S : System X Bool Unit} {x : X}
    {f : X → Option Bool → List X}, ListsTurns S f → Acc (SilentOrder S) x →
    ∃ n, DepthOK S n x := @OathKernel.pointwise_depth

theorem weak_lists : ∀ {X : Type} {S : System X Bool Unit} {f : X → Option Bool → List X},
    ListsTurns S f → DepthFunction S →
    ∃ g : X → Bool → List X, ∀ x b y, y ∈ g x b ↔ EmitsOne S x b y := @OathKernel.weak_lists

theorem survey_exact : ∀ f,
    (FinitePass (surveySystem f) broadcast Eq 1 firstIndex () ↔ OpenRows f) ∧
    (Answers (surveySystem f) firstIndex ↔ Compatible f) ∧
    (Responds (surveySystem f) firstIndex ↔ ∃ v, Selects f v) := @OathKernel.survey_exact

theorem read_row : ∀ {a : Waiting.Rows} {g : List Bool → Waiting.State},
    g [] = Waiting.start →
    (∀ w b, EmitsOne (Waiting.source a) (g w) b (g (b :: w))) →
    ∀ i, a i (g (true :: List.replicate i false)).1.2 = true := @OathKernel.Waiting.read_row

theorem bounds_iff_dac : Bounds Nat ↔ DAC Nat Nat := @OathKernel.bounds_iff_dac

theorem dac_iff_sigma01 : DAC Nat Nat ↔ ChoiceFor Sigma01 := @OathKernel.dac_iff_sigma01

theorem dac_iff_delta01 : DAC Nat Nat ↔ ChoiceFor Delta01 := @OathKernel.dac_iff_delta01

theorem resolver_cost :
    (SingleReplies ↔ WKL) ∧ (BoundedUniformReplies ↔ WKL) ∧
    (AccessibleHistory ↔ UniformReplies) ∧ (UniformReplies ↔ WKL ∧ Bounds Nat) :=
  @OathKernel.resolver_cost

theorem history_cost : AccessibleHistory ↔ WKL ∧ Bounds Nat := @OathKernel.history_cost

theorem exact_extra : (WKL → UniformReplies) ↔ (WKL → Bounds Nat) := @OathKernel.exact_extra

end Paper
