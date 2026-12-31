import OathKernel.InterfacePaper

open OathKernel
namespace Paper

theorem comp_iff_level : ∀ w F, Comp w F ↔ Level w F := @OathKernel.comp_iff_level

theorem comp_order : ∀ u v, (∀ F, Comp u F → Comp v F) ↔ RankLE u v := @OathKernel.comp_order

theorem rank_forms : ∀ v, Desc v ↔ ∃ w, rankWord w = v := @OathKernel.rank_forms

theorem word_well_founded : WellFounded lowerWord := @OathKernel.word_well_founded

theorem comp_separation : ∀ {u v}, lowerWord u v → ∀ F, Comp u F → ∀ p, F p ≠ tower v p :=
  @OathKernel.comp_separation

theorem principal_level : ∀ u v, Incl u v ↔ Level v (tower u) := @OathKernel.principal_level

theorem jump_complete : ∀ (i : Nat) (F : Operator),
    Describes (i+1) F ↔ ∃ G, Describes 0 G ∧ F = G ∘ jump i :=
  @OathKernel.jump_complete

theorem mediator_ranks : ∀ i b, rankWord (requiredWord b 0) = [0] ∧
    rankWord (requiredWord false (i+1)) = [i,0] ∧
    rankWord (requiredWord true (i+1)) = [i+1] := @OathKernel.mediator_ranks

theorem forced_mediator : ∀ w b k p,
    (∃ F, Comp w F ∧ Between b k p (F p)) ↔ RankLE (requiredWord b k) w :=
  @OathKernel.forced_mediator

theorem visits_exact : ∀ k m F, visitClass k m F ↔ Level (rounds k m) F := @OathKernel.visits_exact

theorem visits_add : ∀ k m n F,
    visitClass k (m+n) F ↔ ∃ G H, visitClass k m G ∧ visitClass k n H ∧ F = G ∘ H :=
  @OathKernel.visits_add

theorem mediator_visits : ∀ i m p,
    ((∃ F, visitClass i m F ∧ Between false (i+1) p (F p)) ↔ 2 ≤ m) ∧
    ¬∃ F, visitClass i m F ∧ Between true (i+1) p (F p) := @OathKernel.mediator_visits

theorem history_order : ∀ {d e : Nat} {m n : Tree}, flag m ≠ m →
    ((∀ p, relatesHistory (d+1) m p → relatesHistory (e+1) n p) ↔ m = n ∧ e ≤ d) :=
  @OathKernel.history_order

theorem agreeOnRuns : ∀ {ω P x t}, ServiceCoupling ω P → Synchronized ω x t →
    x = t.left ∧ (P (.fork x t) ↔ x = t.left) := @OathKernel.agreeOnRuns

theorem sameOnRuns : ∀ {ω P Q x t}, ServiceCoupling ω P → ServiceCoupling ω Q →
    Synchronized ω x t → (P (.fork x t) ↔ Q (.fork x t)) := @OathKernel.sameOnRuns

theorem split_zero : SplitProof 0 direct0Pin direct0Proof into0Pin into0Proof
    fromTable0Pin fromTable0Proof := @OathKernel.split_zero

theorem split_one : SplitProof 1 direct1Pin direct1Proof into1Pin into1Proof
    fromTable1Pin fromTable1Proof := @OathKernel.split_one

theorem no_replacement : ∀ {k i : Nat} {s : Request} {pin : Bytes} {ps : List Row},
    decode pin = some ps → load ps = some s →
    formula s.nodes i = true → depth s.nodes i ≤ k → ∀ ω : Relations,
    ¬Mediates k ω (denotes (semantics ps) i (ω 0)) := @OathKernel.no_replacement

end Paper
