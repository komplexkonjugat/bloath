import OathKernel.LearningSupplement

open OathKernel OathKernel.Feedback
namespace Paper

theorem revision_exact : ∀ m w k, (Learns m w k ↔ Enough w k (blank m)) ∧
    (Online m w k ↔ enoughBit w k (blank m) = true) := @OathKernel.revision_exact

theorem set_littlestone : ∀ {m w : Nat}, 0 < w → ∀ k (p : Face m),
    Enough w k p ↔ SetLittlestoneDim (hypotheses w p) < k := @OathKernel.set_littlestone

theorem greatest_depth : ∀ {m w : Nat} {p : Face m} {H : List (Matrix w m)},
    Models H p → 0 < w → ∀ k, Shattered H k ↔ k ≤ SetLittlestoneDim H :=
  @OathKernel.Feedback.greatest_depth

theorem raman_twelve : ∀ {m w : Nat}, 0 < w → ∀ (p : Face m) T,
    Optimal (hypotheses w p) T (min T (SetLittlestoneDim (hypotheses w p))) :=
  @OathKernel.Feedback.raman_twelve

theorem presentations_bound : ∀ {m w k q : Nat}, Learns m w k → LeastExponent w q →
    m+1 ≤ k*q := @OathKernel.presentations_bound

theorem five_bits : MinimumPresentations 5 1 6 ∧ MinimumPresentations 5 2 3 ∧
    MinimumPresentations 5 5 3 ∧ MinimumPresentations 5 6 2 ∧ MinimumPresentations 5 32 1 :=
  @OathKernel.five_bits

theorem eventual_revisions : ∀ {m w : Nat}, 2 ≤ w → binomial (w-1) ((w+1)/2) < m →
    ∀ k, Learns m w (k+2) ↔ Learns (m-2) w (k+1) := @OathKernel.eventual_revisions

theorem positive_small : ∀ {m w k : Nat}, w < 2^m →
    (Positive m w k ↔ Enough w k (blank m) ∧ LPO) ∧
    (PositiveOnline m w k ↔ Positive m w k) := @OathKernel.positive_small

theorem positive_large : ∀ {m w k : Nat}, 2^m ≤ w →
    (Positive m w k ↔ 0 < k ∧ (m = 0 ∨ LLPO)) ∧
    (PositiveOnline m w k ↔ Positive m w k) := @OathKernel.positive_large

end Paper
