import OathKernel.Mistakes

namespace OathKernel

set_option backward.match.sparseCases false

def LeastExponent (w q : Nat) :=
  0 < q ∧ w < 2^q ∧ ∀ j, 0 < j → j < q → 2^j ≤ w

theorem presentations_bound {m w k q : Nat} (e : Learns m w k) (t : LeastExponent w q) :
    m+1 ≤ k*q := by
  cases q with
  | zero => exact (Nat.not_lt_zero _ t.1).elim
  | succ => exact revision_bound e.enough t.2.1

def MinimumPresentations (m w k : Nat) :=
  Learns m w k ∧ ∀ j, Learns m w j → k ≤ j

theorem at_minimum {m w k : Nat} (yes : Learns m w (k+1)) (no : ¬Learns m w k) :
    MinimumPresentations m w (k+1) := by
  refine ⟨yes,fun j e => Nat.lt_of_not_ge (fun l => no ?_)⟩
  exact ((revision_exact ..).1).mpr (Feedback.monotone e.enough l)

theorem five_bits :
    MinimumPresentations 5 1 6 ∧ MinimumPresentations 5 2 3 ∧
    MinimumPresentations 5 5 3 ∧ MinimumPresentations 5 6 2 ∧
    MinimumPresentations 5 32 1 := by
  have step (k : Nat) : Learns 5 5 (k+2) ↔ Learns 3 5 (k+1) :=
    eventual_revisions (m := 5) (w := 5) (by decide) (by decide) k
  have a : Learns 3 5 2 := by
    rw [(revision_exact ..).1,array_step]
    exact ⟨1,by decide,array_one _ (by decide),(one_matrix ..).mpr (by decide)⟩
  have b : Learns 5 6 2 := by
    rw [(revision_exact ..).1,array_step]
    exact ⟨2,by decide,(array_two_iff (by decide)).mpr (by decide),
      (one_matrix ..).mpr (by decide)⟩
  have w2 := width_two (w := 2) (by decide) (by decide) 5
  exact ⟨⟨(width_one ..).mpr (Nat.le_refl _),fun _ h => (width_one ..).mp h⟩,
    at_minimum ((w2 3).mpr (by decide)) (fun e => (by decide : ¬(6 ≤ 2*2)) ((w2 2).mp e)),
    at_minimum ((step 1).mpr a)
      (fun e => (by decide : ¬(2^3 ≤ 5)) ((static_width ..).mp ((step 0).mp e))),
    at_minimum b (fun e => (by decide : ¬(2^5 ≤ 6)) ((static_width ..).mp e)),
    at_minimum ((static_width ..).mpr (by decide)) (fun e => e.enough)⟩

end OathKernel
