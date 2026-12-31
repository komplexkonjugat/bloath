import OathKernel.Wire

namespace OathKernel

set_option backward.match.sparseCases false

variable {b c z n : Nat} {s : Request} {pin pin' cert : Bytes} {ps qs : List Row}

theorem exact_check :
    run b pin cert = some z ↔ ∃ p q a, Small p ∧ Small q ∧
      pin = statement p ∧ cert = certificate p q ∧
      p.length + q.length ≤ b ∧ p.length + q.length ≤ cap ∧
      load p = some a ∧ verify a q = some z := by
  constructor
  · intro h
    unfold run at h
    split at h
    next size =>
      cases ha : request pin with
      | none => rw [ha] at h; contradiction
      | some a =>
        cases hq : openProof pin cert with
        | none => rw [ha, hq] at h; contradiction
        | some q =>
          rw [ha, hq] at h
          obtain ⟨p, hp, ok⟩ := Option.bind_eq_some_iff.mp ha
          obtain ⟨sm, rfl⟩ := framing.mp hp
          obtain ⟨_, sn, rfl⟩ := proof_frame.mp hq
          obtain ⟨l, r⟩ := (size_policy p q b).mp size
          exact ⟨p, q, a, sm, sn, rfl, rfl, l, r, ok, h⟩
    contradiction
  · rintro ⟨p, q, a, sm, sn, rfl, rfl, l, r, ok, h⟩
    have hp : request (statement p) = some a :=
      Option.bind_eq_some_iff.mpr ⟨p, framing.mpr ⟨sm, rfl⟩, ok⟩
    have hq : openProof (statement p) (certificate p q) = some q :=
      proof_frame.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) r, sn, rfl⟩
    unfold run
    rw [ite_eq_left ((size_policy p q b).mpr ⟨l, r⟩), hp, hq]
    exact h

theorem sound (h : run b pin cert = some z) :
    ∃ a q, request pin = some a ∧ openProof pin cert = some q ∧ Scoped a ∧
      (∀ ω, ∃ d, Model ω a.nodes d) ∧ Checked a q z := by
  obtain ⟨p, q, a, sm, sn, rfl, rfl, _, l, k, v⟩ := exact_check.mp h
  obtain ⟨sc, total⟩ := load_total k
  exact ⟨a, q, Option.bind_eq_some_iff.mpr ⟨p, framing.mpr ⟨sm, rfl⟩, k⟩,
    proof_frame.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) l, sn, rfl⟩,
    sc, total, verify_sound sc total v⟩

theorem closed_iff : check b pin cert = .closed ↔ run b pin cert = some 0 := by
  unfold check
  split <;> rename_i eq <;> simp [eq]

theorem conditional_iff :
    check b pin cert = .conditional z ↔ run b pin cert = some z ∧ z ≠ 0 := by
  unfold check
  split
  next eq => simp [eq]
  next eq => simp [eq]; exact Eq.symm
  next i eq =>
    simp only [eq, Verdict.conditional.injEq, Option.some.injEq]
    exact ⟨fun h => ⟨h, h ▸ Nat.succ_ne_zero i⟩, And.left⟩

theorem closed_sound (h : check b pin cert = .closed) :
    ∃ a, request pin = some a ∧ Scoped a ∧
      ∀ ω, (∃ d, Model ω a.nodes d) ∧
      ∀ d, Model ω a.nodes d → Entails d a.domain a.observation := by
  obtain ⟨a, _, k, _, sc, total, ok⟩ := sound (closed_iff.mp h)
  exact ⟨a, k, sc, fun ω => ⟨total ω, fun _ => closed_entails ok.entails⟩⟩

theorem conditional_sound (h : check b pin cert = .conditional z) :
    z ≠ 0 ∧ ∃ a q, request pin = some a ∧ openProof pin cert = some q ∧
      Scoped a ∧ Checked a q z := by
  obtain ⟨e, n⟩ := conditional_iff.mp h
  obtain ⟨a, q, k, l, sc, _, ok⟩ := sound e
  exact ⟨n, a, q, k, l, sc, ok⟩

theorem literal_binding (h : run b pin cert = some z) (e : run c pin' cert = some n) :
    pin = pin' ∧ z = n := by
  obtain ⟨p, q, s, sm, sn, rfl, rfl, _, l, ok, hq⟩ := exact_check.mp h
  obtain ⟨p', q', s', sm', sn', rfl, eq, _, l', ok', hq'⟩ := exact_check.mp e
  have size : p.length < 65536 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) l)
  have size' : p'.length < 65536 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) l')
  simp only [certificate, List.cons.injEq] at eq
  have len : p.length = p'.length := by
    have v : word (low p.length) (high p.length) = word (low p'.length) (high p'.length) := by
      rw [eq.2.2.1, eq.2.2.2.1]
    rwa [word_parts size, word_parts size'] at v
  have same := List.append_inj_left eq.2.2.2.2
    (by rw [statement_length, statement_length, len])
  refine ⟨same, ?_⟩
  have req : request (statement p) = some s :=
    Option.bind_eq_some_iff.mpr ⟨p, framing.mpr ⟨sm, rfl⟩, ok⟩
  have req' : request (statement p') = some s' :=
    Option.bind_eq_some_iff.mpr ⟨p', framing.mpr ⟨sm', rfl⟩, ok'⟩
  have v : openProof (statement p) (certificate p q) = some q :=
    proof_frame.mpr ⟨Nat.le_of_lt_succ size, sn, rfl⟩
  have v' : openProof (statement p') (certificate p q) = some q' :=
    proof_frame.mpr ⟨Nat.le_of_lt_succ size', sn', by
      simp only [certificate, List.cons.injEq]; exact eq⟩
  rw [same, req'] at req
  rw [same, v'] at v
  cases req
  cases v
  exact Option.some.inj (hq.symm.trans hq')

theorem threshold (h : run b pin cert = some z) (k : Nat) :
    run k pin cert = some z ↔ cert.length ≤ 6 + 13 * k := by
  unfold run at *
  split at h
  next limits =>
    split
    next good =>
      exact iff_of_true h (Nat.le_trans good.2
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.min_le_left k cap)) _))
    next bad =>
      refine iff_of_false (by intro h; contradiction) (fun small => bad ⟨limits.1, ?_⟩)
      by_cases le : k ≤ cap
      · rwa [Nat.min_eq_left le]
      · rw [Nat.min_eq_right (Nat.le_of_not_ge le)]
        exact Nat.le_trans limits.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.min_le_right b cap)) _)
  contradiction

end OathKernel
