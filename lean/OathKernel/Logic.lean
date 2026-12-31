import OathKernel.Computation

/- A fact is a single-antecedent sequent. Conjunction packs local hypotheses.
   The support of an imported contract is tracked independently. -/
namespace OathKernel

set_option backward.match.sparseCases false

def unary (t : Table) (u : Plugs) (r : Row) (p : Fact) : Bool :=
  match r.op with
  | 48 => decide (r.a = p.a ∧ hd t r.b = .all p.b r.e ∧ fresh t p.a r.e ∧ r.f = 0)
  | 49 =>
    match u[r.e]? with
    | some s => decide (r.a = p.a ∧ hd t p.b = .all s.src s.v ∧ r.b = s.dst ∧ r.f = 0)
    | none => false
  | 50 =>
    match u[r.e]? with
    | some s => decide (r.a = p.a ∧ hd t r.b = .ex s.src s.v ∧ p.b = s.dst ∧ r.f = 0)
    | none => false
  | 51 => decide (hd t r.a = .ex p.a r.e ∧ r.b = p.b ∧ fresh t p.b r.e ∧ r.f = 0)
  | 52 => decide (hd t p.a = .conj r.a r.e ∧ hd t r.b = .imp r.e p.b ∧ r.f = 0)
  | 53 =>
    match hd t p.b with
    | .eq x y => decide (r.a = p.a ∧ hd t r.b = .eq y x ∧ r.e = 0 ∧ r.f = 0)
    | _ => false
  | 54 =>
    match u[r.e]?, u[r.f]? with
    | some s, some q => decide (s.src = p.a ∧ s.dst = r.a ∧ q.src = p.b ∧ q.dst = r.b ∧
        s.v = q.v ∧ s.arg = q.arg)
    | _, _ => false
  | 55 =>
    match u[r.e]?, u[r.f]? with
    | some s, some q => decide (r.a = p.a ∧ hd t p.b = .eq s.arg q.arg ∧
        hd t r.b = .eq s.dst q.dst ∧ s.src = q.src ∧ s.v = q.v)
    | _, _ => false
  | 56 => decide (r.a = p.a ∧ hd t r.b = .hide p.b r.e ∧ r.f = 0)
  | 57 => decide (hd t r.a = .hide p.a r.e ∧ r.b = p.b ∧ absent t p.b r.e ∧ r.f = 0)
  | _ => false

def transport (t : Table) (u : Plugs) (r : Row) (p q : Fact) : Bool :=
  match u[r.e]?, u[r.f]? with
  | some s, some w => decide (r.a = p.a ∧ r.a = q.a ∧ hd t p.b = .eq s.arg w.arg ∧
      q.b = s.dst ∧ r.b = w.dst ∧ s.src = w.src ∧ s.v = w.v)
  | _, _ => false

def binary (t : Table) (u : Plugs) (r : Row) (p q : Fact) : Bool :=
  match r.op with
  | 64 => decide (r.a = p.a ∧ p.b = q.a ∧ r.b = q.b ∧ r.e = 0 ∧ r.f = 0)
  | 65 => decide (r.a = p.a ∧ r.a = q.a ∧ hd t r.b = .conj p.b q.b ∧ r.e = 0 ∧ r.f = 0)
  | 66 => decide (hd t r.a = .disj p.a q.a ∧ r.b = p.b ∧ r.b = q.b ∧ r.e = 0 ∧ r.f = 0)
  | 67 => decide (r.a = p.a ∧ r.a = q.a ∧ hd t p.b = .imp q.b r.b ∧ r.e = 0 ∧ r.f = 0)
  | 68 =>
    match hd t p.b, hd t q.b with
    | .eq x y, .eq z w => decide (r.a = p.a ∧ r.a = q.a ∧ y = z ∧ hd t r.b = .eq x w ∧ r.e = 0 ∧ r.f = 0)
    | _, _ => false
  | 69 => transport t u r p q
  | 71 =>
    match hd t p.b, hd t q.b, hd t r.b with
    | .eq x X, .eq y Y, .eq z Z =>
      decide (r.a = p.a ∧ r.a = q.a ∧ hd t z = .fork x y ∧ hd t Z = .fork X Y ∧ r.e = 0 ∧ r.f = 0)
    | _, _, _ => false
  | _ => false

variable {ω : Relations} {t : Table} {u : Plugs} {d : Den} {r : Row} {p q : Fact}

theorem unary_sound (m : Model ω t d) (c : Correct u d) (hp : p.holds d)
    (ok : unary t u r p = true) : Entails d r.a r.b := by
  intro ρ a
  unfold unary at ok
  split at ok
  · obtain ⟨eq, g, f, _⟩ := of_decide_eq_true ok
    rw [m.atHead g]
    rw [eq] at a
    intro x
    apply hp
    rwa [m.free f]
  · split at ok
    next s hs =>
      obtain ⟨eq, g, e, _⟩ := of_decide_eq_true ok
      rw [eq] at a
      have h := hp ρ a
      rw [m.atHead g] at h
      rw [e, c.get hs ρ]
      exact h _
    contradiction
  · split at ok
    next s hs =>
      obtain ⟨eq, g, e, _⟩ := of_decide_eq_true ok
      rw [eq] at a
      have h := hp ρ a
      rw [e, c.get hs ρ] at h
      rw [m.atHead g]
      exact Exists.intro _ h
    contradiction
  · obtain ⟨g, e, f, _⟩ := of_decide_eq_true ok
    rw [m.atHead g] at a
    obtain ⟨x, h⟩ := a
    rw [e, ← m.free f ρ x]
    exact hp _ h
  · obtain ⟨g, e, _⟩ := of_decide_eq_true ok
    rw [m.atHead e]
    intro h
    apply hp
    rw [m.atHead g]
    exact And.intro a h
  · split at ok
    next g =>
      obtain ⟨eq, e, _⟩ := of_decide_eq_true ok
      rw [eq] at a
      have h := hp ρ a
      rw [m.atHead g] at h
      rw [m.atHead e]
      exact Eq.symm h
    contradiction
  · split at ok
    next s q hs hq =>
      obtain ⟨h, e, g, l, v, arg⟩ := of_decide_eq_true ok
      rw [← e, c.get hs ρ, h, v, arg] at a
      rw [← l, c.get hq ρ, g]
      exact hp _ a
    contradiction
  · split at ok
    next s q hs hq =>
      obtain ⟨eq, h, e, g, v⟩ := of_decide_eq_true ok
      rw [eq] at a
      have j := hp ρ a
      simp only [m.atHead h, meaning] at j
      simp only [m.atHead e, meaning, c.get hs ρ, c.get hq ρ, g, v, j]
    contradiction
  · obtain ⟨e, h, _⟩ := of_decide_eq_true ok
    rw [m.atHead h]
    refine Exists.intro (ρ.2 r.e) ?_
    rw [rel_same]
    exact hp ρ (e ▸ a)
  · obtain ⟨h, e, f, _⟩ := of_decide_eq_true ok
    rw [m.atHead h] at a
    obtain ⟨u, g⟩ := a
    rw [e, ← m.stable f ρ u]
    exact hp _ g
  contradiction

theorem transport_sound (m : Model ω t d) (c : Correct u d) (hp : p.holds d)
    (hq : q.holds d) (ok : transport t u r p q = true) : Entails d r.a r.b := by
  intro ρ a
  unfold transport at ok
  split at ok
  next s w hs hw =>
    obtain ⟨eq, eq', h, e, l, g, v⟩ := of_decide_eq_true ok
    have j := hp ρ (eq ▸ a)
    have k := hq ρ (eq' ▸ a)
    simp only [m.atHead h, meaning] at j
    rw [e, c.get hs ρ, g, v, j] at k
    rwa [l, c.get hw ρ]
  contradiction

theorem binary_sound (m : Model ω t d) (c : Correct u d) (hp : p.holds d)
    (hq : q.holds d) (ok : binary t u r p q = true) : Entails d r.a r.b := by
  intro ρ a
  unfold binary at ok
  split at ok
  · obtain ⟨x, y, z, _⟩ := of_decide_eq_true ok
    rw [z]
    apply hq
    rw [← y]
    exact hp ρ (x ▸ a)
  · obtain ⟨x, y, z, _⟩ := of_decide_eq_true ok
    rw [m.atHead z]
    exact And.intro (hp ρ (x ▸ a)) (hq ρ (y ▸ a))
  · obtain ⟨x, y, z, _⟩ := of_decide_eq_true ok
    rw [m.atHead x] at a
    rcases a with h|h
    · rw [y]; exact hp ρ h
    · rw [z]; exact hq ρ h
  · obtain ⟨x, y, z, _⟩ := of_decide_eq_true ok
    have h := hp ρ (x ▸ a)
    rw [m.atHead z] at h
    exact h (hq ρ (y ▸ a))
  · split at ok
    next f g =>
      obtain ⟨x, y, z, w, _⟩ := of_decide_eq_true ok
      have l := hp ρ (x ▸ a)
      have k := hq ρ (y ▸ a)
      simp only [m.atHead f, meaning, z] at l
      simp only [m.atHead g, meaning] at k
      rw [m.atHead w]
      exact Eq.trans l k
    contradiction
  · exact transport_sound m c hp hq ok ρ a
  · split at ok
    next f g h =>
      obtain ⟨x, y, z, w, _⟩ := of_decide_eq_true ok
      have l := hp ρ (x ▸ a)
      have k := hq ρ (y ▸ a)
      simp only [m.atHead f, meaning] at l
      simp only [m.atHead g, meaning] at k
      simp only [m.atHead h, meaning, m.atHead z, m.atHead w, l, k]
    contradiction
  contradiction

end OathKernel
