import OathKernel.Logic

/- The binder x names the tree under induction. The second variable y
   must be independent of the motive. All other parameters remain free. -/
namespace OathKernel

set_option backward.match.sparseCases false

def inductionTest (t : Table) (u : Plugs) (r : Row) (p q : Fact) : Bool :=
  match u[r.a]?, u[r.e]?, u[r.f]? with
  | some right, some base, some step =>
    match hd t step.arg, hd t right.arg with
    | .fork x y, .var j =>
      decide (hd t p.a = .top ∧ hd t base.arg = .nil ∧ hd t x = .var base.v ∧
        y = right.arg ∧ j ≠ base.v ∧ fresh t r.b j ∧
        right.v = base.v ∧ step.v = base.v ∧
        base.src = r.b ∧ right.src = r.b ∧ step.src = r.b ∧
        p.b = base.dst ∧ hd t q.a = .conj r.b right.dst ∧ q.b = step.dst)
    | _, _ => false
  | _, _, _ => false

variable {ω : Relations} {t : Table} {u : Plugs} {d : Den} {r : Row} {p q : Fact}

theorem tree_rule {i j b : Nat} (m : Model ω t d) (neq : j ≠ i) (fr : fresh t b j)
    (base : ∀ ρ, (d b (set ρ i .nil)).2)
    (step : ∀ ρ, (d b ρ).2 → (d b (set ρ i (ρ.1 j))).2 →
      (d b (set ρ i (.fork (ρ.1 i) (ρ.1 j)))).2) (ρ : Env) : (d b ρ).2 := by
  suffices all : ∀ z, (d b (set ρ i z)).2 by
    simpa only [set_same] using all (ρ.1 i)
  intro z
  induction z with
  | nil => exact base ρ
  | fork l k hl hk =>
    have right : (set (set ρ i l) j k).1 j = k := by simp [set, updateVar]
    have left : (set (set ρ i l) j k).1 i = l := by simp [set, updateVar, Ne.symm neq]
    have aux (x : Tree) :
        d b (set (set (set ρ i l) j k) i x) = d b (set ρ i x) := by
      rw [commute _ neq, shadow, m.free fr]
    have pair := step (set (set ρ i l) j k)
    rw [right, left, aux, aux, m.free fr] at pair
    exact pair hl hk

theorem induction_sound (m : Model ω t d) (c : Correct u d) (hp : p.holds d)
    (hq : q.holds d) (ok : inductionTest t u r p q = true) : Entails d p.a r.b := by
  unfold inductionTest at ok
  split at ok
  next w z s hw hz hs =>
    split at ok
    next x y j hf hj =>
      obtain ⟨ht, hn, hx, rfl, neq, freshJ, wv, sv, zb, wb, sb, bp, aq, bq⟩ :=
        of_decide_eq_true ok
      intro ρ _
      refine tree_rule m neq freshJ ?_ ?_ ρ
      · intro σ
        have a := hp σ (by rw [m.atHead ht]; exact True.intro)
        rw [bp, c.get hz σ, zb, m.atHead hn] at a
        exact a
      · intro σ l k
        have a : (d q.a σ).2 := by
          rw [m.atHead aq]
          simp only [meaning, c.get hw σ, wb, wv, m.atHead hj]
          exact ⟨l, k⟩
        have b := hq σ a
        simp only [bq, c.get hs σ, sb, sv, m.atHead hf, m.atHead hx, m.atHead hj, meaning] at b
        exact b
    contradiction
  contradiction

/- If y occurs in P the right induction hypothesis can force y = nil. -/
def crooked (x y : Tree) : Prop := x = .nil ∨ y = .nil

theorem freshness_needed :
    (∀ y, crooked .nil y) ∧
    (∀ x y, crooked x y → crooked y y → crooked (.fork x y) y) ∧
    ∃ x y, ¬crooked x y := by
  refine ⟨fun _ => Or.inl rfl, ?_, .fork .nil .nil, .fork .nil .nil, ?_⟩
  · intro x y _ yy
    exact Or.inr (yy.elim id id)
  · rintro (h | h) <;> contradiction

end OathKernel
