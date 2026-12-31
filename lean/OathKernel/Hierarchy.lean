import OathKernel.LocalTests

/- The level k+1 binder stores both the new interpretation and its
   level k evaluator. The converse lower bounds hold even at one
   specific value of the external predicate, however complicated. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

variable {A : Type} {s : A → Scope} {b : Bool} {n k : Nat}
  {p h r : A → Predicate} {F : Predicate → Predicate}

def lowerTest (d : Bool) (k : Nat) (p h : Predicate) (c x : Tree) :=
  ∃ q t, Extends p q ∧ Equations d k q h t ∧ query t c x

theorem Slice.two {P : A → Predicate → Predicate → Predicate}
    (u : Slice b n (deepScope b s) (fun z =>
      P z.old (first (first z.full)) (rest (first z.full)))) :
    Slice b (n+1) s (fun z x => ∃ q t, P z q t x) := by
  have pair := Slice.bind (P := fun z v => P z (first v) (rest v)) u
  exact pair.congr (fun _ _ => ⟨fun ⟨v,f⟩ => ⟨_,_,f⟩, fun ⟨q,t,f⟩ => ⟨packPred q t, f⟩⟩)

theorem represent_lower (d : Bool) (n k : Nat)
    (prev : ∀ {I : Type} {u : I → Scope} {f g v : I → Predicate},
      Readable u f → Readable u g → Readable u v →
      Slice b n u (fun z _ => Equations d k (f z) (g z) (v z)))
    (a : Readable s p) (e : Readable s h) :
    Slice b (n+1) s (fun z y => lowerTest d k (p z) (h z) y.left y.right) := by
  have both : Readable (deepScope b s) (fun z => first z.full) := .new
  apply Slice.two (P := fun z q t y =>
    Extends (p z) q ∧ Equations d k q (h z) t ∧ query t y.left y.right)
  exact ((a.child b).extension both.first).and ((prev both.first (e.child b) both.rest).and
    (both.rest.test (Routed.input.left.pair Routed.input.right)))

theorem represent_equations (d : Bool) (k n : Nat) (le : k ≤ n)
    (a : Readable s p) (e : Readable s h) (t : Readable s r) :
    Slice b n s (fun z _ => Equations d k (p z) (h z) (r z)) := by
  induction k generalizing n A with
  | zero =>
    simp only [Equations]
    exact a.laws e t (l := fun _ _ => zeroPred) .bot
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ n =>
      simp only [Equations]
      exact a.laws e t (l := fun z => lowerTest d k (p z) (parent d (r z)))
        (represent_lower d n k (fun f g v => ih n (Nat.le_of_succ_le_succ le) f g v)
          a (t.parent d))

theorem represent_at (d : Bool) (n : Nat) {a x : Tree → Tree} (f : Routed a) (g : Routed x) :
    Describes (n+1) (fun p y => rootEval d n p (a y) (x y)) := by
  have p : Readable baseScope (fun z => z) := .current
  have t : Readable (deepScope false baseScope) (fun z => first z.full) := .new
  have eq := represent_equations d n n (Nat.le_refl _) (p.child false) .zero t (b := false)
  have q := Slice.bind (P := fun p r y => Equations d n p zeroPred r ∧ query r (a y) (x y))
    (eq.and (t.test (f.pair g)))
  exact (base_slice ..).mp (q.congr (fun p y => projected_query d n p (a y) (x y)))

theorem Height.raise (u : Height k F) : Describes (k+1) F := by
  obtain ⟨c, h⟩ := u
  exact (represent_at true k (.constant c) .input).congr h

theorem Height.flat (u : Height 0 F) : Describes 0 F := by
  obtain ⟨c, h⟩ := u
  refine ⟨c, fun p x => ?_⟩
  have eq : evaluate true c 0 (baseScope p) = evaluate false c 0 (baseScope p) := by
    clear h x
    induction c using classify.induct with
    | case1 | case2 => rfl
    | case3 _ _ _ l r => rw [evaluate, evaluate, l, r]; rfl
  rw [← no_return]
  change evaluate false c 0 (baseScope p) x ↔ _
  rw [← eq]
  exact h _ _

/- A first introduction can be forgotten just before the lower test.
   The test does not use this private table when back = false. -/
theorem restart (k : Nat) : Height (k+1) (publicQuery false (k+1)) := by
  have p : Readable baseScope (fun z => z) := .current
  have t : Readable (deepScope true baseScope) (fun z => first z.full) := .new
  have l := represent_lower false k k (b := true)
    (fun f g v => represent_equations false k k (Nat.le_refl _) f g v) p .zero
  have eq : Slice true k (deepScope true baseScope)
      (fun z _ => Equations false (k+1) z.old zeroPred (first z.full)) :=
    (p.child true).laws .zero t (l := fun z => lowerTest false k z.old zeroPred) l.pop
  have q := Slice.bind (P := fun p r y => Equations false (k+1) p zeroPred r ∧ query r y y)
    (eq.and (t.test (Routed.input.pair .input)))
  exact q.congr (fun p y => projected_query false (k+1) p y y)

theorem no_depth_link (u : Describes k F) (p : Predicate) : ¬ Between false k p (F p) := by
  intro h
  apply diagonal_limit p u
  intro x
  rw [(forced_summary ..).mp h, public_false]

theorem no_height_link (u : Height k F) (p : Predicate) : ¬ Between true k p (F p) := by
  intro h
  apply height_limit k u p
  rw [(forced_summary ..).mp h]
  exact fun _ => .rfl

theorem strict_levels (k : Nat) :
    (∀ F, Describes (k+1) F → Height (k+1) F) ∧
    (∃ F, Height (k+1) F ∧ ¬Describes (k+1) F) ∧
    (∀ F, Height (k+1) F → Describes (k+2) F) ∧
    (∃ F, Describes (k+2) F ∧ ¬Height (k+1) F) := by
  refine ⟨fun _ h => h.height, ⟨_, restart k, fun f => no_depth_link f zeroPred ?_⟩,
    fun _ h => h.raise,
    ⟨publicQuery true (k+1), represent_at true _ .input .input,
      fun f => height_limit _ f zeroPred (fun _ => .rfl)⟩⟩
  exact (forced_summary ..).mpr rfl


end OathKernel
