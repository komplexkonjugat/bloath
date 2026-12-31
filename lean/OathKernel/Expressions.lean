import OathKernel.Resources

/- A small fragment of the actual expression rows. All variable occurrences
   and all fold binders in these programs use slot 0. No ambient relation or
   extra name is available to the construction. -/
namespace OathKernel

set_option backward.match.sparseCases false

def Simple (r : Row) : Prop :=
  r.op = 0 ∨ (r.op = 1 ∧ r.a = 0) ∨ r.op = 2 ∨ r.op = 3 ∨ r.op = 4 ∨
  (r.op = 6 ∧ r.d = 0)

inductive Writes : Table → List Row → Table → Prop where
  | nil {t : Table} : Writes t [] t
  | push {t v : Table} {rs : List Row} {r : Row} :
      Simple r → r.op < 16 → arity t r.expr = true → (t.size ≤ cap → r.small) →
      Writes (add t r.expr) rs v → Writes t (r :: rs) v

variable {t u v : Table} {rs qs : List Row} {i j : Nat} {ω : Relations} {d : Den}
  {f g : Env → Tree}

theorem Writes.join (x : Writes t rs u) (y : Writes u qs v) : Writes t (rs ++ qs) v := by
  induction x with
  | nil => exact y
  | push a b c e _ ih => exact .push a b c e (ih y)

theorem Writes.read (x : Writes t rs v) : readNodes t rs = some (v, []) := by
  induction x with
  | nil => rfl
  | push _ lt ok _ _ ih => rw [readNodes, ite_eq_left (Or.inl lt), ite_eq_left ok]; exact ih

theorem Writes.simple (x : Writes t rs v) : ∀ r ∈ rs, Simple r := by
  induction x with
  | nil => intro _ h; contradiction
  | push a _ _ _ _ ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | m
    · exact a
    · exact ih r m

theorem Writes.small (x : Writes t rs v) (size : t.size + rs.length ≤ cap) : Small rs := by
  induction x with
  | nil => intro _ h; contradiction
  | push _ _ _ s _ ih =>
    intro r h
    rcases List.mem_cons.mp h with rfl | m
    · exact s (Nat.le_trans (Nat.le_add_right ..) size)
    · apply ih _ r m
      rw [add, Array.size_push, Nat.succ_add]
      exact size

theorem Writes.head (x : Writes t rs v) (lt : i < t.size) : hd v i = hd t i := by
  induction x with
  | nil => rfl
  | push _ _ _ _ _ ih =>
    rw [ih (by rw [add, Array.size_push]; exact Nat.lt_succ_of_lt lt)]
    rw [hd, old_peek (Nat.ne_of_lt lt)]; rfl

structure Holds (t : Table) (i : Nat) (f : Env → Tree) : Prop where
  data : value t i = true
  eval : ∀ {v rs ω d}, Writes t rs v → Model ω v d → ∀ ρ, (d i ρ).1 = f ρ

theorem Holds.later (y : Holds t i f) (w : Writes t rs v) : Holds v i f := by
  constructor
  · unfold value
    rw [w.head (value_lt y.data)]
    exact y.data
  · exact fun a b => y.eval (w.join a) b

def Built (f : Env → Tree) := ∀ t, ∃ rs v i, Writes t rs v ∧ Holds v i f

theorem latest {r : Row} (x : Writes (add t r.expr) rs v) (m : Model ω v d) :
    d t.size = meaning ω d r.expr := by
  apply m.atHead
  rw [x.head (by rw [add, Array.size_push]; exact Nat.lt_succ_self _), hd, new_peek]

theorem built_zero : Built (fun _ => .nil) := by
  intro t
  let r : Row := { op := 0 }
  refine ⟨[r], _, t.size, .push (.inl rfl) (by decide) rfl (fun _ => ?_) .nil, ?_, ?_⟩
  · simp [Row.small, r]
  · rw [value, hd, new_peek]; rfl
  · intro v rs ω d x m ρ
    rw [latest x m]; rfl

theorem built_input : Built (fun ρ => ρ.1 0) := by
  intro t
  let r : Row := { op := 1 }
  refine ⟨[r], _, t.size, .push (.inr (.inl ⟨rfl, rfl⟩)) (by decide) rfl
    (fun _ => ?_) .nil, ?_, ?_⟩
  · simp [Row.small, r]
  · rw [value, hd, new_peek]; rfl
  · intro v rs ω d x m ρ
    rw [latest x m]; rfl

theorem small_slot (y : Holds t i f) (size : t.size ≤ cap) : i < 65536 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (value_lt y.data)) size)

theorem built_fork (a : Built f) (b : Built g) : Built (fun ρ => .fork (f ρ) (g ρ)) := by
  intro t
  obtain ⟨ps, u, i, l, first⟩ := a t
  obtain ⟨qs, v, j, h, right⟩ := b u
  have left := first.later h
  let r : Row := { op := 2, a := i, b := j }
  have ok : arity v r.expr = true := Bool.and_eq_true_iff.mpr ⟨left.data, right.data⟩
  have w : Writes v [r] (add v r.expr) := .push (.inr (.inr (.inl rfl))) (of_decide_eq_true rfl) ok
    (fun size => by simp [r, Row.small, small_slot left size, small_slot right size]) .nil
  refine ⟨_, _, v.size, (l.join h).join w, ?_, ?_⟩
  · rw [value, hd, new_peek]; rfl
  · intro v' rs ω d x m ρ
    rw [latest x m]
    change Tree.fork (d i ρ).1 (d j ρ).1 = _
    rw [left.eval (w.join x) m, right.eval (w.join x) m]

theorem built_left (a : Built f) : Built (fun ρ => (f ρ).left) := by
  intro t
  obtain ⟨ps, v, i, l, y⟩ := a t
  let r : Row := { op := 3, a := i }
  have w : Writes v [r] (add v r.expr) := .push (.inr (.inr (.inr (.inl rfl))))
    (of_decide_eq_true rfl) y.data
    (fun size => by simp [r, Row.small, small_slot y size]) .nil
  refine ⟨_, _, v.size, l.join w, ?_, ?_⟩
  · rw [value, hd, new_peek]; rfl
  · intro v' rs ω d x m ρ
    rw [latest x m]
    exact congrArg Tree.left (y.eval (w.join x) m ρ)

theorem built_right (a : Built f) : Built (fun ρ => (f ρ).right) := by
  intro t
  obtain ⟨ps, v, i, l, y⟩ := a t
  let r : Row := { op := 4, a := i }
  have w : Writes v [r] (add v r.expr) := .push (.inr (.inr (.inr (.inr (.inl rfl)))))
    (of_decide_eq_true rfl) y.data (fun size => by simp [r, Row.small, small_slot y size]) .nil
  refine ⟨_, _, v.size, l.join w, ?_, ?_⟩
  · rw [value, hd, new_peek]; rfl
  · intro v' rs ω d x m ρ
    rw [latest x m]
    exact congrArg Tree.right (y.eval (w.join x) m ρ)

theorem built_fold {s : Tree → Tree} (a : Built f) (b : Built g)
    (body : Built (fun ρ => s (ρ.1 0))) : Built (fun ρ => Tree.fold (g ρ) s (f ρ)) := by
  intro t
  obtain ⟨ps, u, i, l, first⟩ := a t
  obtain ⟨qs, v, j, h, second⟩ := b u
  obtain ⟨rs, v', k, tail, step⟩ := body v
  have input := first.later (h.join tail)
  have seed := second.later tail
  let r : Row := { op := 6, a := i, b := j, c := k }
  have ok : arity v' r.expr = true := by
    change (value v' i && value v' j && value v' k && decide (0 < 64)) = true
    rw [input.data, seed.data, step.data]; rfl
  have w : Writes v' [r] (add v' r.expr) := .push (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    (of_decide_eq_true rfl) ok
    (fun size => by simp [r, Row.small, small_slot input size, small_slot seed size,
      small_slot step size]) .nil
  refine ⟨_, _, v'.size, ((l.join h).join tail).join w, ?_, ?_⟩
  · rw [value, hd, new_peek]; rfl
  · intro t' ss ω d x m ρ
    have same : (fun a => (d k (set ρ 0 a)).1) = s := by
      funext a
      exact step.eval (w.join x) m (set ρ 0 a)
    rw [latest x m]
    change Tree.fold (d j ρ).1 (fun a => (d k (set ρ 0 a)).1) (d i ρ).1 = _
    rw [input.eval (w.join x) m, seed.eval (w.join x) m, same]

end OathKernel
