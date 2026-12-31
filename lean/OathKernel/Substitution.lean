import OathKernel.Foundation

/- A plug certifies a substitution at one shared subexpression. No
   operation walks an expression. Shadowing affects only the step of a fold. -/
namespace OathKernel

set_option backward.match.sparseCases false

structure Plug where
  src : Nat
  dst : Nat
  v : Nat
  arg : Nat
  deriving DecidableEq

abbrev Plugs := Array Plug

def Plug.ok (p : Plug) (d : Den) :=
  ∀ ρ, d p.dst ρ = d p.src (set ρ p.v (d p.arg ρ).1)

def Correct (u : Plugs) (d : Den) := ∀ p ∈ u, Plug.ok p d

def subAt (u : Plugs) (p : Plug) (n i j : Nat) : Bool :=
  decide (u[n]? = some ⟨i, j, p.v, p.arg⟩)

def under (t : Table) (u : Plugs) (p : Plug) (n i j v : Nat) : Bool :=
  if v = p.v then decide (i = j ∧ n = 0)
  else decide (fresh t p.arg v) && subAt u p n i j

def liftCheck (t : Table) (u : Plugs) (p : Plug) (r : Row) : Bool :=
  match hd t p.src, hd t p.dst with
  | .fork x y, .fork X Y | .eq x y, .eq X Y | .conj x y, .conj X Y
  | .disj x y, .disj X Y | .imp x y, .imp X Y =>
    subAt u p r.c x X && subAt u p r.d y Y && decide (r.e = 0)
  | .left x, .left X | .right x, .right X =>
    subAt u p r.c x X && decide (r.d = 0 ∧ r.e = 0)
  | .atom x k, .atom X K | .probe x k, .probe X K | .hide x k, .hide X K =>
    subAt u p r.c x X && decide (k = K ∧ r.d = 0 ∧ r.e = 0)
  | .sel x y z, .sel X Y Z =>
    subAt u p r.c x X && subAt u p r.d y Y && subAt u p r.e z Z
  | .fold x z s i, .fold X Z S I =>
    subAt u p r.c x X && subAt u p r.d z Z && under t u p r.e s S i && decide (i = I)
  | .all x i, .all X I | .ex x i, .ex X I =>
    under t u p r.c x X i && decide (i = I ∧ i ≠ p.v ∧ r.d = 0 ∧ r.e = 0)
  | _, _ => false

def seed (t : Table) (r : Row) : Bool :=
  value t r.d && (value t r.a || formula t r.a) && decide
    (r.c < 64 ∧ r.e = 0 ∧ r.f = 0 ∧
      ((r.a = r.b ∧ fresh t r.a r.c) ∨ (hd t r.a = .var r.c ∧ r.b = r.d)))

def plugStep (t : Table) (u : Plugs) (r : Row) : Option Plug :=
  if r.op = 20 then
    if seed t r then some ⟨r.a, r.b, r.c, r.d⟩ else none
  else if r.op = 21 ∧ r.f = 0 then
    match u[r.c]? with
    | none => none
    | some q =>
      let p : Plug := ⟨r.a, r.b, q.v, q.arg⟩
      if liftCheck t u p r then some p else none
  else none

variable {ω : Relations} {t : Table} {d : Den} {r : Row} {u : Plugs} {p : Plug}
  {i j v n : Nat}

theorem Correct.get (c : Correct u d) (e : u[n]? = some p) : p.ok d :=
  c p (Array.mem_of_getElem? e)

theorem Correct.sub (c : Correct u d) (s : subAt u p n i j = true) (ρ : Env) :
    d j ρ = d i (set ρ p.v (d p.arg ρ).1) :=
  c.get (of_decide_eq_true s) ρ

theorem Correct.under (c : Correct u d) (m : Model ω t d) (s : under t u p n i j v = true)
    (ρ : Env) (x : Tree) :
    d j (set ρ v x) = d i (set (set ρ p.v (d p.arg ρ).1) v x) := by
  unfold OathKernel.under at s
  split at s
  next eq =>
    obtain ⟨rfl, _⟩ := of_decide_eq_true s
    rw [eq, shadow]
  next neq =>
    obtain ⟨f, a⟩ := Bool.and_eq_true_iff.mp s
    rw [c.sub a, m.free (of_decide_eq_true f), commute _ neq]

theorem seed_ok (m : Model ω t d) (s : seed t r = true) :
    Plug.ok ⟨r.a, r.b, r.c, r.d⟩ d := by
  intro ρ
  have f := of_decide_eq_true (Bool.and_eq_true_iff.mp s).2
  simp only
  rcases f.2.2.2 with ⟨e, h⟩ | ⟨e, h⟩
  · rw [← e, m.free h]
  · have var := congrFun (m.atHead e) (set ρ r.c (d r.d ρ).1)
    rw [var, h]
    -- The argument occupies the value sort.
    have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp s).1).1
    have prop : (d r.d ρ).2 = False := by
      rw [m.eval r.d]
      unfold value at a
      cases k : hd t r.d <;> rw [k] at a <;> first | contradiction | rfl
    simp [meaning, set, updateVar, ← prop]

theorem lift_ok (m : Model ω t d) (c : Correct u d) (s : liftCheck t u p r = true) :
    p.ok d := by
  intro ρ
  unfold liftCheck at s
  split at s <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  all_goals first | contradiction | skip
  all_goals
    rename_i ha hb
    rw [m.atHead ha, m.atHead hb]
    simp only [meaning]
  · rw [c.sub s.1.1, c.sub s.1.2]
  · rw [c.sub s.1.1, c.sub s.1.2]
  · rw [c.sub s.1.1, c.sub s.1.2]
  · rw [c.sub s.1.1, c.sub s.1.2]
  · rw [c.sub s.1.1, c.sub s.1.2]
  · rw [c.sub s.1]
  · rw [c.sub s.1]
  · rw [c.sub s.1, s.2.1]
  · rw [c.sub s.1, s.2.1]; rfl
  · simp only [c.sub s.1, s.2.1, m.data, rel_commute]
  · rw [c.sub s.1.1, c.sub s.1.2, c.sub s.2]
  · rw [c.sub s.1.1.1, c.sub s.1.1.2, ← s.2]
    simp only [c.under m s.1.2]
  · rw [← s.2.1]
    simp only [c.under m s.1]
  · rw [← s.2.1]
    simp only [c.under m s.1]

theorem plug_sound (m : Model ω t d) (c : Correct u d) (s : plugStep t u r = some p) :
    Correct (u.push p) d := by
  intro q h
  rcases Array.mem_push.mp h with old | rfl
  · exact c q old
  unfold plugStep at s
  split at s
  · split at s
    next eq => cases s; exact seed_ok m eq
    contradiction
  split at s
  · split at s
    · contradiction
    · dsimp only at s
      split at s
      next eq => cases s; exact lift_ok m c eq
      contradiction
  contradiction

end OathKernel
