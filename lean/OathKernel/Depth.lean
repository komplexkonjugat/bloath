import OathKernel.Coordinates
import OathKernel.Readout

/- A syntactic depth bound on paths through the actual expression table.
   The auxiliary fuel is any strict upper bound on the root slot. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def depthStep (d : Nat → Nat) : Head → Nat
  | .hide x _ => d x + 1
  | .left x | .right x | .atom x _ | .probe x _ | .all x _ | .ex x _ => d x
  | .fork x y | .eq x y | .conj x y | .disj x y | .imp x y => max (d x) (d y)
  | .sel x y z | .fold x y z _ => max (d x) (max (d y) (d z))
  | _ => 0

def depthAt (t : Table) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => depthStep (depthAt t k) (hd t i)

def depth (t : Table) := depthAt t t.size

def Covered (n : Nat) (v : Relations → Env → Tree × Prop) :=
  ∀ c : Coordinates,
    DataMap (fun p x => (v (c.service p) (c.env p x)).1) ∧
    Describes n (fun p x => (v (c.service p) (c.env p x)).2)

variable {d : Relations → Den} {t : Table} {n i k : Nat}

theorem head_covered {h : Head} {rk : Nat → Nat}
    (ih : ∀ j, j < k → ∀ m, rk j ≤ m → Covered m (fun w => d w j))
    (bd : before k h) (le : depthStep rk h ≤ n) :
    Covered n (fun w => meaning w (d w) h) := by
  intro c
  cases h <;> simp only [depthStep, Nat.max_le, before] at bd le <;> simp only [meaning]
  case bad | nil | bot => exact ⟨.nil, .bot⟩
  case top => exact ⟨.nil, .one⟩
  case var j => exact ⟨c.data j, .bot⟩
  case left => exact ⟨(ih _ bd _ le c).1.left, .bot⟩
  case right => exact ⟨(ih _ bd _ le c).1.right, .bot⟩
  case fork => exact ⟨(ih _ bd.1 _ le.1 c).1.pair (ih _ bd.2 _ le.2 c).1, .bot⟩
  case sel =>
    exact ⟨(ih _ bd.1 _ le.1 c).1.select (ih _ bd.2.1 _ le.2.1 c).1
      (ih _ bd.2.2 _ le.2.2 c).1, .bot⟩
  case fold x y z j =>
    exact ⟨(ih _ bd.1 _ le.1 c).1.fold (ih _ bd.2.1 _ le.2.1 c).1
      (ih z bd.2.2 _ le.2.2 (c.push j)).1, .bot⟩
  case eq => exact ⟨.nil, (ih _ bd.1 _ le.1 c).1.eq (ih _ bd.2 _ le.2 c).1⟩
  case conj => exact ⟨.nil, (ih _ bd.1 _ le.1 c).2.and (ih _ bd.2 _ le.2 c).2⟩
  case disj => exact ⟨.nil, (ih _ bd.1 _ le.1 c).2.or (ih _ bd.2 _ le.2 c).2⟩
  case imp => exact ⟨.nil, (ih _ bd.1 _ le.1 c).2.imp (ih _ bd.2 _ le.2 c).2⟩
  case all _ j => exact ⟨.nil, (ih _ bd _ le (c.push j)).2.all⟩
  case ex _ j => exact ⟨.nil, (ih _ bd _ le (c.push j)).2.ex⟩
  case atom _ j => exact ⟨.nil, (ih _ bd _ le c).1.test (c.external j)⟩
  case probe _ j => exact ⟨.nil, (ih _ bd _ le c).1.test (c.bound j)⟩
  case hide a j =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ n =>
      exact ⟨.nil, enters c j (fun w ρ => (d w a ρ).2)
        (ih _ bd n (Nat.le_of_succ_le_succ le) (c.enter j)).2⟩

theorem table_covered (m : ∀ w, Model w t (d w)) (k i : Nat) (lt : i < k)
    (n : Nat) (rank : depthAt t k i ≤ n) : Covered n (fun w => d w i) := by
  induction k generalizing i n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ k ih =>
    have child := (m (fun _ _ => False)).ordered i
    have step : ∀ j, j < i → ∀ v, depthAt t k j ≤ v → Covered v (fun w => d w j) :=
      fun j b => ih j (Nat.lt_of_lt_of_le b (Nat.le_of_lt_succ lt))
    have eq : (fun w => d w i) = (fun w => meaning w (d w) (hd t i)) :=
      funext fun w => (m w).eval i
    rw [eq]
    exact head_covered step child rank

def denotes (u : Relations → Den) (i : Nat) (p : Predicate) (x : Tree) :=
  (u (initial.service p) i (initial.env p x)).2

theorem table_limit (m : ∀ w, Model w t (d w)) (root : formula t i = true)
    (rank : depth t i ≤ n) (p : Predicate) :
    ¬∀ x, denotes d i p x ↔ diagonal n p x :=
  diagonal_limit p (table_covered m t.size i (formula_lt root) n rank initial).2

theorem pin_limit {ps : List Row} {s : Request} {pin : Bytes}
    (_frame : decode pin = some ps) (ok : load ps = some s)
    (root : formula s.nodes i = true) (rank : depth s.nodes i ≤ n) (p : Predicate) :
    ¬∀ x, denotes (semantics ps) i p x ↔ diagonal n p x :=
  table_limit (fun w => (semantics_model ok w).1) root rank p

end OathKernel
