import OathKernel.Ground

/- Split into blocks of equal capacity. Inspect the right endpoints of
   all but the last block and recurse at the first return to nil. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

def descend : Nat → Tree → Tree
  | 0, x => x
  | n+1, x => descend n x.right

def edgeList : Nat → Tree → List Tree
  | 0, _ => []
  | n+1, x => x :: edgeList n x.right

def checkpoints (c : Nat) : Nat → Tree → List Tree
  | 0, _ => []
  | w+1, x => descend c x :: checkpoints c w (descend c x)

def locate (c : Nat) : Tree → List Tree → Tree
  | x, [] | x, .nil :: _ => x
  | x, .fork .. :: ys => locate c (descend c x) ys

def Endpoint (d : Tree → Tree) (x : Tree) (n : Nat) :=
  width x < n ∨ d (descend n x) = .nil

variable {d : Tree → Tree} {x t : Tree} {w k c : Nat} {ws : List Nat}

theorem edge_count (x : Tree) (k : Nat) : (edgeList k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [edgeList,List.length_cons,ih]

theorem checkpoint_count (x : Tree) (w c : Nat) : (checkpoints c w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [checkpoints,List.length_cons,ih]

theorem descend_add (x : Tree) (a b : Nat) : descend (a+b) x = descend b (descend a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add,descend,descend,ih]

theorem descend_short (x : Tree) {n m : Nat} (pos : 0 < m) (short : width x < n+m) :
    width (descend n x) < m := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add] at short; exact short
  | succ n ih =>
    rw [Nat.succ_add] at short
    apply ih
    cases x with
    | nil => exact Nat.lt_of_lt_of_le pos (Nat.le_add_left ..)
    | fork => exact Nat.lt_of_succ_lt_succ short

theorem edge_valid (p : Endpoint d x k) (laws : ∀ y ∈ edgeList k x, DrainEquation d y) :
    d x = .nil := by
  induction k generalizing x with
  | zero => exact p.resolve_left (Nat.not_lt_zero _)
  | succ k ih =>
    have law := laws x List.mem_cons_self
    cases x with
    | nil => exact law
    | fork l r =>
      rw [DrainEquation] at law
      rw [law]
      exact ih (p.imp Nat.lt_of_succ_lt_succ id) (fun y e => laws y (List.mem_cons_of_mem _ e))

theorem locate_valid (h : Endpoint d x ((w+1)*c))
    (step : d (locate c x ((checkpoints c w x).map d)) = .nil) : d x = .nil := by
  induction w generalizing x with
  | zero => exact step
  | succ w ih =>
    rw [checkpoints,List.map_cons] at step
    cases e : d (descend c x) <;> rw [e] at step
    · exact step
    by_cases zero : c = 0
    · subst c; exact ih h step
    rw [Nat.succ_mul,Nat.add_comm] at h
    have pos := Nat.mul_pos (Nat.zero_lt_succ w) (Nat.pos_of_ne_zero zero)
    have v : d (descend c x) = .nil := ih (h.imp (descend_short x pos)
      (by rw [descend_add]; exact id)) step
    rw [e] at v
    contradiction

theorem locate_endpoint (h : Endpoint d x ((w+1)*c)) :
    Endpoint d (locate c x ((checkpoints c w x).map d)) c := by
  induction w generalizing x with
  | zero => rw [Nat.one_mul] at h; exact h
  | succ w ih =>
    rw [checkpoints,List.map_cons]
    cases e : d (descend c x)
    · exact .inr e
    by_cases zero : c = 0
    · subst c
      rw [Nat.mul_zero] at h
      exact False.elim (by
        have a := h.resolve_left (Nat.not_lt_zero _)
        rw [e] at a
        contradiction)
    rw [Nat.succ_mul,Nat.add_comm] at h
    have pos := Nat.mul_pos (Nat.zero_lt_succ w) (Nat.pos_of_ne_zero zero)
    exact ih (h.imp (descend_short x pos) (by rw [descend_add]; exact id))

def intervalPlan (k : Nat) : (ws : List Nat) → Tree → Batches k ws
  | [], x => .stop (edgeList k x) (Nat.le_of_eq (edge_count ..))
  | w::ws, x =>
    let c := batchCapacity k ws
    .read (checkpoints c w x) (Nat.le_of_eq (checkpoint_count ..))
      (fun ys => intervalPlan k ws (locate c x ys))

theorem interval_valid (h : Endpoint d x (batchCapacity k ws))
    (laws : ∀ y ∈ (intervalPlan k ws x).leaf d, DrainEquation d y) : d x = .nil := by
  induction ws generalizing x with
  | nil => exact edge_valid h laws
  | cons w ws ih =>
    rw [batchCapacity] at h
    exact locate_valid h (ih (locate_endpoint h) laws)

theorem batch_exact (t : Tree) (k : Nat) (ws : List Nat) :
    (∃ p : Batches k ws, Establishes p t) ↔ width t + 1 ≤ batchCapacity k ws := by
  refine ⟨fun ⟨p,h⟩ => ground_lower p h,fun le => ⟨intervalPlan k ws t,?_⟩⟩
  intro d
  exact interval_valid (.inl le)

theorem capacity_product (k : Nat) (ws : List Nat) :
    batchCapacity k ws = (ws.map Nat.succ).prod*k := by
  induction ws with
  | nil => exact (Nat.one_mul k).symm
  | cons w ws ih => rw [batchCapacity,List.map_cons,List.prod_cons,ih,Nat.mul_assoc]

end OathKernel
