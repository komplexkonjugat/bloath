import OathKernel.BatchSearch

/- The total-cost model allows the sizes and number of later batches
   to depend on every reply. Each point read and each equation costs one. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

inductive GroundTree where
  | stop (tests : List Tree)
  | read (points : List Tree) (next : List Tree → GroundTree)

def GroundTree.leaf (d : Tree → Tree) : GroundTree → List Tree
  | .stop tests => tests
  | .read points next => leaf d (next (points.map d))

def GroundTree.proves (p : GroundTree) (t : Tree) :=
  ∀ d, (∀ x ∈ p.leaf d, DrainEquation d x) → d t = .nil

inductive Affordable : GroundTree → Nat → Prop where
  | stop {xs n} : xs.length ≤ n → Affordable (.stop xs) n
  | read {xs next n k} : xs.length + k ≤ n →
      (∀ ys, Affordable (next ys) k) → Affordable (.read xs next) n

def adaptiveCapacity : Nat → Nat
  | 0 => 0
  | n+1 => 2^n

variable {p : GroundTree} {k n a b : Nat} {t : Tree} {ws : List Nat}

theorem step_power (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add ih (Nat.two_pow_pos _)

theorem adaptive_simple (n : Nat) : n ≤ adaptiveCapacity n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact step_power n

theorem adaptive_more (h : a ≤ b) : adaptiveCapacity a ≤ adaptiveCapacity b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => exact Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le_succ h)

theorem adaptive_mul (a b : Nat) : (a+1)*adaptiveCapacity b ≤ adaptiveCapacity (a+b) := by
  cases b with
  | zero => rw [adaptiveCapacity,Nat.mul_zero]; exact Nat.zero_le _
  | succ b =>
    change (a+1)*2^b ≤ 2^(a+b)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (step_power a)

theorem Affordable.miss (budget : Affordable p n) (a : Nat) :
    ∃ i, a ≤ i ∧ i ≤ a+adaptiveCapacity n ∧
      ∀ x ∈ p.leaf (cutValue i), DrainEquation (cutValue i) x := by
  induction budget generalizing a with
  | @stop xs n len =>
    obtain ⟨i,lo,hi,h⟩ := (Batches.stop xs len).miss a
    exact ⟨i,lo,Nat.le_trans hi (Nat.add_le_add_left (adaptive_simple _) _),h⟩
  | @read xs next n k cost _ ih =>
    let c := adaptiveCapacity k
    obtain ⟨b,lo,hi,test⟩ := test_interval a c (Nat.le_refl xs.length)
    obtain ⟨i,u,v,f⟩ := ih (xs.map (cutValue b)) b
    refine ⟨i,Nat.le_trans lo u,?_,?_⟩
    · have h := Nat.le_trans (adaptive_mul xs.length k) (adaptive_more cost)
      refine Nat.le_trans v (Nat.le_trans ?_ (Nat.add_le_add_left h a))
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add_right hi _
    rw [GroundTree.leaf,test.reply u v]
    exact f

theorem adaptive_lower (budget : Affordable p n) (h : p.proves t) :
    width t + 1 ≤ adaptiveCapacity n := by
  obtain ⟨i,_,l,e⟩ := budget.miss 0
  rw [Nat.zero_add] at l
  have wrong := h (cutValue i) e
  apply Nat.lt_of_not_ge
  intro short
  rw [cutValue,ite_eq_left (Nat.le_trans l short)] at wrong
  contradiction

def Batches.adapt {k : Nat} : {ws : List Nat} → Batches k ws → GroundTree
  | _, .stop xs _ => .stop xs
  | _, .read xs _ next => .read xs (fun ys => (next ys).adapt)

theorem Batches.same (p : Batches k ws) (d : Tree → Tree) : p.adapt.leaf d = p.leaf d := by
  induction p with
  | stop => rfl
  | read xs _ _ ih => exact ih (xs.map d)

theorem Batches.budget (p : Batches k ws) : Affordable p.adapt (ws.sum + k) := by
  induction p with
  | stop _ len => rw [List.sum_nil,Nat.zero_add]; exact .stop len
  | read _ len _ ih =>
    rw [List.sum_cons,Nat.add_assoc]
    exact .read (Nat.add_le_add_right len _) ih

theorem singleton_batches (n : Nat) :
    batchCapacity 1 (List.replicate n 1) = 2^n ∧ (List.replicate n 1).sum = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,batchCapacity,List.sum_cons,ih.1,ih.2,Nat.pow_succ,Nat.mul_comm,
      Nat.add_comm 1 n]
    exact ⟨rfl,rfl⟩

theorem adaptive_exact (t : Tree) (n : Nat) :
    (∃ p : GroundTree, Affordable p n ∧ p.proves t) ↔ width t + 1 ≤ adaptiveCapacity n := by
  refine ⟨fun ⟨_,b,h⟩ => adaptive_lower b h,?_⟩
  cases n with
  | zero => exact fun h => False.elim (Nat.not_succ_le_zero _ h)
  | succ n =>
    rw [adaptiveCapacity,← (singleton_batches n).1,← batch_exact]
    rintro ⟨p,h⟩
    have b := p.budget
    rw [(singleton_batches n).2] at b
    refine ⟨p.adapt,b,?_⟩
    intro d
    rw [p.same]
    exact h d

end OathKernel
