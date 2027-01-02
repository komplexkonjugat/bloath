/- Finite search for a factorization and counting by a Boolean predicate. -/
namespace Oath.BIR.Counting

private def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => f i || anyBelow f i

private theorem any_true (f : Nat → Bool) (k : Nat) :
    anyBelow f k = true ↔ ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => simp [anyBelow]
  | succ k ih =>
    rw [anyBelow,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k,Nat.lt_succ_self k,h⟩
      · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact .inl h
      · exact .inr ⟨i,lt,h⟩

def count (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if test k then count test k + 1 else count test k

theorem recurrence (test : Nat → Bool) (P : Nat → Prop)
    (spec : ∀ k, test k = true ↔ P (k+1)) :
    count test 0 = 0 ∧ ∀ k, (P (k+1) → count test (k+1) = count test k + 1) ∧
      (¬P (k+1) → count test (k+1) = count test k) := by
  refine ⟨rfl,fun k => ?_⟩
  rw [count,← spec]
  exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩

def Composite (t : Nat) : Prop :=
  ∃ a b, 2 ≤ a ∧ a ≤ t ∧ 2 ≤ b ∧ b ≤ t ∧ t = a*b

def Prime (t : Nat) := 2 ≤ t ∧ ¬Composite t

private def pairs (k : Nat) :=
  anyBelow (fun i => anyBelow (fun j => decide (k+1 = (i+2)*(j+2))) k) k

theorem pairs_iff (k : Nat) : pairs k = true ↔ Composite (k+1) := by
  simp only [pairs,any_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i+2,j+2,Nat.le_add_left ..,Nat.succ_le_succ hi,
      Nat.le_add_left ..,Nat.succ_le_succ hj,h⟩
  · rintro ⟨a,b,ha,ua,hb,ub,h⟩
    refine ⟨a-2,Nat.sub_lt_right_of_lt_add ha (Nat.lt_succ_of_le ua),
      b-2,Nat.sub_lt_right_of_lt_add hb (Nat.lt_succ_of_le ub),?_⟩
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,h]

def primeSucc (k : Nat) := decide (2 ≤ k+1) && !pairs k

theorem primeSucc_iff (k : Nat) : primeSucc k = true ↔ Prime (k+1) := by
  simp only [primeSucc,Prime,Bool.and_eq_true,decide_eq_true_eq,← pairs_iff]
  cases pairs k <;> simp

theorem small_counts : count primeSucc 6 = 3 ∧ count primeSucc 9 = 4 := by decide +kernel

end Oath.BIR.Counting
