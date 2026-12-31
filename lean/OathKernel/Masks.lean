import Init

/- The specification of one 64-bit register uses division by powers
   of two. This avoids any dependence on a host bit-vector decision procedure. -/
namespace OathKernel

def digit (m i : Nat) : Bool := decide (m / 2 ^ i % 2 = 1)
def hit (m i : Nat) : Bool := decide (i < 64) && digit m i

def bits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).toNat + 2 * bits n (fun x => f (x+1))

theorem bit_small (a : Bool) : a.toNat < 2 := by cases a <;> decide

theorem bits_lt (n : Nat) (f : Nat → Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bits, Nat.pow_succ, Nat.mul_comm (2^n)]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 2 (ih (fun x => f (x+1))))
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_lt_add_left (bit_small _) _

theorem digit_bits (n i : Nat) (f : Nat → Bool) (p : i < n) :
    digit (bits n f) i = f i := by
  induction n generalizing f i with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ n ih =>
    cases i with
    | zero =>
      rw [digit, bits, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (bit_small _)]
      cases f 0 <;> rfl
    | succ i =>
      rw [digit, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, bits,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bit_small _), Nat.zero_add]
      exact ih i (fun x => f (x+1)) (Nat.lt_of_succ_lt_succ p)

theorem hit_bits (f : Nat → Bool) (i : Nat) :
    hit (bits 64 f) i = (decide (i < 64) && f i) := by
  by_cases p : i < 64
  · rw [hit, digit_bits _ _ _ p]
  · simp [hit, p]

def single (i : Nat) := bits 64 (fun j => decide (i = j))
def union (a b : Nat) : Nat :=
  if a = 0 then b else if b = 0 ∨ a = b then a
  else bits 64 (fun i => hit a i || hit b i)
def clear (m v : Nat) : Nat :=
  if hit m v then bits 64 (fun i => decide (i ≠ v) && hit m i) else m

theorem hit_zero (i : Nat) : hit 0 i = false := by simp [hit, digit]

theorem hit_single {i : Nat} (h : i < 64) (j : Nat) :
    hit (single i) j = decide (i = j) := by
  rw [single, hit_bits]
  by_cases e : i = j
  · subst j; simp [h]
  · simp [e]

theorem hit_union (a b i : Nat) : hit (union a b) i = (hit a i || hit b i) := by
  unfold union
  split
  next e => simp [e, hit_zero]
  split
  next e => rcases e with rfl | rfl <;> simp [hit_zero]
  rw [hit_bits]
  by_cases h : i < 64 <;> simp [hit, h]

theorem clear_bit (a v i : Nat) :
    hit (clear a i) v = false ↔ v = i ∨ hit a v = false := by
  unfold clear
  split
  · rw [hit_bits]
    by_cases h : v < 64
    · by_cases eq : v = i <;> simp [h, eq]
    · simp [hit, h]
  next n =>
    by_cases eq : v = i
    · simp [eq, Bool.eq_false_iff.mpr n]
    · simp [eq]

theorem union_lt {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    union a b < 2^64 := by
  unfold union
  split
  · exact hb
  split
  · exact ha
  exact bits_lt ..

theorem clear_lt {a : Nat} (h : a < 2^64) (i : Nat) : clear a i < 2^64 := by
  unfold clear
  split
  · exact bits_lt ..
  · exact h

end OathKernel
