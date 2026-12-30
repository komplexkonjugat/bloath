import Oath.Wasm.Trap
import Oath.BIR.Generic.Bitwise

/- LLVM often does the sign operation after the reinterpret. These are
   identities on encodings, including the signaling bit and both zeros. -/
namespace Oath.Wasm.LLVM
open BIR.Generic
set_option backward.match.sparseCases false

theorem next_mod (x n : Nat) :
    x % 2^(n+1) = x % 2^n + 2^n * (x / 2^n % 2) := by
  apply Nat.add_right_cancel (m := 2^(n+1)*(x / 2^(n+1)))
  rw [Nat.mod_add_div,Nat.pow_succ,Nat.add_assoc,Nat.mul_assoc,← Nat.left_distrib,
    ← Nat.div_div_eq_div_mul,Nat.mod_add_div,Nat.mod_add_div]

theorem last_mod (x n : Nat) : x % 2^(n+1) / 2^n = x / 2^n % 2 := by
  rw [next_mod,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.zero_add]

theorem low_ext (w a b : Nat) (h : ∀ i, i < w → digit a i = digit b i) :
    a % 2^w = b % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have last := h n (Nat.lt_succ_self _)
    unfold digit at last
    rw [next_mod,next_mod,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rcases Nat.mod_two_eq_zero_or_one (a/2^n) with l|l <;>
      rcases Nat.mod_two_eq_zero_or_one (b/2^n) with r|r <;>
      rw [l,r] at last ⊢ <;> first | rfl | contradiction

theorem bits_ext (op : Bool → Bool → Bool) (w a b : Nat) {x : Nat}
    (small : x < 2^w) (h : ∀ i, i < w → op (digit a i) (digit b i) = digit x i) :
    bits op w a b = x := by
  have eq := low_ext w (bits op w a b) x fun i hi => by
    rw [bits_digit,decide_eq_true hi,Bool.true_and,h i hi]
  rwa [Nat.mod_eq_of_lt (bits_range ..),Nat.mod_eq_of_lt small] at eq

theorem xor_join (w a b c : Nat) :
    bits (· != ·) w (bits (· != ·) w a b) c =
      bits (· != ·) w a (bits (· != ·) w b c) := by
  apply bits_ext _ _ _ _ (bits_range ..)
  intro i hi
  simp only [bits_digit,decide_eq_true hi,Bool.true_and]
  cases digit a i <;> cases digit b i <;> cases digit c i <;> rfl

theorem low_digit (a : Nat) {i w : Nat} (lt : i < w) :
    digit (a % 2^w) i = digit a i := by
  have dvd : 2^(i+1) ∣ 2^w := Nat.pow_dvd_pow _ lt
  unfold digit
  rw [← last_mod, Nat.mod_mod_of_dvd _ dvd, last_mod]

theorem high_clear {a i w : Nat} (raw : a < 2^w) (hi : w ≤ i) : digit a i = false := by
  rw [digit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le raw (Nat.pow_le_pow_right (by decide) hi))]
  rfl

theorem ones (w i : Nat) (lt : i < w) : digit (2^w - 1) i = true := by
  have h := complement_sum (a := 0) (w := w) (Nat.two_pow_pos _)
  rw [Nat.add_zero] at h
  rw [← h,Nat.add_sub_cancel,bits_digit,decide_eq_true lt,digit]
  simp

theorem mask (w a n : Nat) (le : n ≤ w) :
    bits (· && ·) w a (2^n-1) = a % 2^n := by
  apply bits_ext _ _ _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n))
    (Nat.pow_le_pow_right (by decide) le))
  intro i _
  by_cases lt : i < n
  · rw [ones _ _ lt,Bool.and_true,low_digit a lt]
  · have hi := Nat.le_of_not_lt lt
    rw [high_clear (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) hi,
      high_clear (Nat.mod_lt _ (Nat.two_pow_pos _)) hi,Bool.and_false]

theorem top (n : Nat) : digit (2^n) n = true := by
  rw [digit,Nat.div_self (Nat.two_pow_pos _)]; rfl

theorem below_top (a : Nat) {i n : Nat} (lt : i < n) :
    digit (2^n) i = false ∧ digit (2^n+a) i = digit a i := by
  constructor
  · rw [← low_digit _ lt,Nat.mod_self]; simp [digit]
  · rw [← low_digit _ lt,Nat.add_mod_left,low_digit _ lt]

theorem sign_bit (f : FP) (a : Nat) (small : a < 2^f.width) :
    digit a (f.width-1) = f.negative a := by
  have bound : a / f.signBit < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
    rw [Nat.mul_comm,Nat.mul_two]; cases f <;> exact small)
  change decide (a / f.signBit % 2 = 1) = decide (f.signBit ≤ a)
  rw [Nat.mod_eq_of_lt bound,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  have le : 1 ≤ a/f.signBit ↔ f.signBit ≤ a := by
    rw [FP.signBit,Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.one_mul]
  exact ⟨fun h => le.mp (Nat.le_of_eq h.symm),
    fun h => Nat.le_antisymm (Nat.le_of_lt_succ bound) (le.mpr h)⟩

theorem sign_set (f : FP) (a : Nat) :
    bits (· || ·) f.width a f.signBit = f.signBit + f.mag a := by
  have small : f.signBit + f.mag a < 2^f.width :=
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (f.mag_lt a) _) (by cases f <;> rfl)
  apply bits_ext _ _ _ _ small
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with lt|rfl
  · rw [FP.signBit,(below_top a lt).1,Bool.or_false,(below_top _ lt).2,FP.mag,FP.signBit,low_digit _ lt]
  · rw [sign_bit _ _ small,FP.negative,decide_eq_true (Nat.le_add_right ..),FP.signBit,top,
      Bool.or_true]

theorem sign_flip (f : FP) (a : Nat) (small : a < 2^f.width) :
    bits (· != ·) f.width a f.signBit = f.negate a := by
  apply bits_ext _ _ _ _ (f.negate_lt _)
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with lt|rfl
  · rw [FP.signBit,(below_top a lt).1,FP.negate,FP.sign]
    split
    · rw [FP.signBit,(below_top _ lt).2,FP.mag,FP.signBit,low_digit _ lt]; cases digit a i <;> rfl
    · rw [FP.mag,FP.signBit,low_digit _ lt]; cases digit a i <;> rfl
  · rw [sign_bit f a small,FP.signBit,top,sign_bit _ _ (f.negate_lt _),FP.negate,FP.sign]
    cases h : f.negative a
    · exact (decide_eq_true (Nat.le_add_right f.signBit (f.mag a))).symm
    · exact (decide_eq_false (Nat.not_le_of_lt (f.mag_lt a))).symm

end Oath.Wasm.LLVM
