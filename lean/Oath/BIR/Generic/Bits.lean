import Std

/- Finite recursion keeps the scalar machine independent of the
   well-founded recursion used by Nat's unbounded bitwise operators. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

def bits (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,a,b => (f (decide (a%2 = 1)) (decide (b%2 = 1))).toNat + 2 * bits f n (a/2) (b/2)

def digit (a i : Nat) : Bool := decide (a / 2^i % 2 = 1)

theorem bits_range (f : Bool → Bool → Bool) (w a b : Nat) : bits f w a b < 2^w := by
  induction w generalizing a b with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    rw [bits,Nat.pow_succ,Nat.mul_comm (2^w)]
    have h := Nat.mul_le_mul_left 2 (ih (a/2) (b/2))
    rw [Nat.mul_succ,Nat.add_comm] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by cases f _ _ <;> decide) _) h

theorem digit_succ (a i : Nat) : digit a (i+1) = digit (a/2) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

theorem bits_digit (f : Bool → Bool → Bool) (w a b i : Nat) :
    digit (bits f w a b) i = (decide (i < w) && f (digit a i) (digit b i)) := by
  induction w generalizing a b i with
  | zero => simp [bits,digit]
  | succ w ih =>
    rw [bits]
    cases i with
    | zero =>
      simp only [digit,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.zero_lt_succ,decide_true,Bool.true_and]
      cases f _ _ <;> rfl
    | succ i =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by decide : 0 < 2),
        Nat.div_eq_of_lt (by cases f _ _ <;> decide),Nat.zero_add,ih,
        digit_succ a,digit_succ b]
      simp only [Nat.succ_lt_succ_iff]

end Oath.BIR.Generic
