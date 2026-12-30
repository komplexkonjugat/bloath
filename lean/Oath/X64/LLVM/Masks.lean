import Oath.X64.LLVM.Terms

/- LLVM can turn (x >> (n+k))*2^k into (x >> n) & -2^k.
   The sign-clearing mask is also a bit-exact implementation of ABS.
   Work on the finite bit recursion used by the canonical interpreter. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic (bits)
set_option backward.match.sparseCases false

theorem split_low (a n : Nat) :
    a%2 + 2*(a/2%2^n) = a%2^(n+1) := by
  have lt : a%2 + 2*(a/2%2^n) < 2*2^n := by
    rw [Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 2)) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
  rw [Nat.pow_succ']
  conv =>
    rhs; lhs
    rw [← Nat.mod_add_div a 2,← Nat.mod_add_div (a/2) (2^n),Nat.mul_add,
      ← Nat.add_assoc,← Nat.mul_assoc]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem low_mask (m n a : Nat) : bits (· && ·) (m+n) a (2^n-1) = a%2^n := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero,Nat.mod_one,Nat.sub_self,Nat.add_zero]
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      rw [bits,Nat.zero_div,ih]
      cases decide (a%2 = 1) <;> rfl
  | succ n ih =>
    have odd : 2^(n+1)-1 = 1+2*(2^n-1) := by
      apply Nat.add_right_cancel (m := 1)
      rw [Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.pow_succ',Nat.add_comm 1,
        Nat.add_assoc,← Nat.mul_succ,← Nat.add_one,Nat.sub_add_cancel (Nat.two_pow_pos _)]
    rw [Nat.add_succ,bits,odd,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
    simp only [show 1/2 = 0 from rfl,Nat.zero_add,ih,← split_low]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> rfl

theorem high_mask (k w a : Nat) (count : k ≤ w) (raw : a < 2^w) :
    bits (· && ·) w a (2^w-2^k) = a / 2^k * 2^k := by
  induction k generalizing w a with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one,Nat.mul_one]
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt raw] using low_mask 0 w a
  | succ k ih =>
    cases w with
    | zero => contradiction
    | succ w =>
      rw [Nat.pow_succ] at raw
      have small := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr raw
      rw [bits,Nat.pow_succ',Nat.pow_succ',← Nat.mul_sub,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by decide),ih _ _ (Nat.le_of_succ_le_succ count) small,
        Nat.div_div_eq_div_mul]
      simp only [Nat.zero_ne_one,decide_false,Bool.and_false,Bool.toNat_false]
      rw [Nat.zero_add,Nat.mul_left_comm]

def mask (w : Nat) (x y : Expr) : Expr :=
  let base := Expr.binary .band w x y
  if 0 < w ∧ y = .lit (2^(w-1)-1) then x.low (w-1) else
  match x with
  | .bin .shr u v (.lit n) =>
    match (List.range w).find? fun k => decide (k ≤ w ∧ x.top < 2^w ∧ y = .lit (2^w-2^k)) with
    | none => base
    | some k => Expr.binary .mul w (Expr.binary .shr u v (.lit (n+k))) (.lit (2^k))
  | _ => base

theorem mask_eval (ρ : Inputs) :
    (mask w x y).eval ρ = bits (· && ·) w (x.eval ρ) (y.eval ρ) := by
  unfold mask
  dsimp only
  split
  · next valid =>
    obtain ⟨pos,rfl⟩ := valid
    rw [Expr.lower,Expr.eval]
    have h := low_mask 1 (w-1) (x.eval ρ)
    rw [Nat.add_comm,Nat.sub_add_cancel pos] at h
    exact h.symm
  · split
    · next u v n =>
      split
      · exact Expr.binary_eval ρ
      · next k found =>
        have test := List.find?_some found
        obtain ⟨count,small,rfl⟩ := of_decide_eq_true test
        have raw := Nat.lt_of_le_of_lt (Expr.bounded ρ _) small
        have lt := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ (2^k)) raw
        change _ = bits _ w _ (2^w-2^k)
        rw [high_mask k w _ count raw,
          Expr.binary_eval,Expr.binary_eval,Op.run,Op.run,Expr.eval,Expr.eval,Nat.pow_add,
          ← Nat.div_div_eq_div_mul]
        exact Nat.mod_eq_of_lt lt
    · exact Expr.binary_eval ρ

end Oath.X64.LLVM
