import Oath.Wasm.Balance

namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Values)
set_option backward.match.sparseCases false

variable {v : Values} {x y z : Expr} {a b k : Nat} {t : Integer}

theorem Eval.divU (hx : Eval v x a) (hy : Eval v y b) (nz : b ≠ 0) :
    Eval v (.bin 0x80 x y) (a/b) := by
  have pos := Nat.pos_of_ne_zero nz
  have lt : a/b < 2^64 := (Nat.div_lt_iff_lt_mul pos).mpr
    (Nat.lt_of_lt_of_le hx.lt (Nat.le_mul_of_pos_right _ pos))
  apply hx.exactOp _ hy rfl rfl _ lt
  change Numeric.integer 64 7 a b = _
  simp only [Numeric.integer,nz,and_false,ite_false]; rfl

theorem Eval.limit (hx : Eval v x a) (hy : Eval v y b) (hk : Eval v z k) :
    Eval v (.bin 0x83 (.bin 0x52 y (.lit 0)) (.bin 0x56 x
      (.bin 0x80 z (.choose (.bin 0x51 y (.lit 0)) (.lit 1) y))))
      (decide (k < a*b)).toNat := by
  have divisor := (hy.equal zero).choose one hy
  have nz : (if decide (b = 0) then 1 else b) ≠ 0 := by
    by_cases h : b = 0 <;> simp [h]
  have test := (hy.diff zero).both (hx.cmp 0x56 (hk.divU divisor nz) rfl rfl
    (decide (a > k / (if decide (b = 0) then 1 else b))) rfl)
  by_cases h : b = 0
  · subst b; simpa using test
  · have eq : k / b < a ↔ k < a*b := by
      rw [← Nat.not_le,← Nat.not_le (a := a*b),Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    simpa only [h,decide_false,Bool.false_eq_true,ite_false,decide_eq_true h,
      Bool.true_and,gt_iff_lt,eq] using test

def negative (x : Expr) := Expr.bin 0x53 x (.lit 0)
def magnitude (x : Expr) := Expr.choose (negative x) (.bin 0x7d (.lit 0) x) x
def sign (x : Int) := decide (x < 0)

theorem Eval.abs (hx : Eval v x a) :
    Eval v (negative x) (sign (signedWord 64 a)).toNat ∧
    Eval v (magnitude x) (signedWord 64 a).natAbs := by
  have neg : Eval v (negative x) (sign (signedWord 64 a)).toNat := hx.cmp _ zero rfl rfl _ rfl
  have choose := neg.choose (zero.sub hx) hx
  refine ⟨neg,?_⟩
  change Eval v _ (if decide (wide.value a < 0) then wide.encode ((↑0 : Int)-a) else a) at choose
  change Eval v _ (wide.value a).natAbs
  unfold Integer.value at choose ⊢
  split
  · next high =>
    have neg' := Int.sub_neg_of_lt (Int.ofNat_lt.mpr (show a < wide.modulus from hx.lt))
    simp only [ite_eq_left high,decide_eq_true neg',ite_true] at choose
    have le : a ≤ wide.modulus := Nat.le_of_lt hx.lt
    have pos : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < wide.modulus/2)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp high).2)
    have eq : wide.encode (0-(a : Int)) = wide.modulus-a := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_sub le,Int.zero_sub,Int.sub_eq_add_neg,Int.add_comm (↑wide.modulus : Int)]
      apply Integer.encode_negative _ (Int.neg_neg_of_pos (Int.ofNat_lt.mpr pos))
      rw [Int.add_comm,← Int.sub_eq_add_neg]
      exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr le)
    rw [← Int.natAbs_neg,Int.neg_sub,← Int.ofNat_sub le,Int.natAbs_natCast]
    rwa [eq] at choose
  · next low =>
    rw [ite_eq_right low,decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg a))] at choose
    exact choose

theorem signed_limit (w : Size t) (s : t.signed = true) (m n : Int) :
    (t.fits (m*n) = true) ↔ m.natAbs*n.natAbs ≤
      (if (sign m).toNat ≠ (sign n).toNat then t.modulus/2 else t.modulus/2-1) := by
  have pos : 0 < t.modulus/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (Nat.one_lt_two_pow (Nat.ne_of_gt w.pos))
  have lo : -(↑(t.modulus/2) : Int) ≤ ↑(m.natAbs*n.natAbs) :=
    Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hi : -(↑(m.natAbs*n.natAbs) : Int) < ↑(t.modulus/2) :=
    Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.ofNat_lt.mpr pos)
  have form (x : Int) : x = (if sign x then -(↑x.natAbs : Int) else ↑x.natAbs) := by
    unfold sign
    by_cases neg : x < 0
    · rw [decide_eq_true neg,ite_eq_left rfl,← Int.natAbs_neg,
        Int.natAbs_of_nonneg (Int.neg_nonneg.mpr (Int.le_of_lt neg)),Int.neg_neg]
    · rw [decide_eq_false neg]; exact Int.eq_natAbs_of_nonneg (Int.le_of_not_gt neg)
  rw [Integer.fits_iff,ite_eq_left s]
  conv => lhs; rw [form m,form n]
  cases sign m <;> cases sign n <;>
    simp [-Int.natCast_ediv,Int.neg_mul,Int.mul_neg,← Int.natCast_mul,lo,hi,Int.neg_le_neg_iff,
      Int.ofNat_le,Int.ofNat_lt,Nat.le_sub_one_iff_lt pos]

theorem Eval.mul_overflow (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    let u := if t.signed then magnitude (x.extend t) else x
    let z := if t.signed then magnitude (y.extend t) else y
    let bound := if t.signed then
      Expr.choose (.bin 0x52 (negative (x.extend t)) (negative (y.extend t)))
        (.lit (t.modulus/2)) (.lit (t.modulus/2-1))
      else .lit (t.modulus-1)
    Eval v (.bin 0x83 (.bin 0x52 z (.lit 0)) (.bin 0x56 u
      (.bin 0x80 bound (.choose (.bin 0x51 z (.lit 0)) (.lit 1) z))))
      (!t.fits (t.value a * t.value b)).toNat := by
  dsimp only
  cases s : t.signed with
  | false =>
    have eq : (!t.fits (t.value a * t.value b)) = decide (t.modulus-1 < a*b) := by
      rw [Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Integer.fits_iff,ite_eq_right
        (Bool.eq_false_iff.mp s),unsigned_value s,unsigned_value s,← Int.natCast_mul,
        and_iff_right (Int.natCast_nonneg _),Int.ofNat_lt,decide_eq_true_eq,
        ← Nat.le_sub_one_iff_lt (show 0 < t.modulus from Nat.two_pow_pos _),Nat.not_le]
    rw [eq]; exact hx.limit hy (lit w.last)
  | true =>
    obtain ⟨_,u,us⟩ := hx.signed w ha s
    obtain ⟨_,z,zs⟩ := hy.signed w hb s
    obtain ⟨nu,au⟩ := u.abs
    obtain ⟨nz,az⟩ := z.abs
    rw [us] at nu au
    rw [zs] at nz az
    have bound := (nu.diff nz).choose (lit w.half) (lit (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) w.half))
    have eq : (!t.fits (t.value a * t.value b)) = decide
        ((if (sign (t.value a)).toNat ≠ (sign (t.value b)).toNat then t.modulus/2 else t.modulus/2-1)
          < (t.value a).natAbs * (t.value b).natAbs) := by
      rw [Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,signed_limit w s,Nat.not_le,
        decide_eq_true_eq]
    simp only [decide_eq_true_eq] at bound
    rw [eq]; exact au.limit az bound

end Oath.Wasm.Structural
