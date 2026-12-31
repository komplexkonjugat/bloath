import Oath.BIR.Generic.Machine

/- A register holds the unsigned pattern. The sign bit changes its
   interpretation, never the number of patterns or the modulus. -/
namespace Oath.BIR.Generic.Integer

set_option backward.match.sparseCases false

theorem positive (t : Integer) : 0 < (t.modulus : Int) :=
  Int.ofNat_lt.mpr (Nat.two_pow_pos t.bits)

theorem encode_range (t : Integer) (z : Int) : t.encode z < t.modulus :=
  (Int.toNat_lt (Int.emod_nonneg _ (Int.ne_of_gt t.positive))).mpr (Int.emod_lt_of_pos _ t.positive)

theorem encode_nat (t : Integer) (a : Nat) : t.encode a = a % t.modulus := by
  rw [encode,← Int.natCast_emod,Int.toNat_natCast]

theorem encode_value {t : Integer} (raw : a < t.modulus) : t.encode (t.value a) = a := by
  unfold value
  split
  · rw [encode,Int.sub_emod_right,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_eq_of_lt raw]
  · rw [encode_nat,Nat.mod_eq_of_lt raw]

theorem halves {t : Integer} (width : 0 < t.bits) :
    (t.modulus : Int) = ↑(t.modulus / 2) + (↑(t.modulus / 2) : Int) := by
  unfold modulus
  cases h : t.bits with
  | zero => rw [h] at width; exact False.elim (Nat.not_lt_zero _ width)
  | succ w =>
    rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.mul_two,Int.natCast_add]

theorem fits_iff (t : Integer) (z : Int) :
    t.fits z = true ↔
      if t.signed then -(↑(t.modulus / 2) : Int) ≤ z ∧ z < ↑(t.modulus / 2)
      else 0 ≤ z ∧ z < ↑t.modulus := by
  unfold fits
  cases t.signed <;> simp only [Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq] <;> rfl

theorem value_fits {t : Integer} (width : 0 < t.bits) (raw : a < t.modulus) :
    t.fits (t.value a) = true := by
  rw [fits_iff]
  by_cases sign : t.signed = true
  · rw [ite_eq_left sign]
    unfold value
    by_cases high : t.modulus / 2 ≤ a
    · rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨sign,decide_eq_true high⟩)]
      refine ⟨(Int.add_le_add_iff_right (↑t.modulus : Int)).mp ?_,
        Int.lt_of_lt_of_le (Int.sub_neg_of_lt (Int.ofNat_lt.mpr raw)) (Int.natCast_nonneg _)⟩
      rw [Int.sub_add_cancel]
      conv => lhs; rhs; rw [halves width]
      rw [Int.neg_add_cancel_left]
      exact Int.ofNat_le.mpr high
    · simp only [sign,decide_eq_false high,Bool.and_false,Bool.false_eq_true,ite_false]
      exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _),
        Int.ofNat_lt.mpr (Nat.lt_of_not_ge high)⟩
  · simp only [value,Bool.eq_false_iff.mpr sign,Bool.false_and,
      Bool.false_eq_true,ite_false]
    exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr raw⟩

theorem encode_small {t : Integer} (lo : 0 ≤ z) (hi : z < (t.modulus : Int)) :
    (t.encode z : Int) = z := by
  rw [encode,Int.emod_eq_of_lt lo hi,Int.toNat_of_nonneg lo]

theorem encode_negative {t : Integer} (lo : 0 ≤ z + (t.modulus : Int)) (neg : z < 0) :
    (t.encode z : Int) = z + (t.modulus : Int) := by
  have hi := Int.add_lt_add_right neg (t.modulus : Int)
  rw [Int.zero_add] at hi
  have eq := encode_small (t := t) lo hi
  rwa [encode,Int.add_emod_right] at eq

theorem value_encode {t : Integer} (width : 0 < t.bits) (ok : t.fits z = true) :
    t.value (t.encode z) = z := by
  rw [fits_iff] at ok
  unfold value
  by_cases sign : t.signed = true
  · rw [ite_eq_left sign] at ok
    by_cases neg : z < 0
    · have high := Int.add_le_add_right ok.1 (t.modulus : Int)
      conv at high => lhs; rhs; rw [halves width]
      rw [Int.neg_add_cancel_left] at high
      have eq := encode_negative (t := t) (Int.le_trans (Int.natCast_nonneg _) high) neg
      have bit : t.modulus / 2 ≤ t.encode z := Int.ofNat_le.mp (eq.symm ▸ high)
      rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨sign,decide_eq_true bit⟩),eq,Int.add_sub_cancel]
    · have half : (↑(t.modulus / 2) : Int) ≤ t.modulus := by
        conv => rhs; rw [halves width]
        rw [← Int.natCast_add]
        exact Int.ofNat_le.mpr (Nat.le_add_left _ _)
      have eq := encode_small (t := t) (Int.le_of_not_gt neg) (Int.lt_of_lt_of_le ok.2 half)
      have low : t.encode z < t.modulus / 2 := Int.ofNat_lt.mp (eq.symm ▸ ok.2)
      simp only [sign,decide_eq_false (Nat.not_le.mpr low),Bool.and_false,Bool.false_eq_true,
        ite_false,eq]
  · rw [ite_eq_right sign] at ok
    simp only [Bool.eq_false_iff.mpr sign,Bool.false_and,Bool.false_eq_true,ite_false]
    exact encode_small ok.1 ok.2

theorem representable {t : Integer} (width : 0 < t.bits) (z : Int) :
    t.fits z = true ↔ ∃ a, a < t.modulus ∧ t.value a = z := by
  refine ⟨fun h => ⟨t.encode z,t.encode_range z,value_encode width h⟩,?_⟩
  rintro ⟨a,raw,rfl⟩
  exact value_fits width raw

-- Sign extension fills precisely the newly exposed high bits. This is
-- a word equality even when the destination type is unsigned.
theorem extend_signed {src dst : Integer} (sign : src.signed = true)
    (widen : src.bits < dst.bits) (raw : a < src.modulus) :
    dst.encode (src.value a) =
      if src.modulus / 2 ≤ a then a + (dst.modulus - src.modulus) else a := by
  have le : src.modulus ≤ dst.modulus := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt widen)
  by_cases high : src.modulus / 2 ≤ a
  · simp only [value,sign,decide_eq_true high,Bool.and_true,ite_true,ite_eq_left high]
    have eq : (a : Int) - src.modulus + dst.modulus = ↑(a + (dst.modulus - src.modulus)) := by
      rw [Int.natCast_add,Int.ofNat_sub le,Int.sub_eq_add_neg,Int.add_assoc,
        Int.add_comm (-(src.modulus : Int)),Int.sub_eq_add_neg]
    apply Int.ofNat_inj.mp
    exact (encode_negative (t := dst) (by rw [eq]; exact Int.natCast_nonneg _)
      (Int.sub_neg_of_lt (Int.ofNat_lt.mpr raw))).trans eq
  · simp only [value,sign,decide_eq_false high,Bool.and_false,Bool.false_eq_true,ite_false,
      ite_eq_right high,encode_nat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le raw le)]

theorem extend_unsigned {src dst : Integer} (sign : src.signed = false)
    (widen : src.bits < dst.bits) (raw : a < src.modulus) :
    dst.encode (src.value a) = a := by
  have le : src.modulus ≤ dst.modulus := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt widen)
  simp only [value,sign,Bool.false_and,Bool.false_eq_true,ite_false,encode_nat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le raw le)]

theorem truncate {src dst : Integer} (narrow : dst.bits ≤ src.bits) (raw : a < src.modulus) :
    dst.encode (src.value a) = a % dst.modulus := by
  obtain ⟨k,hk⟩ := Nat.pow_dvd_pow 2 narrow
  have dvd : (dst.modulus : Int) ∣ (src.modulus : Int) :=
    ⟨k,by rw [← Int.natCast_mul]; exact congrArg Nat.cast hk⟩
  have pos := Int.emod_nonneg (src.value a) (Int.ne_of_gt src.positive)
  have h := encode_value raw
  unfold encode at h
  rw [encode,← Int.emod_emod_of_dvd _ dvd,← Int.toNat_of_nonneg pos,h,
    ← Int.natCast_emod,Int.toNat_natCast]

theorem bitcast {src dst : Integer} (same : src.bits = dst.bits) (raw : a < src.modulus) :
    dst.encode (src.value a) = a := by
  rw [truncate (Nat.le_of_eq same.symm) raw,Nat.mod_eq_of_lt]
  simpa only [modulus,same] using raw

end Oath.BIR.Generic.Integer
