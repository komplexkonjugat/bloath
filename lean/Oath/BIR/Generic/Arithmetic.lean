import Oath.BIR.Generic.Representation

/- The result of checked arithmetic is characterized by decoded values.
   The wrapping opcodes instead preserve the low bits of the full result.
   v32 has no wrapping division or remainder opcode. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

theorem calculate_range {t : Integer} (ok : calculate t op a b = .ok v) : v < t.modulus := by
  cases op <;> simp only [calculate] at ok
  all_goals
    repeat' first | contradiction | split at ok
    cases ok
    first | exact t.encode_range _ | exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem plain_range {t : Integer} (width : 0 < t.bits) (ok : plain t tag a b = some v) :
    a < t.modulus ∧ b < t.modulus ∧ v < t.modulus := by
  by_cases raw : a < t.modulus ∧ b < t.modulus
  · refine ⟨raw.1,raw.2,?_⟩
    have boolean (c : Bool) : c.toNat < t.modulus := by
      cases c
      · exact Nat.two_pow_pos _
      · exact Nat.one_lt_two_pow (Nat.ne_of_gt width)
    simp [plain,raw] at ok
    split at ok <;> cases ok
    all_goals first | exact t.encode_range _ | exact bits_range .. | exact boolean _
                    | exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · simp [plain,guard,raw] at ok
    contradiction

def ExactArithmetic (t : Integer) (z : Int) (r : Except Nat Nat) : Prop :=
  (∀ v, r = .ok v ↔ v < t.modulus ∧ t.value v = z) ∧
  (∀ k, r = .error k ↔ t.fits z = false ∧ k = 0)

theorem checked_exact {t : Integer} (width : 0 < t.bits) (z : Int) :
    ExactArithmetic t z (if t.fits z then .ok (t.encode z) else .error 0) := by
  constructor
  · intro v
    constructor
    · split
      · next h => intro e; cases e; exact ⟨t.encode_range _,Integer.value_encode width h⟩
      · intro e; contradiction
    · rintro ⟨raw,rfl⟩
      rw [ite_eq_left (Integer.value_fits width raw),Integer.encode_value raw]
  · intro k
    cases t.fits z <;> simp [eq_comm]

theorem arithmetic_exact {t : Integer} (width : 0 < t.bits) (a b : Nat) :
    ExactArithmetic t (t.value a + t.value b) (calculate t .add a b) ∧
    ExactArithmetic t (t.value a - t.value b) (calculate t .sub a b) ∧
    ExactArithmetic t (t.value a * t.value b) (calculate t .mul a b) ∧
    ExactArithmetic t (-t.value a) (calculate t .neg a b) :=
  ⟨checked_exact width _,checked_exact width _,checked_exact width _,checked_exact width _⟩

theorem Integer.value_mod {t : Integer} (raw : a < t.modulus) :
    t.value a % (t.modulus : Int) = a := by
  have h := congrArg (fun n : Nat => (n : Int)) (Integer.encode_value raw)
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt t.positive))).symm.trans h

theorem wrapping_arithmetic {t : Integer} (ha : a < t.modulus) (hb : b < t.modulus) :
    plain t 5 a b = some ((a + b) % t.modulus) ∧
    plain t 6 a b = some (t.encode ((a : Int) - b)) ∧
    plain t 7 a b = some ((a * b) % t.modulus) ∧
    t.encode (-t.value a) = t.encode (-(a : Int)) := by
  have add : t.encode (t.value a + t.value b) = (a + b) % t.modulus := by
    rw [Integer.encode,Int.add_emod,Integer.value_mod ha,Integer.value_mod hb,
      ← Int.natCast_add,← Int.natCast_emod,Int.toNat_natCast]
  have sub : t.encode (t.value a - t.value b) = t.encode ((a : Int) - b) := by
    rw [Integer.encode,Int.sub_emod,Integer.value_mod ha,Integer.value_mod hb]
    rfl
  have mul : t.encode (t.value a * t.value b) = (a * b) % t.modulus := by
    rw [Integer.encode,Int.mul_emod,Integer.value_mod ha,Integer.value_mod hb,
      ← Int.natCast_mul,← Int.natCast_emod,Int.toNat_natCast]
  have neg : t.encode (-t.value a) = t.encode (-(a : Int)) := by
    rw [← Int.zero_sub,← Int.zero_sub (a : Int),Integer.encode,Int.sub_emod,
      Integer.value_mod ha,Int.zero_emod]
    rfl
  simp [plain,guard,ha,hb,add,sub,mul,neg]

theorem divrem_zero (t : Integer) (a : Nat) :
    calculate t .div a 0 = .error 1 ∧ calculate t .rem a 0 = .error 1 := by
  simp [calculate]

theorem divrem_min {t : Integer} (width : 0 < t.bits) (sign : t.signed = true) :
    let m := t.modulus
    t.value (m/2) = -(↑(m/2) : Int) ∧ t.value (m-1) = -1 ∧
    calculate t .div (m/2) (m-1) = .error 0 ∧ calculate t .rem (m/2) (m-1) = .error 0 := by
  have tall : 1 < t.modulus := Nat.one_lt_two_pow (Nat.ne_of_gt width)
  have lt : t.modulus / 2 < t.modulus :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  have high : t.modulus/2 ≤ t.modulus-1 := Nat.le_sub_one_of_lt lt
  have nz := Nat.ne_of_gt (Nat.sub_pos_of_lt tall)
  dsimp only
  refine ⟨?_,?_,by simp [calculate,nz,sign],by simp [calculate,nz,sign]⟩
  · simp only [Integer.value,sign,Nat.le_refl,decide_true,Bool.and_true,ite_true]
    apply Int.sub_eq_iff_eq_add.mpr
    conv => rhs; rhs; rw [Integer.halves width]
    rw [Int.neg_add_cancel_left]
  · simp only [Integer.value,sign,decide_eq_true high,Bool.and_true,ite_true]
    rw [Int.ofNat_sub (Nat.le_of_lt tall),Int.sub_eq_add_neg,Int.add_comm,
      Int.sub_eq_add_neg,Int.neg_add_cancel_left]
    rfl

theorem divrem_exact {t : Integer} (nz : b ≠ 0)
    (safe : ¬ (t.signed = true ∧ a = t.modulus / 2 ∧ b = t.modulus - 1)) :
    calculate t .div a b = .ok (t.encode ((t.value a).tdiv (t.value b))) ∧
    calculate t .rem a b = .ok (t.encode ((t.value a).tmod (t.value b))) := by
  simp [calculate,nz,safe]

theorem shift_excess {t : Integer} (count : t.bits ≤ b) (a : Nat) :
    calculate t .shl a b = .error 2 ∧ calculate t .shr a b = .error 2 := by
  simp [calculate,Nat.not_lt.mpr count]

theorem shift_exact {t : Integer} (count : b < t.bits) (a : Nat) :
    calculate t .shl a b = .ok ((a * 2^b) % t.modulus) ∧
    calculate t .shr a b = .ok (t.encode (t.value a / 2^b)) := by
  simp [calculate,count,Nat.shiftLeft_eq]

theorem shift_wrap {t : Integer} (width : 0 < t.bits) (ha : a < t.modulus) (hb : b < t.modulus) :
    let n := b % t.bits
    n < t.bits ∧ plain t 34 a b = some ((a * 2^n) % t.modulus) ∧
      plain t 35 a b = some (t.encode (t.value a / 2^n)) := by
  exact ⟨Nat.mod_lt _ width,by simp [plain,guard,ha,hb,Nat.shiftLeft_eq],by simp [plain,guard,ha,hb]⟩

theorem logical_right {t : Integer} (raw : a < t.modulus) (nonneg : t.value a = ↑a) (b : Nat) :
    t.encode (t.value a / 2^b) = a / 2^b := by
  have small : a / 2^b < t.modulus := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    (Nat.lt_of_lt_of_le raw (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  rw [nonneg,show (2 : Int)^b = ↑(2^b : Nat) from rfl,← Int.natCast_ediv,
    Integer.encode_nat,Nat.mod_eq_of_lt small]

-- A negative right shift fills exactly the vacated high bits. In
-- particular, the division here rounds down, unlike the div instruction.
theorem arithmetic_right {t : Integer} (sign : t.signed = true) (raw : a < t.modulus)
    (high : t.modulus / 2 ≤ a) (count : b < t.bits) :
    t.encode (t.value a / 2^b) = a / 2^b + (t.modulus - 2^(t.bits-b)) := by
  let k := 2^(t.bits-b)
  have le : k ≤ t.modulus := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have factor : t.modulus = k * 2^b := by
    rw [show k = 2^(t.bits-b) from rfl,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt count)]
    rfl
  have small : a / 2^b < k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (factor ▸ raw)
  have div : t.value a / 2^b = ↑(a / 2^b) - (k : Int) := by
    simp only [Integer.value,sign,decide_eq_true high,Bool.and_true,ite_true]
    have pos : 0 < (↑(2^b : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
    rw [factor,Int.natCast_mul,show (2 : Int)^b = ↑(2^b : Nat) from rfl,
      Int.sub_mul_ediv_right _ _ (Int.ne_of_gt pos),
      ← Int.natCast_ediv]
  rw [div]
  have eq : (↑(a / 2^b) : Int) - k + t.modulus = ↑(a / 2^b + (t.modulus-k)) := by
    rw [Int.natCast_add,Int.ofNat_sub le,Int.sub_eq_add_neg,Int.add_assoc,
      Int.add_comm (-(k : Int)),Int.sub_eq_add_neg]
  apply Int.ofNat_inj.mp
  exact (Integer.encode_negative (t := t) (by rw [eq]; exact Int.natCast_nonneg _)
    (Int.sub_neg_of_lt (Int.ofNat_lt.mpr small))).trans eq

end Oath.BIR.Generic
