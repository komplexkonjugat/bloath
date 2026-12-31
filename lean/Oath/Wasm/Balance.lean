import Oath.Wasm.Plain

/- A single carry identity covers every width, including 64 where
   an overflowing sum cannot be held in a wider Wasm integer. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Integer Values)
set_option backward.match.sparseCases false

variable {v : Values} {x y z : Expr} {a b r : Nat} {t : Integer}

def signBit (t : Integer) (a : Nat) := (t.signed && a ≥ t.modulus/2).toNat

theorem sign_correction (t : Integer) (a : Nat) :
    t.value a + (t.modulus : Int) * signBit t a = ↑a := by
  unfold Integer.value signBit
  cases t.signed && decide (a ≥ t.modulus/2)
  · exact Int.add_zero _ |>.trans rfl
  · change (a : Int) - t.modulus + (t.modulus : Int) * 1 = _
    rw [Int.mul_one,Int.sub_add_cancel]

theorem carry (ha : a < t.modulus) (hb : b < t.modulus)
    (eq : (a+b)%t.modulus = r) :
    a+b = r + t.modulus * (decide (r < a)).toNat := by
  subst r
  by_cases lt : a+b < t.modulus
  · rw [Nat.mod_eq_of_lt lt,decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right a b))]
    simp
  · have ge := Nat.le_of_not_gt lt
    have small : a+b-t.modulus < a :=
      Nat.sub_lt_right_of_lt_add ge (Nat.add_lt_add_left hb a)
    rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (Nat.lt_trans small ha),decide_eq_true small]
    exact (by simpa using (Nat.sub_add_cancel ge).symm)

theorem balance (ha : a < t.modulus) (hb : b < t.modulus) (eq : (a+b)%t.modulus = r) :
    signBit t a + signBit t b = (decide (r < a)).toNat + signBit t r ↔
      t.value a + t.value b = t.value r := by
  have h := congrArg (fun n : Nat => (n : Int)) (carry ha hb eq)
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul] at h
  have law : (t.value a + t.value b) + (t.modulus : Int) * ↑(signBit t a + signBit t b) =
      t.value r + (t.modulus : Int) * ↑((decide (r < a)).toNat + signBit t r) := by
    rw [Int.natCast_add,Int.mul_add,← Int.add_assoc,Int.add_right_comm (t.value a),
      sign_correction,Int.add_assoc,sign_correction,h,Int.natCast_add,
      Int.add_comm (↑(decide (r < a)).toNat : Int),Int.mul_add,← Int.add_assoc,sign_correction]
  constructor
  · intro same
    rw [same,Int.add_comm,Int.add_comm (t.value r)] at law
    exact Int.add_left_cancel law
  · intro same
    rw [same] at law
    exact Int.ofNat_inj.mp ((Int.mul_eq_mul_left_iff (Int.ne_of_gt t.positive)).mp
      (Int.add_left_cancel law))

theorem Eval.bitAdd {c d : Bool} (hx : Eval v x c.toNat) (hy : Eval v y d.toNat) :
    Eval v (.bin 0x7c x y) (c.toNat+d.toNat) :=
  hx.exactOp _ hy rfl rfl rfl (by cases c <;> cases d <;> decide)

theorem Eval.overflow (w : Size t) (hx : Eval v x a) (hy : Eval v y b) (hz : Eval v z r)
    (ha : a < t.modulus) (hb : b < t.modulus) (eq : (a+b)%t.modulus = r) :
    Eval v (imbalance t x y z) (decide (t.value a + t.value b ≠ t.value r)).toNat := by
  have h := balance ha hb eq
  simp only [ne_eq,← h]
  have carryBit := hz.less hx
  unfold imbalance signBit
  cases t.signed
  · simp only [Bool.false_and,Bool.toNat_false,Nat.add_zero,Bool.false_eq_true,ite_false]
    revert carryBit
    cases decide (r < a) <;> exact fun e => e
  · simp only [Bool.true_and,ite_true]
    have half := Eval.lit (v := v) w.half
    exact ((hx.ge half).bitAdd (hy.ge half)).diff (carryBit.bitAdd (hz.ge half))

theorem fits_result (w : Size t) (u : Int) : (u = t.value (t.encode u)) ↔ t.fits u = true := by
  refine ⟨fun h => ?_,fun h => (Integer.value_encode w.pos h).symm⟩
  rw [h]; exact Integer.value_fits w.pos (t.encode_range _)

theorem Eval.add_overflow (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    Eval v (imbalance t x y (.cut t.bits (.bin 0x7c x y))) (!t.fits (t.value a + t.value b)).toNat := by
  have h := overflow w hx hy (sum w hx hy ha hb) ha hb (add_encoding ha hb).symm
  simp only [ne_eq,fits_result w,decide_not] at h
  exact h

theorem Eval.sub_overflow (w : Size t) (hx : Eval v x a) (hy : Eval v y b)
    (ha : a < t.modulus) (hb : b < t.modulus) :
    Eval v (imbalance t (.cut t.bits (.bin 0x7d x y)) y x) (!t.fits (t.value a - t.value b)).toNat := by
  let r := t.encode (t.value a - t.value b)
  have sum : (r+b)%t.modulus = a := by
    apply Int.ofNat_inj.mp
    have eq : (r : Int) = (t.value a - t.value b) % (t.modulus : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt t.positive))
    rw [Int.natCast_emod,Int.natCast_add,eq,← Integer.value_mod hb,Int.emod_add_emod,
      Int.add_emod_emod,Int.sub_add_cancel,Integer.value_mod ha]
  have h := overflow w (difference w hx hy ha hb) hy hx (t.encode_range _) hb sum
  have eq : (t.value r + t.value b = t.value a) ↔ t.fits (t.value a - t.value b) = true := by
    rw [eq_comm,← Int.sub_eq_iff_eq_add]; exact fits_result w _
  change Eval _ _ (decide (t.value r + t.value b ≠ t.value a)).toNat at h
  simp only [ne_eq,eq,decide_not] at h
  exact h

theorem Eval.neg_overflow (w : Size t) (hx : Eval v x a) (ha : a < t.modulus) :
    Eval v (imbalance t (.cut t.bits (.bin 0x7d (.lit 0) x)) x (.lit 0))
      (!t.fits (-t.value a)).toNat := by
  have eq : t.value 0 = 0 := by
    have pos : 0 < t.modulus/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (Nat.one_lt_two_pow (Nat.ne_of_gt w.pos))
    simp only [Integer.value,decide_eq_false (Nat.not_le.mpr pos),Bool.and_false,
      Bool.false_eq_true,ite_false,Int.natCast_zero]
  have h := sub_overflow w zero hx (Nat.two_pow_pos _) ha
  rwa [eq,Int.zero_sub] at h

end Oath.Wasm.Structural
