import Oath.BIR.Generic.Representation

namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

theorem bitwise {t : Integer} (ha : a < t.modulus) (hb : b < t.modulus) :
    ∃ x y z, plain t 9 a b = some x ∧ plain t 10 a b = some y ∧ plain t 11 a b = some z ∧
      ∀ i, digit x i = (decide (i < t.bits) && (digit a i && digit b i)) ∧
           digit y i = (decide (i < t.bits) && (digit a i || digit b i)) ∧
           digit z i = (decide (i < t.bits) && (digit a i != digit b i)) := by
  refine ⟨bits (· && ·) t.bits a b,bits (· || ·) t.bits a b,bits (· != ·) t.bits a b,
    ?_,?_,?_,fun i => ⟨bits_digit ..,bits_digit ..,bits_digit ..⟩⟩ <;> simp [plain,guard,ha,hb]

theorem complement_sum {w a : Nat} (raw : a < 2^w) :
    bits (fun x _ => !x) w a a + a + 1 = 2^w := by
  induction w generalizing a with
  | zero =>
    have eq : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ raw)
    rw [eq]; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at raw ⊢
    have tail := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr raw)
    have low : (!decide (a % 2 = 1)).toNat + a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [bits]
    conv => lhs; lhs; rhs; rw [← Nat.mod_add_div a 2]
    rw [Nat.add_add_add_comm,low,← Nat.mul_add,Nat.add_right_comm,Nat.add_comm,
      show 1+1 = 2 from rfl,← Nat.mul_succ,Nat.succ_eq_add_one,tail,Nat.mul_comm]

theorem complement {w a : Nat} (raw : a < 2^w) :
    2^w - 1 - a < 2^w ∧
      ∀ i, digit (2^w - 1 - a) i = (decide (i < w) && !digit a i) := by
  rw [Nat.sub_eq_of_eq_add (complement_sum raw).symm,Nat.add_sub_cancel]
  exact ⟨bits_range ..,fun _ => bits_digit ..⟩

-- Within either half of a signed word the raw order is unchanged.
-- Across halves, every negative pattern precedes every nonnegative one.
def Integer.negative (t : Integer) (a : Nat) : Bool :=
  t.signed && a ≥ t.modulus / 2

def Integer.before (t : Integer) (a b : Nat) : Bool :=
  if t.negative a = t.negative b then decide (a < b) else t.negative a

theorem Integer.order {t : Integer} (ha : a < t.modulus) (hb : b < t.modulus) :
    decide (t.value a < t.value b) = t.before a b := by
  have lt (x y : Int) : x - t.modulus < y - t.modulus ↔ x < y := by
    refine ⟨fun h => ?_,fun h => Int.sub_lt_sub_right h _⟩
    have e := Int.add_lt_add_right h (t.modulus : Int)
    rwa [Int.sub_add_cancel,Int.sub_add_cancel] at e
  have left := Int.lt_of_lt_of_le (Int.sub_neg_of_lt (Int.ofNat_lt.mpr ha)) (Int.natCast_nonneg b)
  have right := Int.lt_of_lt_of_le (Int.sub_neg_of_lt (Int.ofNat_lt.mpr hb)) (Int.natCast_nonneg a)
  unfold before negative value
  cases t.signed && decide (a ≥ t.modulus/2) <;> cases t.signed && decide (b ≥ t.modulus/2) <;>
    simp [lt,left,Int.lt_asymm right,Int.ofNat_lt]

theorem comparisons {t : Integer} (ha : a < t.modulus) (hb : b < t.modulus) :
    plain t 21 a b = some (decide (a = b)).toNat ∧
    plain t 22 a b = some (!decide (a = b)).toNat ∧
    plain t 23 a b = some (t.before a b).toNat ∧
    plain t 24 a b = some (!t.before b a).toNat ∧
    plain t 25 a b = some (t.before b a).toNat ∧
    plain t 26 a b = some (!t.before a b).toNat := by
  have eq : t.value a = t.value b ↔ a = b := by
    refine ⟨fun h => ?_,fun e => congrArg t.value e⟩
    rw [← Integer.encode_value ha,h,Integer.encode_value hb]
  have le (x y : Int) : decide (x ≤ y) = !decide (y < x) := by
    rw [Bool.eq_iff_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,
      decide_eq_true_eq,Int.not_lt]
  simp [plain,guard,ha,hb,eq,le,Integer.order ha hb,Integer.order hb ha]

end Oath.BIR.Generic
