import Oath.BIR.Generic.SafetyArithmetic
import Oath.BIR.Generic.SafetyEdges

namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {i j : Interval} {t : Integer} {a b : Nat}

theorem mask_le (n a b : Nat) : bits (· && ·) n a b ≤ a ∧ bits (· && ·) n a b ≤ b := by
  induction n generalizing a b with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have low : (decide (a%2 = 1) && decide (b%2 = 1)).toNat ≤ a%2 ∧
        (decide (a%2 = 1) && decide (b%2 = 1)).toNat ≤ b%2 := by
      rcases Nat.mod_two_eq_zero_or_one a with x|x <;>
        rcases Nat.mod_two_eq_zero_or_one b with y|y <;> rw [x,y] <;> decide
    obtain ⟨l,r⟩ := ih (a/2) (b/2)
    rw [bits]
    exact ⟨Nat.le_trans (Nat.add_le_add low.1 (Nat.mul_le_mul_left 2 l)) (Nat.le_of_eq (Nat.mod_add_div a 2)),
      Nat.le_trans (Nat.add_le_add low.2 (Nat.mul_le_mul_left 2 r)) (Nat.le_of_eq (Nat.mod_add_div b 2))⟩

-- A wrapping opcode can use an affine equality only on the part of
-- the domain where the checked operation has been shown to succeed.
def wrapping (t : Integer) (op : Arithmetic) (i j : Interval) (rel : Bool) :=
  (predict t op i j rel).getD (unconstrained t)

theorem wrapping_sound (width : 0 < t.bits) (x : i.Mem a) (y : j.Mem b)
    (ha : a < t.modulus) (ordered : rel = true → b ≤ a) (rawV : v < t.modulus)
    (same : ∀ u, calculate t op a b = .ok u → u = v) :
    (wrapping t op i j rel).Correct a v := by
  unfold wrapping
  cases h : predict t op i j rel with
  | none => exact unconstrained_sound rawV
  | some e =>
    obtain ⟨u,ok,good⟩ := predict_sound width x y ha ordered h
    rw [← same u ok]
    exact good

def binary (t : Integer) (i j : Interval) (rel : Bool) : Nat → Option Estimate
  | 5 => some (wrapping t .add i j rel)
  | 6 => some (wrapping t .sub i j rel)
  | 7 => some (wrapping t .mul i j rel)
  | 9 => some ⟨⟨0,min i.hi j.hi⟩,none⟩
  | 10 | 11 | 34 | 35 => some (unconstrained t)
  | 21 | 22 | 23 | 24 | 25 | 26 => some ⟨⟨0,1⟩,none⟩
  | _ => none

theorem binary_sound (width : 0 < t.bits) (x : i.Mem a) (y : j.Mem b)
    (ha : a < t.modulus) (hb : b < t.modulus) (ordered : rel = true → b ≤ a)
    (ok : binary t i j rel tag = some e) :
    ∃ v, plain t tag a b = some v ∧ e.Correct a v := by
  have hit {k : Nat} {v : Nat} (h : plain t k a b = some v) := (plain_range width h).2.2
  have bool (c : Bool) : Estimate.Correct ⟨⟨0,1⟩,none⟩ a c.toNat :=
    ⟨⟨Nat.zero_le _,by cases c <;> decide⟩,fun _ bad => nomatch bad⟩
  obtain ⟨eq,ne,lt,le,gt,ge⟩ := comparisons ha hb
  obtain ⟨andV,orV,xorV,band,bor,bxor,_⟩ := bitwise ha hb
  obtain ⟨_,shl,shr⟩ := shift_wrap width ha hb
  unfold binary at ok
  split at ok <;> cases ok
  · refine ⟨t.encode (t.value a + t.value b),by simp [plain,guard,ha,hb],
      wrapping_sound width x y ha ordered (t.encode_range _) ?_⟩
    intro u h; simp only [calculate] at h; split at h <;> cases h; rfl
  · refine ⟨t.encode (t.value a - t.value b),by simp [plain,guard,ha,hb],
      wrapping_sound width x y ha ordered (t.encode_range _) ?_⟩
    intro u h; simp only [calculate] at h; split at h <;> cases h; rfl
  · refine ⟨t.encode (t.value a * t.value b),by simp [plain,guard,ha,hb],
      wrapping_sound width x y ha ordered (t.encode_range _) ?_⟩
    intro u h; simp only [calculate] at h; split at h <;> cases h; rfl
  · have m := mask_le t.bits a b
    exact ⟨_,by simp [plain,guard,ha,hb],
      ⟨Nat.zero_le _,Nat.le_min.mpr ⟨Nat.le_trans m.1 x.2,Nat.le_trans m.2 y.2⟩⟩,fun _ bad => nomatch bad⟩
  · exact ⟨_,bor,unconstrained_sound (hit bor)⟩
  · exact ⟨_,bxor,unconstrained_sound (hit bxor)⟩
  · exact ⟨_,shl,unconstrained_sound (hit shl)⟩
  · exact ⟨_,shr,unconstrained_sound (hit shr)⟩
  · exact ⟨_,eq,bool _⟩
  · exact ⟨_,ne,bool _⟩
  · exact ⟨_,lt,bool _⟩
  · exact ⟨_,le,bool _⟩
  · exact ⟨_,gt,bool _⟩
  · exact ⟨_,ge,bool _⟩

-- Orient the four order opcodes as a strict test and its complement.
-- Signed order is used only when both patterns are nonnegative.
def testFor (d : Nat) (l r : Loc) (positive : Bool) : Nat → Option Comparison
  | 21 => some ⟨d,⟨l,r,.equal⟩,⟨l,r,.unequal⟩⟩
  | 22 => some ⟨d,⟨l,r,.unequal⟩,⟨l,r,.equal⟩⟩
  | 23 => if positive then some ⟨d,⟨l,r,.order 1⟩,⟨r,l,.order 0⟩⟩ else none
  | 24 => if positive then some ⟨d,⟨l,r,.order 0⟩,⟨r,l,.order 1⟩⟩ else none
  | 25 => if positive then some ⟨d,⟨r,l,.order 1⟩,⟨l,r,.order 0⟩⟩ else none
  | 26 => if positive then some ⟨d,⟨r,l,.order 0⟩,⟨l,r,.order 1⟩⟩ else none
  | _ => none

def comparison (st : Abstract) (d x y : Nat) (t : Integer) (i j : Interval) (tag : Nat) :=
  let l := st.source (.reg x)
  let r := st.source (.reg y)
  if l ≠ .reg d ∧ r ≠ .reg d then
    testFor d l r (decide (i.hi < limit t ∧ j.hi < limit t)) tag
  else none

theorem test_sound (ha : a < t.modulus) (hb : b < t.modulus)
    (run : plain t tag a b = some v) (pos : positive = true → a < limit t ∧ b < limit t)
    (dst : word s d = some v) (left : raw mem s l = a) (right : raw mem s r = b)
    (ok : testFor d l r positive tag = some c) : c.Valid mem s := by
  obtain ⟨eq,ne,lt,le,gt,ge⟩ := comparisons ha hb
  have forward (h : positive = true) : t.before a b = decide (a < b) := by
    rw [← Integer.order ha hb,positive_value (pos h).1,positive_value (pos h).2]
    simp [Int.ofNat_lt]
  have backward (h : positive = true) : t.before b a = decide (b < a) := by
    rw [← Integer.order hb ha,positive_value (pos h).1,positive_value (pos h).2]
    simp [Int.ofNat_lt]
  unfold testFor at ok
  split at ok
  all_goals try split at ok
  all_goals cases ok
  all_goals
    first | rw [eq] at run | rw [ne] at run
          | rw [lt,forward (by assumption)] at run | rw [le,backward (by assumption)] at run
          | rw [gt,backward (by assumption)] at run | rw [ge,forward (by assumption)] at run
    cases run
    simp [Comparison.Valid,Constraint.Holds,dst,left,right,Bool.toNat_eq_one,
      Bool.toNat_eq_zero,Nat.not_lt,Nat.succ_le_iff]

theorem comparison_sound (sat : Satisfies st s mem)
    (x : i.Mem (raw mem s (.reg p))) (y : j.Mem (raw mem s (.reg q)))
    (ha : raw mem s (.reg p) < t.modulus) (hb : raw mem s (.reg q) < t.modulus)
    (run : plain t tag (raw mem s (.reg p)) (raw mem s (.reg q)) = some v)
    (ok : comparison st d p q t i j tag = some c) : c.Valid mem (write s d v) := by
  unfold comparison at ok
  dsimp only at ok
  split at ok
  · next disjoint =>
    have frame (z : Loc) (h : st.source z ≠ .reg d) :
        raw mem (write s d v) (st.source z) = raw mem s z := by
      rw [raw,(write_frame s d v).2.2.2.2.2 _ h]
      exact sat.copies z
    refine test_sound ha hb run ?_ (write_frame s d v).1
      (frame _ disjoint.1) (frame _ disjoint.2) ok
    intro h
    obtain ⟨u,w⟩ := of_decide_eq_true h
    exact ⟨Nat.lt_of_le_of_lt x.2 u,Nat.lt_of_le_of_lt y.2 w⟩
  · contradiction

end Oath.BIR.Generic.Safety
