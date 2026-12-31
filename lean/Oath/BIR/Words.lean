import Oath.BIR.Arithmetic
import Oath.BIR.Types

/- The checked term and the finite word evaluator consume a pair of low
   digits at each step of a fold over the width. Relate the two for
   arbitrary widths and operands, one digit at a time. -/
namespace Oath.BIR.Words
open Term

def power (w : Term) := S ⋆ (glob 45 ⋆ w)
def narrow (w x : Term) := glob 79 ⋆ x ⋆ power w
def low (x : Term) := glob 37 ⋆ (glob 79 ⋆ x ⋆ numeral 2) ⋆ numeral 1
def high (x : Term) := glob 78 ⋆ x ⋆ numeral 2
def join (useOr : Bool) (x y : Term) :=
  if useOr then glob 11 ⋆ B ⋆ low y ⋆ Y ⋆ low x else glob 16 ⋆ low x ⋆ low y
def digit (b x : Term) := glob 11 ⋆ N ⋆ b ⋆ (S ⋆ plus x x) ⋆ plus x x
def step (useOr : Bool) :=
  lam N (lam (lam N (N ⇒' N ⇒' N) ⋆ ♯0) (lam N (lam N
    (digit (join useOr ♯1 ♯0) (♯2 ⋆ high ♯1 ⋆ high ♯0)))))
def fold (useOr : Bool) (w : Nat) :=
  inductionN (N ⇒' N ⇒' N) (lam N (lam N Z)) (step useOr) (numeral w)

theorem sub_fold : sub σ (fold useOr w) = fold useOr w := by
  cases useOr <;> simp only [fold,inductionN,sub,sub_numeral] <;> rfl

def combine (useOr a b : Bool) := if useOr then a || b else a && b
def bits (useOr : Bool) (w a b : Nat) := Generic.bits (combine useOr) w a b

theorem bit (op : Bool) (w a b i : Nat) :
    Generic.digit (bits op w a b) i =
      (decide (i < w) && combine op (Generic.digit a i) (Generic.digit b i)) :=
  Generic.bits_digit ..

variable {D : Defs} (L : Library D)
include L

theorem power_denotes (a : Denotes D x m) : Denotes D (power x) (2^m) := by
  have e : (2^m-1).succ = 2^m := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)
  rw [← e]
  exact .arg S (L.capacity a)

theorem narrow_denotes (a : Denotes D x m) (w : Nat) :
    Denotes D (narrow (numeral w) x) (m % 2^w) :=
  L.remainder a (power_denotes L (.refl _)) (Nat.two_pow_pos w)

private theorem low_denotes (a : Denotes D x m) : Truth D (low x) (decide (m%2 = 1)) := by
  exact L.same (L.remainder a (.refl _) (by decide : 0 < 2)) (.refl _)

private theorem join_denotes (op : Bool) (a : Denotes D x m) (b : Denotes D y n) :
    Truth D (join op x y) (combine op (decide (m%2 = 1)) (decide (n%2 = 1))) := by
  cases op
  · exact L.both (low_denotes L a) (low_denotes L b)
  · refine (L.choose B (low_denotes L b) Y (low x)).trans ?_
    simp only [combine,ite_true]
    cases decide (n%2 = 1)
    · simpa only [Bool.or_false,Bool.false_eq_true,ite_false] using low_denotes L a
    · simp only [Bool.or_true,ite_true]; exact .refl _

private theorem digit_denotes (c : Truth D t b) (a : Denotes D x m) :
    Denotes D (digit t x) (b.toNat + 2*m) := by
  refine (L.choose N c _ _).trans ?_
  rw [Nat.two_mul]
  cases b with
  | false => rw [Bool.toNat_false,Nat.zero_add]; exact L.add a a
  | true => rw [Bool.toNat_true,Nat.one_add]; exact .arg S (L.add a a)

theorem fold_denotes (op : Bool) (w : Nat) (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (fold op w ⋆ x ⋆ y) (bits op w m n) := by
  induction w generalizing x y m n with
  | zero =>
    exact (((Conv.root .nz).fn x).fn y).trans (two (Red.refl (a := lam N (lam N Z))) x y).conv
  | succ w ih =>
    let tail := fold op w
    have unroll : Conv D (fold op (w+1) ⋆ x ⋆ y)
        (digit (join op x y) (tail ⋆ high x ⋆ high y)) := by
      refine (((Conv.root .ns).fn x).fn y).trans ?_
      cases op <;> exact (four (Red.refl (a := step _)) (numeral w) tail x y).conv
    exact unroll.trans (digit_denotes L (join_denotes L op a b)
      (ih (L.quotient a (.refl _) (by decide : 0 < 2)) (L.quotient b (.refl _) (by decide : 0 < 2))))

omit L in
private theorem pow_lt (lt : i < k) : 2^i < 2^k := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

omit L in
private theorem mask_digit (hi : i < w) (k : Nat) :
    Generic.digit ((1 <<< k) % 2^w) i = decide (i = k) := by
  rw [Nat.one_shiftLeft,Generic.digit]
  by_cases bound : k < w
  · rw [Nat.mod_eq_of_lt (pow_lt bound)]
    rcases Nat.lt_trichotomy i k with lt | rfl | gt
    · rw [← Nat.pow_sub_mul_pow 2 (Nat.le_of_lt lt),Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.sub_pos_of_lt lt)),
        decide_eq_false (Nat.ne_of_lt lt)]
      rfl
    · rw [Nat.div_self (Nat.two_pow_pos _),decide_eq_true (rfl : i = i)]; rfl
    · rw [Nat.div_eq_of_lt (pow_lt gt),decide_eq_false (Nat.ne_of_gt gt)]; rfl
  · have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt bound))
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.le_of_not_lt bound)),Nat.zero_div,
      decide_eq_false ne]; rfl

omit L in
private theorem zero_of_digits (small : a < 2^w) (h : ∀ i, i < w → Generic.digit a i = false) :
    a = 0 := by
  induction w generalizing a with
  | zero => exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
  | succ w ih =>
    rw [Nat.pow_succ] at small
    have high := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr small)
      (fun i lt => (Generic.digit_succ a i).symm.trans (h _ (Nat.succ_lt_succ lt)))
    have low := h 0 (Nat.zero_lt_succ w)
    rw [Generic.digit,Nat.pow_zero,Nat.div_one] at low
    rw [← Nat.div_add_mod a 2,high,Nat.mul_zero,Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · exact e
    · rw [e] at low; contradiction

omit L in
theorem mask_test (x k w : Nat) (h : k < w) :
    bits false w x ((1 <<< k) % 2^w) = 0 ↔ Generic.digit x k = false := by
  constructor
  · intro e
    have v := congrArg (fun n => Generic.digit n k) e
    rw [bit,mask_digit h,decide_eq_true h,Bool.true_and] at v
    simpa [combine,Generic.digit] using v
  · intro e
    apply zero_of_digits (Generic.bits_range ..)
    intro i lt
    rw [Generic.bits_digit,mask_digit lt]
    by_cases same : i = k
    · subst i; simp [combine,e]
    · simp [combine,same]

omit L in
theorem store_bit (data : Nat → Nat) (byte k addr i : Nat) (hi : i < 8) :
    Generic.digit (storeByte data byte (bits true 8 (data byte) ((1 <<< k) % 2^8)) addr) i =
      if addr = byte ∧ i = k then true else Generic.digit (data addr) i := by
  by_cases hit : addr = byte
  · subst addr
    rw [load_store_same,bit,mask_digit hi]
    by_cases pos : i = k
    · subst k; simp [combine,hi]
    · simp [combine,hi,pos]
  · simp [hit,load_store_other data byte _ addr hit]

end Oath.BIR.Words
