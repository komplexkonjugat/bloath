import Oath.BIR.Generic.SafetyDomain

/- The machine holds raw bit patterns. Use natural arithmetic only in
   the nonnegative part of the signed domain. A successful prediction
   proves both absence of a trap and the result range. If the prediction
   fails, a checked instruction can still continue with a full-width word. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {i j : Interval} {t : Integer} {a b : Nat}

def limit (t : Integer) := if t.signed then t.modulus / 2 else t.modulus

theorem half_lt (t : Integer) : t.modulus / 2 < t.modulus := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
  rw [Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem limit_le (t : Integer) : limit t ≤ t.modulus := by
  unfold limit; split
  · exact Nat.le_of_lt (half_lt t)
  · exact Nat.le_refl _

theorem positive_value (h : a < limit t) : t.value a = (a : Int) := by
  unfold limit at h
  unfold Integer.value
  by_cases sign : t.signed = true
  · rw [ite_eq_left sign] at h
    simp only [decide_eq_false (Nat.not_le.mpr h),Bool.and_false,Bool.false_eq_true,ite_false]
  · simp only [Bool.eq_false_iff.mpr sign,Bool.false_and,Bool.false_eq_true,ite_false]

theorem positive_exact (width : 0 < t.bits) (h : a < limit t) :
    t.fits (a : Int) = true ∧ t.encode (a : Int) = a := by
  have lt := Nat.lt_of_lt_of_le h (limit_le t)
  rw [← positive_value h]
  exact ⟨Integer.value_fits width lt,Integer.encode_value lt⟩

def castRange (src dst : Integer) (x : Interval) :=
  if x.hi < dst.modulus ∧ (x.hi < limit src ∨ dst.bits ≤ src.bits) then x else full dst

theorem cast_sound (m : i.Mem a) (lt : a < t.modulus) (dst : Integer) :
    (castRange t dst i).Mem (dst.encode (t.value a)) := by
  unfold castRange
  split
  · next h =>
    have small := Nat.lt_of_le_of_lt m.2 h.1
    rcases h.2 with pos|le
    · rw [positive_value (Nat.lt_of_le_of_lt m.2 pos),Integer.encode_nat,Nat.mod_eq_of_lt small]
      exact m
    · rw [Integer.truncate le lt,Nat.mod_eq_of_lt small]
      exact m
  · exact full_mem (dst.encode_range _)

structure Estimate where
  range : Interval
  increment : Option Nat := none

def Estimate.Correct (e : Estimate) (x v : Nat) :=
  e.range.Mem v ∧ ∀ k, e.increment = some k → v = x + k

def unconstrained (t : Integer) : Estimate := ⟨full t,none⟩

theorem unconstrained_sound (lt : v < t.modulus) : (unconstrained t).Correct a v :=
  ⟨full_mem lt,fun _ bad => nomatch bad⟩

def divSafe (t : Integer) (x y : Interval) : Bool :=
  decide (0 < y.lo ∧ (t.signed = false ∨ y.hi < t.modulus-1 ∨
    x.hi < t.modulus/2 ∨ t.modulus/2 < x.lo))

def predict (t : Integer) (op : Arithmetic) (x y : Interval) (ordered : Bool) : Option Estimate :=
  let pos := x.hi < limit t ∧ y.hi < limit t
  match op with
  | .add =>
    if x.hi + y.hi < limit t then
      some ⟨⟨x.lo+y.lo,x.hi+y.hi⟩,if y.lo = y.hi then some y.lo else none⟩
    else none
  | .sub =>
    if pos ∧ (y.hi ≤ x.lo ∨ ordered = true) then
      some ⟨⟨x.lo-y.hi,x.hi-y.lo⟩,none⟩
    else none
  | .mul =>
    if pos ∧ x.hi * y.hi < limit t then some ⟨⟨x.lo*y.lo,x.hi*y.hi⟩,none⟩ else none
  | .div =>
    if divSafe t x y then
      some (if pos then ⟨⟨0,x.hi/y.lo⟩,none⟩ else unconstrained t)
    else none
  | .rem =>
    if divSafe t x y then
      some (if pos then ⟨⟨0,min x.hi (y.hi-1)⟩,none⟩ else unconstrained t)
    else none
  | .neg =>
    if t.signed = true ∧ (x.hi < t.modulus/2 ∨ t.modulus/2 < x.lo) then
      some (unconstrained t)
    else none
  | .shl =>
    if y.hi < t.bits then
      some (if x.hi * 2^y.hi < limit t then ⟨⟨x.lo * 2^y.lo,x.hi * 2^y.hi⟩,none⟩ else unconstrained t)
    else none
  | .shr =>
    if y.hi < t.bits then
      some (if x.hi < limit t then ⟨⟨x.lo / 2^y.hi,x.hi / 2^y.lo⟩,none⟩ else unconstrained t)
    else none

theorem div_safe (x : i.Mem a) (y : j.Mem b) (ok : divSafe t i j) :
    0 < j.lo ∧ b ≠ 0 ∧ ¬(t.signed = true ∧ a = t.modulus/2 ∧ b = t.modulus-1) := by
  obtain ⟨lo,rest⟩ := of_decide_eq_true ok
  refine ⟨lo,Nat.ne_of_gt (Nat.lt_of_lt_of_le lo y.1),?_⟩
  rintro ⟨sign,rfl,rfl⟩
  rcases rest with u|v|w|z
  · rw [sign] at u; contradiction
  · exact Nat.not_lt.mpr y.2 v
  · exact Nat.not_lt.mpr x.2 w
  · exact Nat.not_lt.mpr x.1 z

theorem neg_safe (width : 0 < t.bits) (sign : t.signed = true) (lt : a < t.modulus)
    (ne : a ≠ t.modulus/2) : t.fits (-t.value a) = true := by
  have h := Integer.value_fits width lt
  rw [Integer.fits_iff,ite_eq_left sign] at h ⊢
  have notMin : t.value a ≠ -(↑(t.modulus/2) : Int) := by
    intro eq
    have same := eq.trans (divrem_min width sign).1.symm
    have low := half_lt t
    have enc := congrArg t.encode same
    rw [Integer.encode_value lt,Integer.encode_value low] at enc
    exact ne enc
  have strict : -(↑(t.modulus/2) : Int) < t.value a := by
    apply Int.lt_of_not_ge
    exact fun le => notMin (Int.le_antisymm le h.1)
  have neg := Int.neg_lt_neg strict
  rw [Int.neg_neg] at neg
  exact ⟨Int.neg_le_neg (Int.le_of_lt h.2),neg⟩

theorem predict_sound (width : 0 < t.bits) (x : i.Mem a) (y : j.Mem b)
    (ha : a < t.modulus) (ordered : rel = true → b ≤ a)
    (ok : predict t op i j rel = some e) :
    ∃ v, calculate t op a b = .ok v ∧ e.Correct a v := by
  have px (h : i.hi < limit t) := positive_value (Nat.lt_of_le_of_lt x.2 h)
  have py (h : j.hi < limit t) := positive_value (Nat.lt_of_le_of_lt y.2 h)
  cases op <;> simp only [predict] at ok <;> split at ok
  all_goals try contradiction
  case add.isTrue h =>
    cases ok
    have upper := Nat.add_le_add x.2 y.2
    obtain ⟨fits,enc⟩ := positive_exact width (Nat.lt_of_le_of_lt upper h)
    refine ⟨a+b,?_,⟨Nat.add_le_add x.1 y.1,upper⟩,?_⟩
    · simp only [calculate,px (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h),
        py (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h),← Int.natCast_add,fits,ite_true,enc]
    · intro k inc
      dsimp only at inc
      split at inc
      · next eq =>
        cases inc
        rw [Nat.le_antisymm (Nat.le_trans y.2 (Nat.le_of_eq eq.symm)) y.1]
      · contradiction
  case sub.isTrue h =>
    cases ok
    have le : b ≤ a := h.2.elim (fun l => Nat.le_trans y.2 (Nat.le_trans l x.1)) ordered
    have small := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le a b) x.2) h.1.1
    obtain ⟨fits,enc⟩ := positive_exact width small
    refine ⟨a-b,?_,⟨Nat.le_trans (Nat.sub_le_sub_left y.2 _) (Nat.sub_le_sub_right x.1 _),
      Nat.le_trans (Nat.sub_le_sub_right x.2 _) (Nat.sub_le_sub_left y.1 _)⟩,fun _ bad => nomatch bad⟩
    simp only [calculate,px h.1.1,py h.1.2,← Int.ofNat_sub le,fits,ite_true,enc]
  case mul.isTrue h =>
    cases ok
    have upper := Nat.mul_le_mul x.2 y.2
    obtain ⟨fits,enc⟩ := positive_exact width (Nat.lt_of_le_of_lt upper h.2)
    refine ⟨a*b,?_,⟨Nat.mul_le_mul x.1 y.1,upper⟩,fun _ bad => nomatch bad⟩
    simp only [calculate,px h.1.1,py h.1.2,← Int.natCast_mul,fits,ite_true,enc]
  case div.isTrue h =>
    cases ok
    obtain ⟨pos,nz,safe⟩ := div_safe x y h
    refine ⟨_,(divrem_exact nz safe).1,?_⟩
    split
    · next p =>
      have small : a / b < t.modulus :=
        (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le pos y.1)).mpr
          (Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le pos y.1)))
      rw [px p.1,py p.2,← Int.ofNat_tdiv,Integer.encode_nat,Nat.mod_eq_of_lt small]
      exact ⟨⟨Nat.zero_le _,Nat.le_trans (Nat.div_le_div_right x.2)
        (Nat.div_le_div_left y.1 pos)⟩,fun _ bad => nomatch bad⟩
    · exact unconstrained_sound (t.encode_range _)
  case rem.isTrue h =>
    cases ok
    obtain ⟨pos,nz,safe⟩ := div_safe x y h
    refine ⟨_,(divrem_exact nz safe).2,?_⟩
    split
    · next p =>
      rw [px p.1,py p.2,← Int.ofNat_tmod,Integer.encode_nat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)]
      exact ⟨⟨Nat.zero_le _,Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le ..) x.2,
        Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_of_lt_of_le pos y.1)) y.2)⟩⟩,
        fun _ bad => nomatch bad⟩
    · exact unconstrained_sound (t.encode_range _)
  case neg.isTrue h =>
    cases ok
    have ne := h.2.elim (fun u => Nat.ne_of_lt (Nat.lt_of_le_of_lt x.2 u))
      (fun l => Nat.ne_of_gt (Nat.lt_of_lt_of_le l x.1))
    refine ⟨_,?_,unconstrained_sound (t.encode_range (-t.value a))⟩
    simp only [calculate,neg_safe width h.1 ha ne,ite_true]
  case shl.isTrue h =>
    cases ok
    refine ⟨_,(shift_exact (Nat.lt_of_le_of_lt y.2 h) a).1,?_⟩
    split
    · next bound =>
      have u := Nat.mul_le_mul x.2 (Nat.pow_le_pow_right (by decide : 0 < 2) y.2)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le bound (limit_le t)))]
      exact ⟨⟨Nat.mul_le_mul x.1 (Nat.pow_le_pow_right (by decide) y.1),u⟩,fun _ bad => nomatch bad⟩
    · exact unconstrained_sound (Nat.mod_lt _ (Nat.two_pow_pos _))
  case shr.isTrue h =>
    cases ok
    refine ⟨_,(shift_exact (Nat.lt_of_le_of_lt y.2 h) a).2,?_⟩
    split
    · next pos =>
      rw [logical_right ha (px pos)]
      have l := Nat.pow_le_pow_right (by decide : 0 < 2) y.1
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) y.2
      exact ⟨⟨Nat.le_trans (Nat.div_le_div_left u (Nat.two_pow_pos _)) (Nat.div_le_div_right x.1),
        Nat.le_trans (Nat.div_le_div_right x.2) (Nat.div_le_div_left l (Nat.two_pow_pos _))⟩,
        fun _ bad => nomatch bad⟩
    · exact unconstrained_sound (t.encode_range _)

end Oath.BIR.Generic.Safety
