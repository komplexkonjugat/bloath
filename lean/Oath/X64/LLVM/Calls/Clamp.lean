import Oath.X64.LLVM.Calls.Extrema

/- CVTT returns the signed indefinite on overflow. LLVM compares against
   the last representable positive value below the excluded endpoint,
   then separately tests parity on the original operand. -/
namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP)
open Structural.Numeric (threshold threshold_exact saturation saturate)
set_option backward.match.sparseCases false

def cutoff (f : FP) (w : Nat) := threshold f (w-1) - 1

theorem units_bound (f : FP) (m k : Nat) (pos : 0 < k) :
    f.units m < f.units (k*f.hidden) ↔ m < k*f.hidden := by
  have hp : 0 < f.hidden := by cases f <;> decide
  simp only [FP.units,Nat.mul_div_cancel _ hp,Nat.mul_mod_left,ite_eq_right (Nat.ne_of_gt pos),Nat.add_zero]
  rw [← Nat.div_lt_iff_lt_mul hp]
  by_cases zero : m/f.hidden = 0
  · rw [ite_eq_left zero,zero]
    have sm : m < f.hidden := by
      simpa using (Nat.div_lt_iff_lt_mul hp).mp (show m/f.hidden < 1 by rw [zero]; decide)
    exact iff_of_true (Nat.lt_of_lt_of_le sm (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) pos
  rw [ite_eq_right zero]
  constructor
  · intro lt
    by_cases h : k ≤ m/f.hidden
    · exact False.elim (Nat.not_le_of_lt lt (Nat.mul_le_mul (Nat.le_add_right ..)
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h 1))))
    exact Nat.lt_of_not_ge h
  · intro lt
    have less := Nat.add_lt_add_left (Nat.mod_lt m hp) f.hidden
    have bound := Nat.mul_lt_mul_of_pos_right less (Nat.two_pow_pos (m/f.hidden-1))
    rw [← Nat.mul_two,Nat.mul_assoc,← Nat.pow_succ',Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)] at bound
    exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt lt)))

theorem threshold_order (f : FP) (m : Nat) (le : k ≤ 64) :
    threshold f k ≤ m ↔ 2^k ≤ f.units m / f.scale := by
  have pos : 0 < (if f = .f32 then 127 else 1023)+k :=
    Nat.add_pos_left (by cases f <;> decide) _
  have bound := units_bound f m _ pos
  rw [← Nat.not_lt,← Nat.not_lt (b := 2^k),Nat.div_lt_iff_lt_mul
    (by cases f <;> rw [FP.scale] <;> apply Nat.two_pow_pos : 0 < f.scale),
    ← (threshold_exact f le).2]
  exact not_congr bound.symm

theorem above (f : FP) (a : Nat) (le : w-1 ≤ 64) (ord : f.mag a ≤ f.infinity) :
    f.predicate 25 a (cutoff f w) = true ↔
      f.negative a = false ∧ threshold f (w-1) ≤ f.mag a := by
  let t := threshold f (w-1)
  have pos : 0 < t := Nat.mul_pos (Nat.add_pos_left (by cases f <;> decide) _)
    (by cases f <;> decide)
  have pred : cutoff f w < t := Nat.sub_lt pos Nat.zero_lt_one
  have low := Nat.lt_trans pred (threshold_exact f le).1
  have sign := Nat.lt_trans low f.infinity_lt
  have mag : f.mag (cutoff f w) = cutoff f w := Nat.mod_eq_of_lt sign
  have nz : cutoff f w ≠ 0 := by
    have gt : 1 < t := Nat.lt_of_lt_of_le (by cases f <;> decide : 1 < f.hidden)
      (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (by cases f <;> decide) _))
    change t-1 ≠ 0
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt gt)
  have neg : f.negative (cutoff f w) = false := decide_eq_false (Nat.not_le_of_lt sign)
  simp only [FP.predicate,mag,neg,ite_eq_right (not_or_intro (Nat.not_lt_of_ge ord)
    (Nat.not_lt_of_ge (Nat.le_of_lt low)))]
  have zero : (cutoff f w == 0) = false := Bool.eq_false_iff.mpr (fun z => nz (Nat.eq_of_beq_eq_true z))
  simp only [zero,Bool.and_false,Bool.or_false]
  cases h : f.negative a
  · have eq : f.mag a = a := Nat.mod_eq_of_lt (Nat.lt_of_not_ge (of_decide_eq_false h))
    have next : cutoff f w + 1 = t := Nat.sub_add_cancel pos
    rcases Nat.lt_trichotomy a (cutoff f w) with lt|same|gt
    · have low : ¬ t ≤ a := Nat.not_le_of_lt (Nat.lt_trans lt pred)
      have ne : (a == cutoff f w) = false :=
        Bool.eq_false_iff.mpr (fun z => Nat.ne_of_lt lt (Nat.eq_of_beq_eq_true z))
      rw [eq,ne,decide_eq_true lt]
      exact iff_of_false (fun h => nomatch h) (fun h => low h.2)
    · rw [eq,same,(Nat.beq_eq_true_eq ..).mpr rfl]
      simp only [Bool.not_true,Bool.false_and,Bool.and_false,Bool.false_eq_true, false_iff,true_and]
      exact Nat.not_le_of_lt pred
    · have high : t ≤ a := next ▸ (show cutoff f w + 1 ≤ a from gt)
      have ne : (a == cutoff f w) = false :=
        Bool.eq_false_iff.mpr (fun z => Nat.ne_of_gt gt (Nat.eq_of_beq_eq_true z))
      rw [eq,ne,decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt gt))]
      exact iff_of_true rfl ⟨rfl,high⟩
  · cases a == cutoff f w <;> exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)

theorem clamp (f : FP) (a : Nat) (pos : 0 < w) (le : w-1 ≤ 64) :
    (if GroundVector.unordered f a a then 0 else
      if f.predicate 25 a (cutoff f w) then 2^(w-1)-1 else SSE.toInt f w a) = f.toInt w true a := by
  have hi : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  simp only [GroundVector.unordered,or_self,decide_eq_true_eq,SSE.toInt,SSE.invalidInt,
    saturation f true a pos,saturate,Bool.toNat_true,ite_true]
  by_cases nan : f.infinity < f.mag a
  · rw [ite_eq_left nan,ite_eq_left nan]
  rw [ite_eq_right nan,ite_eq_right nan]
  have test := above f a le (Nat.le_of_not_gt nan)
  rw [threshold_order _ _ le] at test
  by_cases inf : f.mag a = f.infinity
  · have ge := (threshold_order f (f.mag a) le).mp
      (inf.symm ▸ Nat.le_of_lt (threshold_exact f le).1)
    simp only [test,ite_eq_left inf,decide_eq_true (Nat.le_of_eq inf.symm),Bool.true_or,ite_true,
      ite_eq_left hi,ge,and_true]
    cases f.negative a <;> rfl
  have small := Nat.lt_of_le_of_ne (Nat.le_of_not_gt nan) inf
  simp only [ite_eq_right inf,decide_eq_false (Nat.not_le_of_lt small),Bool.false_or,test]
  cases f.negative a <;> simp only [Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,
    ite_true,ite_false,decide_eq_true_eq]
  · split <;> rfl
  · split
    · next gt => rw [ite_eq_left (Nat.le_of_lt gt)]
    · rfl

theorem flags_above (f : FP) (a b : Nat) :
    (SSE.compareFlags f a b).condition 7 = some (f.predicate 25 a b) := by
  change some (!((GroundVector.unordered f a b || f.predicate 23 a b) ||
    (GroundVector.unordered f a b || f.predicate 21 a b))) = _
  unfold GroundVector.unordered FP.predicate
  dsimp only
  split
  · next h => rw [decide_eq_true h]; rfl
  · next h => rw [decide_eq_false h]; simp only [Bool.false_or,Bool.not_or]

theorem flags_below (f : FP) (a b : Nat) :
    (SSE.compareFlags f a b).condition 6 = some (!f.predicate 25 a b) := by
  have test := congrArg (Option.map (!·)) (flags_above f a b)
  change some (!(!((GroundVector.unordered f a b || f.predicate 23 a b) ||
    (GroundVector.unordered f a b || f.predicate 21 a b)))) = _ at test
  rw [Bool.not_not] at test
  exact test

end Oath.X64.LLVM.Calls
