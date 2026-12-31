import Oath.X64.LLVM.Scalar

/- Relate the integer flag and floating production formulas to the
   architectural operations. A schedule denotes the full set of possible
   scalar production commits, including both signs of quiet NaNs. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic
set_option backward.match.sparseCases false

abbrev signedType (w : Nat) : Integer := ⟨w,true⟩

theorem signed_word (width : 0 < w) (x : Nat) :
    Word.signed w x = (signedType w).value x := by
  have size : (signedType w).modulus / 2 = 2^(w-1) := by
    cases w with
    | zero => contradiction
    | succ w => exact (Nat.pow_succ 2 w ▸ Nat.mul_div_cancel _ (by decide : 0 < 2) :
        2^(w+1) / 2 = 2^w)
  change Word.signed w x = if decide ((signedType w).modulus/2 ≤ x) then
    (x : Int) - (signedType w).modulus else x
  rw [Word.signed,size,Integer.modulus,Int.natCast_pow]
  simp only [decide_eq_true_eq]
  by_cases h : x < 2^(w-1)
  · rw [ite_eq_left h,ite_eq_right (Nat.not_le.mpr h)]
  · rw [ite_eq_right h,ite_eq_left (Nat.le_of_not_gt h)]; rfl

theorem wrapped (w : Nat) (z : Int) :
    Word.wrap w z = (signedType w).encode z := by
  rw [Word.wrap,Integer.encode,Integer.modulus,Int.natCast_pow]; rfl

theorem signed_loss (width : 0 < w) (z : Int) :
    decide (Word.signed w (Word.wrap w z) ≠ z) = !(signedType w).fits z := by
  rw [signed_word width,wrapped,Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true']
  have valid := Integer.value_fits (t := signedType w) width ((signedType w).encode_range z)
  constructor
  · intro ne
    exact Bool.eq_false_iff.mpr (fun fits => ne (Integer.value_encode width fits))
  · intro no eq
    rw [eq,no] at valid
    contradiction

theorem unsigned_loss (w x : Nat) :
    decide (x ≥ 2^w) = !(Integer.mk w false).fits x := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true]
  rw [Integer.fits_iff,ite_eq_right Bool.false_ne_true]
  simp only [Int.natCast_nonneg,true_and,Int.ofNat_lt,Integer.modulus,Nat.not_lt]

theorem loss_result (t : Integer) (z : Int) :
    (if t.fits z then Except.ok (ε := Nat) (t.encode z) else .error 0).toOption.isNone =
      !t.fits z := by cases t.fits z <;> rfl

theorem sum_flags (width : 0 < w) (ρ : Inputs) (x y : Expr) :
    let f := (Flags.arithmetic false w (x.eval ρ) (y.eval ρ) false).2
    f.cf.map Bool.toNat = some ((Expr.overflow ⟨w,false⟩ .add x y).eval ρ) ∧
    f.ofl.map Bool.toNat = some ((Expr.overflow ⟨w,true⟩ .add x y).eval ρ) := by
  simp only [Flags.arithmetic,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero,
    Int.natCast_zero,Int.add_zero,Option.map_some,Expr.overflow_eval,calculate,loss_result]
  constructor
  · rw [unsigned_loss]
    simp only [Int.natCast_add,Integer.value,Bool.false_and,Bool.false_eq_true,ite_false]
  · rw [signed_loss width,signed_word width,signed_word width]

theorem difference_flags (width : 0 < w) (ρ : Inputs) (x y : Expr) (small : x.eval ρ < 2^w) :
    let f := (Flags.arithmetic true w (x.eval ρ) (y.eval ρ) false).2
    f.cf.map Bool.toNat = some ((Expr.overflow ⟨w,false⟩ .sub x y).eval ρ) ∧
    f.ofl.map Bool.toNat = some ((Expr.overflow ⟨w,true⟩ .sub x y).eval ρ) := by
  simp only [Flags.arithmetic,ite_true,Bool.toNat_false,Nat.add_zero,Int.natCast_zero,
    Int.sub_zero,Option.map_some,Expr.overflow_eval,calculate,loss_result]
  constructor
  · have hi : (x.eval ρ : Int) - y.eval ρ < ↑(2^w : Nat) :=
      Int.lt_of_le_of_lt (Int.sub_le_self _ (Int.natCast_nonneg _)) (Int.ofNat_lt.mpr small)
    have eq : decide (x.eval ρ < y.eval ρ) =
        !(Integer.mk w false).fits ((x.eval ρ : Int) - y.eval ρ) := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true]
      rw [Integer.fits_iff,ite_eq_right Bool.false_ne_true]
      simp only [Integer.modulus,hi,and_true,Int.sub_nonneg,Int.ofNat_le,Nat.not_le]
    rw [eq]; rfl
  · rw [signed_loss width,signed_word width,signed_word width]

theorem product_flags (width : 0 < w) (ρ : Inputs) (x y : Expr) (sign : Bool) :
    let f := (State.product w (x.eval ρ) (y.eval ρ) sign).2
    f.cf = f.ofl ∧ f.ofl.map Bool.toNat = some ((Expr.overflow ⟨w,sign⟩ .mul x y).eval ρ) := by
  refine ⟨rfl,?_⟩
  cases sign
  · simp only [State.product,Bool.false_eq_true,ite_false,Option.map_some,Expr.overflow_eval,
      calculate,loss_result,unsigned_loss,Int.natCast_mul]
    rfl
  · simp only [State.product,ite_true,Option.map_some,Expr.overflow_eval,calculate,loss_result]
    rw [signed_loss width,signed_word width,signed_word width]

theorem alu (width : 0 < w) (ρ : Inputs) (x y : Expr)
    (a : x.eval ρ < 2^w) (b : y.eval ρ < 2^w) (sub : Bool) :
    (Flags.arithmetic sub w (x.eval ρ) (y.eval ρ) false).1 =
      (Expr.binary (if sub then .sub else .add) w x y).eval ρ := by
  have wrap := wrapping_arithmetic (t := signedType w) a b
  have raw : x.eval ρ < (signedType w).modulus ∧ y.eval ρ < (signedType w).modulus := ⟨a,b⟩
  simp only [plain,guard,ite_eq_left raw,bind,pure,Option.bind,Option.some.injEq] at wrap
  cases sub <;> simp only [Expr.binary_eval,Flags.arithmetic,Bool.toNat_false,Int.natCast_zero,
    Int.add_zero,Int.sub_zero,wrapped,signed_word width,Bool.false_eq_true,ite_false,ite_true]
  · exact wrap.1
  · exact wrap.2.1

theorem bitwise (f : Bool → Bool → Bool) (w x y : Nat) :
    Word.bits f w x y = bits f w x y := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    rw [Word.bits,bits,ih]
    have test (n : Nat) : (n == 1) = decide (n = 1) := by
      rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq]
    rw [test,test]

theorem scalar_replies {s : Machine} {p : Production} (hit : s.issue = .ok (.produce p))
    (scalar : p.scalar = true) :
    s.Step u ↔ ∃ reply, u = p.commit (choose p.format p.usual reply) := by
  rw [Machine.produce_iff hit]
  constructor
  · rintro ⟨y,ok,rfl⟩
    exact ⟨y,by rw [all_replies ((Production.scalar_iff scalar).mp ok)]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(Production.scalar_iff scalar).mpr choice,rfl⟩

theorem scalar_bits {p : Production} {tag : Nat} {x y : Expr} (scalar : p.scalar = true) (ρ : Inputs)
    (v : p.usual = p.format.binary tag (x.eval ρ) (y.eval ρ)) (i : Nat) :
    let out := p.commit (choose p.format p.usual (ρ.reply i))
    (out.vec p.dest).low.val % 2^p.format.width = (Expr.fp p.format tag i x y).eval ρ := by
  have ok : p.Allowed (choose p.format p.usual (ρ.reply i)) :=
    (Production.scalar_iff scalar).mpr choice
  exact (Production.scalar_commit scalar ok).1.trans (by rw [v]; rfl)

theorem elision_domain (small : a < 2^f.width)
    (same : choose f (Neutral.result f a op) reply = a) : Neutral.domain f a = true := by
  have ok : Produced f (Neutral.result f a op) (choose f (Neutral.result f a op) reply) := choice
  rw [same] at ok
  exact Neutral.required small ok

end Oath.X64.LLVM
