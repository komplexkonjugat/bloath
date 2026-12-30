import Oath.Wasm.LLVM.Optimized.Lanes

/- The target selects individual bits. The source selects entire lanes.
   Both operations agree when the comparison expanded a single Boolean
   to an all-zero or all-one lane. No arithmetic choice is made here. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP bits digit bits_digit bits_range)
set_option backward.match.sparseCases false

def blend (w : Nat) (m x y : E) :=
  E.bin (.bor w) (.bin (.band w) m x)
    (.bin (.band w) (.bin (.xor w) m (.num (2^w-1))) y)

theorem blend_bit (ρ : Env) (m x y : E) {i w : Nat} (h : i < w) :
    digit ((blend w m x y).eval ρ) i =
      (if digit (m.eval ρ) i then digit (x.eval ρ) i else digit (y.eval ρ) i) := by
  simp only [blend,E.eval,Op.eval,bits_digit,decide_eq_true h,Bool.true_and,ones w i h]
  cases digit (m.eval ρ) i <;> simp

def expand (w : Nat) (b : E) := E.bin (.mul w) (.num (2^w-1)) b

theorem blend_eval (ρ : Env) (w : Nat) {b x y : E} (hb : b.eval ρ < 2)
    (hx : x.eval ρ < 2^w) (hy : y.eval ρ < 2^w) :
    (blend w (expand w b) x y).eval ρ = if b.eval ρ = 1 then x.eval ρ else y.eval ρ := by
  have lt : (blend w (expand w b) x y).eval ρ < 2^w := bits_range ..
  have raw : (if b.eval ρ = 1 then x.eval ρ else y.eval ρ) < 2^w := by split <;> assumption
  suffices ∀ i, i < w → digit ((blend w (expand w b) x y).eval ρ) i =
      digit (if b.eval ρ = 1 then x.eval ρ else y.eval ρ) i by
    have eq := low_ext _ _ _ this
    rwa [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt raw] at eq
  intro i hi
  rw [blend_bit ρ _ _ _ hi]
  have h := Nat.mod_two_eq_zero_or_one (b.eval ρ)
  rw [Nat.mod_eq_of_lt hb] at h
  rcases h with z|o
  · simp [expand,E.eval,Op.eval,z,digit]
  · simp only [expand,E.eval,Op.eval,o,Nat.mul_one,Nat.mod_eq_of_lt
      (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one),ones _ _ hi,ite_true]

theorem bitselect {w x y m z : Nat} (hz : z < 2^w)
    (h : ∀ i, i < w → digit z i = if digit m i then digit x i else digit y i) :
    bits (· && ·) w x m + bits (fun b t => b && !t) w y m = z := by
  induction w generalizing x y m z with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)).symm
  | succ w ih =>
    have small : z/2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← Nat.pow_succ])
    have tail := ih (x := x/2) (y := y/2) (m := m/2) small fun i hi => by
      simpa only [BIR.Generic.digit_succ] using h (i+1) (Nat.succ_lt_succ hi)
    have low := h 0 (Nat.zero_lt_succ _)
    simp only [digit,Nat.pow_zero,Nat.div_one] at low
    have b : (decide (z%2 = 1)).toNat = z%2 := by
      rcases Nat.mod_two_eq_zero_or_one z with e|e <;> rw [e] <;> rfl
    rw [bits,bits,Nat.add_add_add_comm,← Nat.mul_add,tail]
    conv => rhs; rw [← Nat.mod_add_div z 2]
    rw [← b,low]
    cases decide (m%2 = 1) <;> simp

theorem cmp_bit (ρ : Env) (f : FP) (k : Nat) (h : 21 ≤ k) (x y : E) :
    (E.bin (.fp f k) x y).eval ρ < 2 := by
  simp only [E.eval,Op.eval,FP.binary,ite_eq_left h]
  cases f.predicate k (x.eval ρ) (y.eval ρ) <;> decide

theorem cmp_mask (ρ : Env) (f : FP) (k : Nat) (h : 21 ≤ k) (x y : E) :
    (if f.predicate k (x.eval ρ) (y.eval ρ) then 2^f.width-1 else 0) =
      (expand f.width (.bin (.fp f k) x y)).eval ρ := by
  simp only [expand,E.eval,Op.eval,FP.binary,ite_eq_left h]
  cases f.predicate k (x.eval ρ) (y.eval ρ) <;>
    simp [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos f.width) Nat.zero_lt_one)]

namespace Q
def mix (m x y : Q) : Q := ⟨blend 32 m.a x.a y.a,blend 32 m.b x.b y.b,
  blend 32 m.c x.c y.c,blend 32 m.d x.d y.d⟩

theorem mixed (ρ : Env) {x y m : Q} (hx : x.ok) (hy : y.ok) (hm : m.ok) :
    bits (· && ·) 128 (x.raw.eval ρ) (m.raw.eval ρ) +
    bits (fun b t => b && !t) 128 (y.raw.eval ρ) (m.raw.eval ρ) = (mix m x y).raw.eval ρ := by
  have hz : (mix m x y).ok := by simp only [mix,blend,ok,E.hi,Op.max]; decide
  apply bitselect (packed ρ hz).2
  intro i hi
  have j := Nat.mod_lt i (by decide : 0 < 32)
  have k : i / 32 < 4 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have key (q : Q) (ok : q.ok) : digit (q.raw.eval ρ) i =
      digit ((q.atLane (i/32)).eval ρ) (i%32) := by
    rw [← lane ρ ok _ k,digit_lane _ _ _ j,Nat.div_add_mod]
  have point : ∀ u, u < 4 → (mix m x y).atLane u =
      blend 32 (m.atLane u) (x.atLane u) (y.atLane u) := four rfl rfl rfl rfl
  rw [key _ hz,key _ hm,key _ hx,key _ hy,point _ k,blend_bit ρ _ _ _ j]
end Q

end Oath.Wasm.LLVM.Optimized
