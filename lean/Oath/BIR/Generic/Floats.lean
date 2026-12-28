/- Binary32 and binary64 on raw words. A finite magnitude is an integer
   multiple of the least positive subnormal, 2^-149 or 2^-1074. Keep that
   integer (or an exact ratio of two integers) until the final rounding.
   In particular there is no intermediate binary64 rounding for binary32. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

inductive FP where
  | f32 | f64
  deriving DecidableEq

namespace FP

def ofWidth : Nat → Option FP
  | 32 => some .f32
  | 64 => some .f64
  | _ => none

def width : FP → Nat | .f32 => 32 | .f64 => 64
def fraction : FP → Nat | .f32 => 23 | .f64 => 52
def scale : FP → Nat | .f32 => 2^149 | .f64 => 2^1074
def infinity : FP → Nat | .f32 => 0x7f800000 | .f64 => 0x7ff0000000000000
def nan : FP → Nat | .f32 => 0x7fc00000 | .f64 => 0x7ff8000000000000
def signBit (f : FP) := 2^(f.width-1)
def hidden (f : FP) := 2^f.fraction
def negative (f : FP) (a : Nat) := decide (f.signBit ≤ a)
def mag (f : FP) (a : Nat) := a % f.signBit

-- Sign operations preserve even a signaling NaN's payload.
def sign (f : FP) (neg : Bool) (m : Nat) := if neg then f.signBit + m else m
def negate (f : FP) (a : Nat) := f.sign (!f.negative a) (f.mag a)

def units (f : FP) (m : Nat) : Nat :=
  let e := m / f.hidden
  if e = 0 then m else (f.hidden + m % f.hidden) * 2^(e-1)

-- Compare to the exact midpoint. At a tie, increment just an odd
-- significand. The same rule is used for ratios and square roots.
def nearest (q lhs rhs : Nat) :=
  if rhs < lhs ∨ (lhs = rhs ∧ q % 2 = 1) then q+1 else q

theorem halfway (q midpoint : Nat) :
    nearest q midpoint midpoint = if q % 2 = 1 then q+1 else q := by
  simp [nearest]

theorem below_half (q : Nat) (lt : lhs < rhs) : nearest q lhs rhs = q :=
  ite_eq_right (fun h => h.elim (Nat.not_lt.mpr (Nat.le_of_lt lt)) (fun e => Nat.ne_of_lt lt e.1))

theorem above_half (q : Nat) (lt : rhs < lhs) : nearest q lhs rhs = q+1 :=
  ite_eq_left (.inl lt)

-- The spacing is 2^shift subnormal units. Adding the full rounded
-- significand to shift * hidden includes the implicit bit and carries
-- into the next exponent, including at the subnormal/normal boundary.
def pack (f : FP) (neg : Bool) (shift q : Nat) :=
  f.sign neg (Nat.min (shift * f.hidden + q) f.infinity)

def round (f : FP) (neg : Bool) (n d : Nat) : Nat :=
  let shift := (n/d).log2 - f.fraction
  let step := d * 2^shift
  f.pack neg shift (nearest (n/step) (2 * (n%step)) step)

-- sqrt(m / scale) * scale = sqrt(m * scale). Compare the square
-- of the midpoint with the original radicand, never a truncated one.
def root (f : FP) (m : Nat) : Nat :=
  let rad := f.units m * f.scale
  let shift := rad.log2 / 2 - f.fraction
  let step := 2^shift
  let q := Nat.sqrt (rad / (step * step))
  let twice := (2*q+1) * step
  f.pack false shift (nearest q (4*rad) (twice*twice))

def add (f : FP) (sx sy : Bool) (x y : Nat) : Nat :=
  if x = f.infinity ∨ y = f.infinity then
    if x = y ∧ sx ≠ sy then f.nan
    else f.sign (if x = f.infinity then sx else sy) f.infinity
  else
    let a := f.units x
    let b := f.units y
    if sx = sy then f.round sx (a+b) 1
    else if a = b then 0
    else if a < b then f.round sy (b-a) 1 else f.round sx (a-b) 1

def mul (f : FP) (neg : Bool) (x y : Nat) : Nat :=
  if x = f.infinity ∨ y = f.infinity then
    if x = 0 ∨ y = 0 then f.nan else f.sign neg f.infinity
  else f.round neg (f.units x * f.units y) f.scale

def div (f : FP) (neg : Bool) (x y : Nat) : Nat :=
  if (x = 0 ∧ y = 0) ∨ (x = f.infinity ∧ y = f.infinity) then f.nan
  else if x = f.infinity ∨ y = 0 then f.sign neg f.infinity
  else if x = 0 ∨ y = f.infinity then f.sign neg 0
  else f.round neg (f.units x * f.scale) (f.units y)

-- Raw magnitude order works for finite values and infinities. Collapse
-- the two zeros before considering sign; unordered satisfies only Ne.
def predicate (f : FP) (op a b : Nat) : Bool :=
  let x := f.mag a
  let y := f.mag b
  if f.infinity < x ∨ f.infinity < y then op == 22 else
  let eq := a == b || (x == 0 && y == 0)
  let lt := !eq && (if f.negative a != f.negative b then f.negative a
    else if f.negative a then decide (y < x) else decide (x < y))
  match op with
  | 21 => eq | 22 => !eq | 23 => lt | 24 => lt || eq | 25 => !lt && !eq | _ => !lt

def binary (f : FP) (op a b : Nat) : Nat :=
  let x := f.mag a
  let y := f.mag b
  let sx := f.negative a
  let sy := f.negative b
  if 21 ≤ op then (f.predicate op a b).toNat
  else if f.infinity < x ∨ f.infinity < y then f.nan
  else match op with
    | 16 => f.add sx sy x y
    | 17 => f.add sx (!sy) x y
    | 18 => f.mul (sx != sy) x y
    | _ => f.div (sx != sy) x y

-- BirMathOp: Sqrt, Abs, Floor, Ceil, Trunc. Integral rounding retains
-- the sign of a zero result. Only Abs bypasses NaN canonicalization.
def math (f : FP) (op a : Nat) : Nat :=
  let x := f.mag a
  let neg := f.negative a
  if op = 1 then x
  else if f.infinity < x then f.nan
  else if op = 0 ∧ neg ∧ x ≠ 0 then f.nan
  else if x = f.infinity ∨ x = 0 then f.sign neg x
  else if op = 0 then f.root x
  else
    let n := f.units x
    let away := (op == 2 && neg) || (op == 3 && !neg)
    let q := n / f.scale + (away && n % f.scale != 0).toNat
    f.round neg (q * f.scale) 1

def fromInt (f : FP) (n : Int) : Nat :=
  f.round (decide (n < 0)) (n.natAbs * f.scale) 1

-- Saturate in the destination type after truncating toward zero. The
-- negative signed bound has one more unit of magnitude than the positive.
def toInt (f : FP) (bits : Nat) (signed : Bool) (a : Nat) : Nat :=
  let x := f.mag a
  let modulus := 2^bits
  let n := if x = f.infinity then modulus else f.units x / f.scale
  if f.infinity < x then 0
  else if f.negative a then
    if signed then (modulus - Nat.min n (modulus/2)) % modulus else 0
  else Nat.min n ((if signed then modulus/2 else modulus)-1)

def convert (src dst : FP) (a : Nat) : Nat :=
  let x := src.mag a
  if src.infinity < x then dst.nan
  else if x = src.infinity then dst.sign (src.negative a) dst.infinity
  else dst.round (src.negative a) (src.units x * dst.scale) src.scale

theorem ofWidth_iff : ofWidth w = some f ↔ w = f.width := by
  cases f <;> unfold ofWidth <;> split <;> simp_all [width]

theorem mag_lt (f : FP) (a : Nat) : f.mag a < f.signBit :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem sign_lt (f : FP) (neg : Bool) (small : m < f.signBit) :
    f.sign neg m < 2^f.width := by
  have size : f.signBit + f.signBit = 2^f.width := by cases f <;> decide
  rw [← size]
  cases neg
  · exact Nat.lt_of_lt_of_le small (Nat.le_add_right ..)
  · exact Nat.add_lt_add_left small _

theorem infinity_lt (f : FP) : f.infinity < f.signBit := by cases f <;> decide
theorem nan_lt (f : FP) : f.nan < 2^f.width := by cases f <;> decide

theorem negate_lt (f : FP) (a : Nat) : f.negate a < 2^f.width :=
  f.sign_lt _ (f.mag_lt a)

theorem pack_lt (f : FP) (neg : Bool) (shift q : Nat) : f.pack neg shift q < 2^f.width :=
  f.sign_lt _ (Nat.lt_of_le_of_lt (Nat.min_le_right ..) f.infinity_lt)

theorem round_lt (f : FP) (neg : Bool) (n d : Nat) : f.round neg n d < 2^f.width :=
  f.pack_lt ..

theorem root_lt (f : FP) (m : Nat) : f.root m < 2^f.width := f.pack_lt ..

theorem binary_lt (f : FP) (op a b : Nat) : f.binary op a b < 2^f.width := by
  unfold binary
  dsimp only
  split
  · cases f.predicate op a b <;> cases f <;> decide
  split
  · exact f.nan_lt
  have zero : 0 < 2^f.width := Nat.pow_pos (by decide)
  have pos : 0 < f.signBit := Nat.pow_pos (by decide)
  split <;> dsimp only [add,mul,div] <;> repeat' split
  all_goals first | exact f.nan_lt | exact f.sign_lt _ f.infinity_lt | exact f.sign_lt _ pos
                  | exact f.round_lt .. | exact zero

theorem comparison_lt (f : FP) (a b : Nat) (cmp : 21 ≤ op) : f.binary op a b < 2^1 := by
  unfold binary
  rw [ite_eq_left cmp]
  cases f.predicate op a b <;> decide

theorem math_lt (f : FP) (op a : Nat) : f.math op a < 2^f.width := by
  unfold math
  dsimp only
  repeat' split
  all_goals first | exact f.sign_lt false (f.mag_lt _) | exact f.nan_lt
                  | exact f.sign_lt _ (f.mag_lt _) | exact f.root_lt .. | exact f.round_lt ..

theorem toInt_lt (f : FP) (bits : Nat) (signed : Bool) (a : Nat) :
    f.toInt bits signed a < 2^bits := by
  have h : 0 < 2^bits := Nat.pow_pos (by decide)
  unfold toInt
  dsimp only
  split
  · exact h
  split
  · split
    · exact Nat.mod_lt _ h
    · exact h
  apply Nat.lt_of_le_of_lt (Nat.min_le_right ..)
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt h (by decide : 0 < 1))
  apply Nat.sub_le_sub_right
  split
  · exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) (Nat.div_mul_le_self ..)
  · exact Nat.le_refl _

theorem convert_lt (src dst : FP) (a : Nat) : src.convert dst a < 2^dst.width := by
  unfold convert
  dsimp only
  split
  · exact dst.nan_lt
  split
  · exact dst.sign_lt _ dst.infinity_lt
  · exact dst.round_lt ..

end FP
end Oath.BIR.Generic
