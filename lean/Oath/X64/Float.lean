import Oath.X64.Ymm
import Oath.Ground.Replies

/- Use the BIR binary32/64 RNE operations on raw words. The additional
   status bits describe the masked x86 exceptions. In particular CVTT
   has an integer indefinite result on invalid conversion. -/
namespace Oath.X64
open Oath.BIR.Generic (FP Produced Quiet)
set_option backward.match.sparseCases false

def signaling (f : FP) (a : Nat) : Bool :=
  f.infinity < f.mag a && f.mag a < f.nan

inductive Neutral where
  | mulOne | addNegativeZero | subZero | divOne

namespace Neutral

def domain (f : FP) (a : Nat) := a < 2^f.width && !signaling f a

def result (f : FP) (a : Nat) (op : Neutral) : Nat :=
  let one := if f = .f32 then 0x3f800000 else 0x3ff0000000000000
  match op with
  | .mulOne => f.binary 18 a one
  | .addNegativeZero => f.binary 16 a f.signBit
  | .subZero => f.binary 17 a 0
  | .divOne => f.binary 19 a one

theorem reject (h : signaling f a = true) : domain f a = false := by
  rw [domain,h,Bool.not_true,Bool.and_false]

/-- Elision returns the original bits. No arithmetic reply can return
    those bits on a signaling input, for any of the four identities. -/
theorem no_elision (op : Neutral) (h : signaling f a = true) :
    ¬ Produced f (result f a op) a := by
  obtain ⟨nan,small⟩ := Bool.and_eq_true_iff.mp h
  have head : f.infinity < f.mag a := of_decide_eq_true nan
  have invalid (k b : Nat) (lo : k < 21) : f.binary k a b = f.nan := by
    unfold FP.binary
    dsimp only
    rw [ite_eq_right (Nat.not_le_of_lt lo),ite_eq_left (Or.inl head)]
  have eq : result f a op = f.nan := by
    cases op <;> apply invalid <;> decide
  rw [eq,Produced.quiet]
  exact fun q => Nat.not_le_of_lt (of_decide_eq_true small) q.2

theorem required (small : a < 2^f.width) (ok : Produced f (result f a op) a) :
    domain f a = true := by
  cases h : signaling f a with
  | true => exact False.elim (no_elision op h ok)
  | false => rw [domain,h,decide_eq_true small]; rfl

end Neutral

namespace GroundVector

def unordered (f : FP) (a b : Nat) := decide (f.infinity < f.mag a ∨ f.infinity < f.mag b)

def tie (f : FP) (a b : Nat) :=
  unordered f a b || (f.mag a == 0 && f.mag b == 0)

-- MIN/MAX are selectors, including when source two is a signaling NaN.
def extremum (f : FP) (maximum : Bool) (a b : Nat) : Nat :=
  if tie f a b then b else if f.predicate (if maximum then 25 else 23) a b then a else b

theorem second (maximum : Bool) (h : tie f a b = true) : extremum f maximum a b = b :=
  ite_eq_left h

theorem orderMatters (maximum : Bool) (h : tie f a b = true) (ne : a ≠ b) :
    extremum f maximum a b ≠ extremum f maximum b a := by
  have flip : tie f b a = true := by
    rcases Bool.or_eq_true_iff.mp h with nan | zeros
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (Or.symm (of_decide_eq_true nan))))
    · exact Bool.or_eq_true_iff.mpr (.inr (by rw [Bool.and_comm]; exact zeros))
  rw [second maximum h,second maximum flip]
  exact Ne.symm ne

theorem zero_order (f : FP) (maximum : Bool) :
    extremum f maximum 0 f.signBit = f.signBit ∧ extremum f maximum f.signBit 0 = 0 := by
  constructor <;> apply second <;> cases f <;> decide

theorem nan_order (f : FP) (maximum : Bool) (h : f.infinity < f.mag a) (ne : a ≠ b) :
    extremum f maximum a b ≠ extremum f maximum b a :=
  orderMatters maximum (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (.inl h)))) ne

end GroundVector

structure Lane where
  value : Nat
  status : Nat := 0

namespace SSE
open GroundVector

def denormal (f : FP) (x : Nat) := 0 < f.mag x && f.mag x < f.hidden

def invalidInt (f : FP) (w a : Nat) : Bool :=
  let n := f.units (f.mag a) / f.scale
  f.infinity ≤ f.mag a ||
    (if f.negative a then decide (2^(w-1) < n) else decide (2^(w-1) ≤ n))

def toInt (f : FP) (w a : Nat) :=
  if invalidInt f w a then 2^(w-1) else f.toInt w true a

theorem indefinite (w : Nat) (h : f.infinity ≤ f.mag a) : toInt f w a = 2^(w-1) :=
  ite_eq_left (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true h)))

theorem cvtt_invalid (w : Nat) (h : signaling f a = true) :
    toInt f w a = 2^(w-1) ∧ toInt f w f.infinity = 2^(w-1) := by
  constructor
  · exact indefinite w (Nat.le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1))
  · apply indefinite; cases f <;> decide

def trunc (f : FP) (w a : Nat) : Lane :=
  ⟨toInt f w a,if invalidInt f w a then 1 else if f.units (f.mag a)%f.scale != 0 then 32 else 0⟩

def fromInt (f : FP) (x : Int) : Lane :=
  let z := f.fromInt x
  ⟨z,if f.units (f.mag z) == x.natAbs*f.scale then 0 else 32⟩

-- Compare the exact magnitude n/d in units of the least subnormal to
-- the rounded result. Detect tininess at target precision before the
-- exponent is clamped, including the midpoint below the normal range.
def rounded (f : FP) (z n d : Nat) : Nat :=
  if f.mag z == f.infinity then 40
  else if f.units (f.mag z)*d == n then 0
  else if 4*n < (4*f.hidden-1)*d then 48 else 32

def convert (src dst : FP) (x : Nat) : Lane :=
  let z := src.convert dst x
  let m := src.mag x
  let flags := if src.infinity ≤ m then (signaling src x).toNat
    else 2*(denormal src x).toNat + rounded dst z (src.units m*dst.scale) src.scale
  ⟨z,flags⟩

def arithmetic (f : FP) (op a b : Nat) : Lane := Id.run do
  let z := f.binary op a b
  if unordered f a b then return ⟨z,(signaling f a || signaling f b).toNat⟩
  if z == f.nan then return ⟨z,1⟩
  let x := f.mag a
  let y := f.mag b
  let de := 2*(denormal f a || denormal f b).toNat
  if x == f.infinity || y == f.infinity then return ⟨z,de⟩
  if op == 19 && y == 0 then return ⟨z,4⟩
  let l := f.units x
  let r := f.units y
  let flags := if op == 18 then rounded f z (l*r) f.scale
    else if op == 19 then rounded f z (l*f.scale) r
    else if (f.negative a != f.negative b) == (op == 17) then rounded f z (l+r) 1
    else rounded f z (l-r + (r-l)) 1
  return ⟨z,de+flags⟩

def compareStatus (f : FP) (loud : Bool) (a b : Nat) :=
  if unordered f a b then (loud || signaling f a || signaling f b).toNat
  else 2*(denormal f a || denormal f b).toNat

def minmax (f : FP) (maximum : Bool) (a b : Nat) : Lane :=
  ⟨extremum f maximum a b,compareStatus f true a b⟩

def compareFlags (f : FP) (a b : Nat) : Flags :=
  let u := unordered f a b
  ⟨some (u || f.predicate 23 a b),some u,some false,some (u || f.predicate 21 a b),
    some false,some false⟩

-- VCMPPS has 16 truth tables and two exception behaviors per table.
def compareLane (code a b : Nat) : Lane :=
  let f := FP.f32
  let u := unordered f a b
  let eq := f.predicate 21 a b
  let lt := f.predicate 23 a b
  let le := lt || eq
  let v := match code%16 with
    | 0 => eq | 1 => lt | 2 => le | 3 => u
    | 4 => !eq | 5 => !lt | 6 => !le | 7 => !u
    | 8 => eq || u | 9 => lt || u | 10 => le || u | 11 => false
    | 12 => !eq && !u | 13 => !lt && !u | 14 => !le && !u | _ => true
  let loud := [1,2,5,6].contains (code%8) != (code ≥ 16)
  ⟨if v then 0xffffffff else 0,compareStatus f loud a b⟩

end SSE
end Oath.X64
