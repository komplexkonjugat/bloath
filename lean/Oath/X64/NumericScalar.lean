import Oath.X64.NumericStream

/- Stack words are zero extended. XMM0 and XMM1 hold the two raw operands;
   the scalar result always goes back through RAX. Only instructions that
   actually compute an FP result can introduce an arithmetic reply. -/
namespace Oath.X64.Structural.Numeric
open Oath.BIR (Loc)
open Oath.BIR.Generic (FP Site Integer Produced)
abbrev Layout := Storage.Layout
set_option backward.match.sparseCases false

def word (l : Layout) (loc : Loc) (w : Nat) : Option Nat := do
  let a ← l.get loc
  guard (a.fmt = .word w ∧ scalar w = true)
  return a.off

def xmm (f : FP) (r off : Nat) (store := false) : Part :=
  .fixed (vex (pp f) (if store then 0x11 else 0x10) ⟨2,r,4⟩ off ⟨0,4,4⟩)

def moveBits (w r gp : Nat) (toXmm : Bool) : Part :=
  modReg (if toXmm then 0x16e else 0x17e) r gp (if w == 64 then [0x66,0x48] else [0x66])

def opcode : Nat → Nat
  | 16 => 0x58 | 17 => 0x5c | 18 => 0x59 | _ => 0x5e

def alu (f : FP) (tag : Nat) : Part := .fixed (vex (pp f) (opcode tag) ⟨3,0,1⟩)

def cmp (f : FP) : Part := .fixed (vex (if f = .f32 then 0xf8 else 0xf9) 0x2e ⟨3,0,1⟩)

-- UCOMIS sets ZF,PF,CF together for unordered operands. Only Ne is
-- true there. SETcc does not disturb the flags needed by SET(N)P.
def predicate (f : FP) (tag : Nat) : Asm :=
  let cc := match tag with
    | 21 => 4 | 22 => 5 | 23 => 2 | 24 => 6 | 25 => 7 | _ => 3
  let ne := tag == 22
  [cmp f,modReg (0x190+cc) 0 0 [],modReg (if ne then 0x19a else 0x19b) 0 1 [],
    modReg (if ne then 0x08 else 0x20) 1 0 [],modReg 0x1b6 0 0 []]

def binary (f : FP) (tag a b : Nat) : Asm :=
  [xmm f 0 a,xmm f 1 b] ++
    if 21 ≤ tag then predicate f tag else [alu f tag,moveBits f.width 0 0 false]

theorem arithmetic_kept {tag : Nat} (range : 16 ≤ tag ∧ tag ≤ 19) (f : FP) (a b : Nat) :
    binary f tag a b = [xmm f 0 a,xmm f 1 b,alu f tag,moveBits f.width 0 0 false] := by
  rw [binary,ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_le_of_lt range.2 (by decide)))]
  rfl

theorem neutral_required (op : Neutral) (sn : signaling f x = true) :
    ¬ Produced f (op.result f x) x := Neutral.no_elision op sn

-- Encode exactly 2^k as a positive float, including 2^64. Comparing to
-- the first excluded positive value avoids rounding INT_MAX to a float.
def threshold (f : FP) (k : Nat) := ((if f = .f32 then 127 else 1023)+k)*f.hidden

theorem threshold_exact (f : FP) (le : k ≤ 64) :
    threshold f k < f.infinity ∧ f.units (threshold f k) = 2^k * f.scale := by
  have pos : 0 < f.hidden := by cases f <;> decide
  let bias := if f = .f32 then 127 else 1023
  have gt : 0 < bias := by cases f <;> decide
  have scale : f.hidden * 2^(bias-1) = f.scale := by cases f <;> decide +kernel
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_left le bias))
    (by cases f <;> decide),?_⟩
  change f.units ((bias+k)*f.hidden) = _
  rw [FP.units,Nat.mul_div_cancel _ pos,ite_eq_right (Nat.ne_of_gt (Nat.add_pos_left gt _)),
    Nat.mul_mod_left,Nat.add_zero,Nat.add_comm bias,Nat.add_sub_assoc gt,Nat.pow_add,
    Nat.mul_left_comm,scale]

-- Saturation in terms of the truncated magnitude. The comparison at
-- the negative limit includes equality; the positive limit is excluded.
def saturate (bits : Nat) (signed neg : Bool) (n : Nat) :=
  let limit := 2^(bits-signed.toNat)
  if neg then
    if signed then
      if limit ≤ n then limit else (2^bits-n)%2^bits
    else 0
  else if limit ≤ n then limit-1 else n

theorem saturation (f : FP) (signed : Bool) (a : Nat) (pos : 0 < bits) :
    f.toInt bits signed a =
      if f.infinity < f.mag a then 0 else
      saturate bits signed (f.negative a)
        (if f.mag a = f.infinity then 2^bits else f.units (f.mag a) / f.scale) := by
  have half : 2^bits/2 = 2^(bits-1) := by
    cases bits with
    | zero => contradiction
    | succ k => rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]; rfl
  have hi : 2^(bits-1) < 2^bits := by
    cases bits with
    | zero => contradiction
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have sub : 2^bits - 2^(bits-1) = 2^(bits-1) := by
    cases bits with
    | zero => contradiction
    | succ k => rw [Nat.pow_succ,Nat.mul_two]; exact Nat.add_sub_cancel _ _
  have upper (n m : Nat) : Nat.min n (m-1) = if m ≤ n then m-1 else n := by
    split
    · next h => exact Nat.min_eq_right (Nat.le_trans (Nat.sub_le ..) h)
    · next h => exact Nat.min_eq_left (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge h))
  by_cases nan : f.infinity < f.mag a
  · simp only [FP.toInt,ite_eq_left nan]
  simp only [FP.toInt,saturate,ite_eq_right nan,half]
  generalize (if f.mag a = f.infinity then 2^bits else f.units (f.mag a) / f.scale) = n
  cases f.negative a with
  | false => cases signed <;> exact upper ..
  | true =>
    cases signed with
    | false => rfl
    | true =>
      simp only [Bool.toNat_true,↓reduceIte]
      split
      · next h =>
        have eq : Nat.min n (2^(bits-1)) = 2^(bits-1) := Nat.min_eq_right h
        rw [eq,sub,Nat.mod_eq_of_lt hi]
      · next h =>
        have eq : Nat.min n (2^(bits-1)) = n := Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))
        rw [eq]

theorem unsigned_split (lo : 2^63 ≤ n) (hi : n < 2^64) :
    n-2^63 < 2^63 ∧ (n-2^63)+2^63 = n := by
  refine ⟨Nat.lt_of_add_lt_add_right (n := 2^63) ?_,Nat.sub_add_cancel lo⟩
  rw [Nat.sub_add_cancel lo]
  exact hi

def compareTo (f : FP) (value : Nat) : Asm := [mov 1 value,moveBits f.width 1 1 true,cmp f]

def cvtt (f : FP) : Part :=
  modReg 0x12c 0 0 [if f = .f32 then 0xf3 else 0xf2,0x48]

-- Both NaN signs go to zero before the overflow branches. Signed
-- destinations clamp at -2^(w-1); unsigned destinations clamp at zero.
-- On [2^63,2^64) subtract 2^63 exactly and restore the integer high bit.
def clamp (k : Site) (f : FP) (t : Integer) : Asm :=
  let done := Label.localAt k 0
  let small := Label.localAt k 1
  let bits := t.bits - t.signed.toNat
  let hi := threshold f bits
  let lo := if t.signed then f.signBit+hi else 0
  let split := if t.bits == 64 && !t.signed then
      compareTo f (threshold f 63) ++ [whenCC 2 small,alu f 17,cvtt f,
        mov 1 (2^63),modReg 0x09 1 0,jump done,.mark small]
    else []
  compareTo f hi ++ [mov 0 0,whenCC 10 done,mov 0 (2^bits-1),whenCC 3 done] ++
    compareTo f lo ++ [mov 0 (if t.signed then 2^bits else 0),whenCC 6 done] ++
    split ++ [cvtt f,.mark done] ++ narrow t.bits

def cvt (f : FP) : Part :=
  modReg 0x12a 0 0 [if f = .f32 then 0xf3 else 0xf2,0x48]

-- For an unsigned high word shift once with a sticky low bit, convert
-- the resulting signed integer and scale by two. This avoids converting
-- u64 via a rounded f64 on the way to f32.
def fromInt (k : Site) (f : FP) (t : Integer) : Asm :=
  if t.signed then extend t.bits 0 ++ [cvt f] else if t.bits < 64 then [cvt f] else
    let small := Label.localAt k 0
    let done := Label.localAt k 1
    [modReg 0x85 0 0,whenCC 9 small,modReg 0x89 0 1,modReg 0x83 4 1 [0x48] 1,
      modReg 0xd1 5 0,modReg 0x09 1 0,cvt f,.fixed (vex (pp f) 0x58 ⟨3,0,0⟩),
      jump done,.mark small,cvt f,.mark done]

def math (f : FP) (tag off : Nat) : Option Asm := do
  if tag = 1 then return [load 0 off,mov 1 (f.signBit-1),modReg 0x21 1 0]
  let op ← match tag with
    | 0 => some (Special.sqrt f)
    | 2 => some (Special.floor f)
    | 3 => some (Special.ceil f)
    | 4 => some (Special.trunc f)
    | _ => none
  return [xmm f 0 off,.fixed op.field,moveBits f.width 0 0 false]

def scalarOp (l : Layout) (k : Site) (dst : Loc) (op : FP.Op) : Option Asm := do
  let d ← word l dst op.width
  let reg := fun r => word l (.reg r)
  let body ← match op with
    | .move f src _ => do pure [load 0 (← word l src f.width)]
    | .bitcast f x => do pure [load 0 (← reg x f.width)]
    | .neg f x => do pure [load 0 (← reg x f.width),mov 1 f.signBit,modReg 0x31 1 0]
    | .binary f tag x y => do
      guard (FP.binaryTag tag)
      pure (binary f tag (← reg x f.width) (← reg y f.width))
    | .math f tag x => do math f tag (← reg x f.width)
    | .fromInt f t x => do
      guard (!(t.signed && t.bits == 1))
      pure ([load 0 (← reg x t.bits)] ++ fromInt k f t ++ [moveBits f.width 0 0 false])
    | .toInt f t x => do
      guard (!(t.signed && t.bits == 1))
      pure ([xmm f 0 (← reg x f.width)] ++ clamp k f t)
    | .convert src to x => do
      guard (src ≠ to)
      pure [xmm src 0 (← reg x src.width),.fixed (vex (pp src) 0x5a ⟨3,0,0⟩),
        moveBits to.width 0 0 false]
  return body ++ [save 0 d]

end Oath.X64.Structural.Numeric
