import Oath.X64.Float

namespace Oath.X64
open Oath.BIR.Generic (FP Produced Quiet Simd)
set_option backward.match.sparseCases false

def laneBits (w x i : Nat) := x/2^(w*i)%2^w

namespace Lane

-- Pack in increasing lane order and union the per-lane sticky flags.
def pack (w : Nat) (atLane : Nat → Lane) : Nat → Lane
  | 0 => ⟨0,0⟩
  | n+1 =>
    let a := pack w atLane n
    let b := atLane n
    ⟨a.value + b.value%2^w * 2^(n*w),Word.bits (· || ·) 6 a.status b.status⟩

def copy (w x : Nat) := x%2^w

theorem bitcast (h : x < 2^w) : copy w x = x := Nat.mod_eq_of_lt h

def logical (op : Mnemonic) (f : FP) (a b : Nat) :=
  match op with
  | .xorps | .xorpd | .pxor =>
    if b = f.signBit then f.negate a else Word.bits (· != ·) f.width a b
  | .andps | .andpd =>
    if b = f.signBit-1 then f.mag a else Word.bits (· && ·) f.width a b
  | _ => Word.bits (· || ·) f.width a b

theorem floatNeg (f : FP) (a : Nat) :
    logical .xorps f a f.signBit = f.negate a ∧ logical .xorpd f a f.signBit = f.negate a :=
  ⟨ite_eq_left rfl,ite_eq_left rfl⟩

theorem abs (f : FP) (a : Nat) :
    logical .andps f a (f.signBit-1) = f.mag a ∧ logical .andpd f a (f.signBit-1) = f.mag a :=
  ⟨ite_eq_left rfl,ite_eq_left rfl⟩

-- BLENDVPS tests the sign bit, not whether the entire lane is nonzero.
def select (a b mask : Nat) := if FP.f32.negative mask then b else a

theorem select_exact (a b mask : Nat) (ok : FP.f32.negative mask = take) :
    select a b mask = if take then b else a := by rw [select,ok]

-- A source Boolean mask must agree at every position with the hardware
-- selection, including its length. A low bit alone cannot select source two.
def maskMatches (count bits : Nat) (expected : Array Bool) : Bool :=
  expected.size == count && (List.range count).all fun i =>
    decide (expected[i]? = some (FP.f32.negative (laneBits 32 bits i)))

theorem select_mask {expected : Array Bool} (ok : maskMatches count bits expected = true)
    (pos : i < count) (a b : Nat) :
    ∃ take, expected[i]? = some take ∧
      select a b (laneBits 32 bits i) = if take then b else a := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr pos)
  exact ⟨_,of_decide_eq_true hit,select_exact _ _ _ rfl⟩

theorem singleton (f : FP) (x y r : Nat) :
    Simd.reduceAdd f [x] = some x ∧
      ((Simd.mk f 1).Choice (.reduceAdd r) (.word x) (.word y) ↔ x = y) := by
  refine ⟨rfl,?_⟩
  rw [Simd.Choice.reduce]
  exact ⟨fun h => h.elim id fun no => False.elim ((by decide : ¬2 ≤ 1) no.1),Or.inl⟩

-- Each shuffle, permute and horizontal add stays within a 128-bit half.
def group (i : Nat) := i/4*4
def control (imm i : Nat) := laneBits 2 imm (i%4)

def shuffle (x y imm i : Nat) : Lane :=
  ⟨laneBits 32 (if i%4 < 2 then x else y) (group i + control imm i),0⟩

def permute (x ctl : Nat) (immediate : Bool) (i : Nat) : Lane :=
  let k := if immediate then control ctl i else laneBits 32 ctl i % 4
  ⟨laneBits 32 x (group i+k),0⟩

def horizontal (x y i : Nat) : Lane :=
  let v := if i%4 < 2 then x else y
  let k := group i + i%2*2
  SSE.arithmetic .f32 16 (laneBits 32 v k) (laneBits 32 v (k+1))

end Lane

/-- Only arithmetic and floating format conversions create a production.
    In a scalar result the retained lanes are outside the reply. -/
structure Production where
  base : Machine
  dest : GP
  vex : Bool
  width : Nat
  format : FP
  scalar : Bool
  keep : Nat
  result : Nat

namespace Production

def active (p : Production) := if p.scalar then p.format.width else p.width
def usual (p : Production) := p.result%2^p.active

def Allowed (p : Production) (bits : Nat) : Prop :=
  bits < 2^p.active ∧ ∀ i, i < p.active / p.format.width →
    Produced p.format (laneBits p.format.width p.usual i) (laneBits p.format.width bits i)

def permits (p : Production) (bits : Nat) : Bool :=
  let f := p.format
  bits < 2^p.active && (List.range (p.active / f.width)).all fun i =>
    let a := laneBits f.width p.usual i
    let b := laneBits f.width bits i
    decide (a = b ∨ (a = f.nan ∧ b < 2^f.width ∧ f.nan ≤ f.mag b))

theorem permits_iff {p : Production} : p.permits y = true ↔ p.Allowed y := by
  simp only [permits,Bool.and_eq_true_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  rfl

theorem usual_allowed (p : Production) : p.Allowed p.usual :=
  ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)),fun _ _ => .inl rfl⟩

theorem quiet {p : Production} (h : p.Allowed y) (pos : i < p.active / p.format.width)
    (nan : laneBits p.format.width p.usual i = p.format.nan) :
    Quiet p.format (laneBits p.format.width y i) := by
  have choice := h.2 i pos
  rw [nan,Produced.quiet] at choice
  exact choice

theorem unchanged {p : Production} (h : p.Allowed y) (pos : i < p.active / p.format.width)
    (other : laneBits p.format.width p.usual i ≠ p.format.nan) :
    laneBits p.format.width y i = laneBits p.format.width p.usual i :=
  ((h.2 i pos).exact other).symm

theorem scalar_iff {p : Production} (scalar : p.scalar = true) :
    p.Allowed y ↔ Produced p.format p.usual y := by
  have active : p.active = p.format.width := ite_eq_left scalar
  have pos : 0 < p.format.width := by cases p.format <;> decide
  have first (v : Nat) (h : v < 2^p.format.width) : laneBits p.format.width v 0 = v := by
    rw [laneBits,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt h]
  have bound : p.usual < 2^p.format.width := by rw [← active]; exact p.usual_allowed.1
  rw [Allowed,active,Nat.div_self pos]
  constructor
  · intro h
    have choice := h.2 0 Nat.zero_lt_one
    rw [first _ bound,first _ h.1] at choice
    exact choice
  · intro h
    have small : y < 2^p.format.width := h.elim (fun eq => eq ▸ bound) fun q => q.2.1
    refine ⟨small,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),first _ bound,first _ small]
    exact h

def commit (p : Production) (bits : Nat) : Machine :=
  p.base.put p.dest p.vex p.width (if p.scalar then Ymm.merge p.format.width p.keep bits else bits)

theorem scalar_commit {p : Production} (scalar : p.scalar = true) (h : p.Allowed y) :
    let low := ((p.commit y).vec p.dest).low.val
    low%2^p.format.width = y ∧ low/2^p.format.width = p.keep%2^128/2^p.format.width := by
  have small := h.1
  rw [active,ite_eq_left scalar] at small
  simp only [commit,scalar,ite_true,Machine.put_same]
  have size : p.format.width = 32 ∨ p.format.width = 64 := by cases p.format <;> decide
  have parts := Ymm.scalar_parts (p.base.vec p.dest) p.vex p.keep y size
  rw [Nat.mod_eq_of_lt small] at parts
  exact parts

end Production

inductive Plan where
  | exact (out : Machine)
  | produce (p : Production)

end Oath.X64
