import Oath.X64.StorageCert
import Oath.BIR.Generic.Wide

/- The existing decoder covers the ordinary scalar and packed instructions.
   MINSD/MAXSD already have a separate Machine.issue path. Keep that path
   and add only the fixed-register square root and rounding forms used
   here. All three groups use the same lossless field codec. -/
namespace Oath.X64.Structural.Numeric
open Oath.BIR.Generic (FP Produced)
set_option backward.match.sparseCases false

def vex (bits op : Nat) (m : Bits) (disp := 0) (sib : Bits := ⟨0,0,0⟩) : Fields :=
  ⟨⟨[],0xc5,bits,op⟩,m,sib,disp,0⟩

def pp : FP → Nat | .f32 => 0xfa | .f64 => 0xfb

inductive Special where
  | sqrt (f : FP)
  | floor (f : FP)
  | ceil (f : FP)
  | trunc (f : FP)
  | extremum (maximum : Bool)
  deriving DecidableEq

def roundField (f : FP) (mode : Nat) : Fields :=
  -- Immediate bit 3 suppresses the precision exception. The rounding
  -- direction comes from bits 0..1, independently of MXCSR.RC.
  ⟨⟨[],0xc4,0x79e3,if f = .f32 then 0x0a else 0x0b⟩,⟨3,0,0⟩,⟨0,0,0⟩,0,8+mode⟩

def Special.field : Special → Fields
  | .sqrt f => vex (pp f) 0x51 ⟨3,0,0⟩
  | .floor f => roundField f 1
  | .ceil f => roundField f 2
  | .trunc f => roundField f 3
  | .extremum hi => vex 0xfb (if hi then 0x5f else 0x5d) ⟨3,0,1⟩

def Special.bytes (op : Special) := Fields.codec.write op.field

def special (f : Fields) : Option Special :=
  let codes := [FP.f32,.f64].flatMap fun t =>
    [Special.sqrt t,.floor t,.ceil t,.trunc t]
  (codes ++ [Special.extremum false,.extremum true]).find? fun op =>
    decide (Fields.codec.write f = op.bytes)

theorem special_exact (ok : special f = some op) : Fields.codec.write f = op.bytes := by
  have hit := List.find?_some ok
  exact of_decide_eq_true hit

theorem special_roundtrip (op : Special) :
    Fields.codec.valid op.field ∧ special op.field = some op ∧
      op.field.interpret = none ∧ 1 ≤ op.bytes.length ∧ op.bytes.length ≤ 15 := by
  have valid : Fields.codec.read op.bytes = some (op.field,[]) := by
    cases op <;> rename_i f <;> cases f <;> rfl
  refine ⟨(Fields.codec.exactBytes valid).1,?_⟩
  cases op <;> rename_i f <;> cases f <;> exact ⟨rfl,rfl,by decide +kernel⟩

def readSpecial (xs : Octets) : Option Special := do
  special (← Fields.codec.read xs).1

theorem read_special (op : Special) (rest : Octets) :
    readSpecial (op.bytes ++ rest) = some op := by
  obtain ⟨valid,eq,_⟩ := special_roundtrip op
  rw [readSpecial,Special.bytes,Fields.codec.roundTrip _ valid]
  exact eq

-- A square root is exact iff squaring the result in least-subnormal
-- units recovers the radicand. A negative zero is a valid operand.
def status (f : FP) (tag x z : Nat) : Nat :=
  let a := f.mag x
  if a > f.infinity then (signaling f x).toNat
  else if tag != 0 then 0
  else if f.negative x && a != 0 then 1
  else if a == f.infinity then 0
  else
    let b := f.units (f.mag z)
    2*(SSE.denormal f x).toNat + 32*(b*b != f.units a*f.scale).toNat

def unary (m : Machine) (f : FP) (tag : Nat) : Production :=
  let keep := (m.vec 0).low.val
  let x := keep % 2^f.width
  let z := f.math tag x
  ⟨m.raise (status f tag x z),0,true,128,f,true,keep,z⟩

theorem unary_choices (m : Machine) (f : FP) (tag : Nat) :
    (unary m f tag).Allowed y ↔ Produced f (f.math tag ((m.vec 0).low.val % 2^f.width)) y := by
  rw [Production.scalar_iff (p := unary m f tag) rfl]
  change Produced f (f.math tag _ % 2^f.width) y ↔ _
  rw [Nat.mod_eq_of_lt (FP.math_lt ..)]

def Special.exec (s : Machine) (op : Special) : Effect Plan := do
  let pc := s.core.pc + op.bytes.length
  if pc ≥ 2^64 then throw .address
  let m := {s with core := {s.core with pc}}
  match op with
  | .sqrt f => return .produce (unary m f 0)
  | .floor f => return .produce (unary m f 2)
  | .ceil f => return .produce (unary m f 3)
  | .trunc f => return .produce (unary m f 4)
  | .extremum _ => throw .unsupported -- already handled by Machine.issue

def issue (m : Machine) : Effect Plan :=
  match m.issue with
  | .error .fetch =>
    match readSpecial (m.core.mem.window m.core.pc 15) with
    | some op => op.exec m
    | none => .error .fetch
  | result => result

def Step (m y : Machine) := ∃ p, issue m = .ok p ∧ p.Next y

theorem ordinary (h : Machine.Step m y) : Step m y := by
  obtain ⟨p,ok,next⟩ := h
  exact ⟨p,by rw [issue,ok],next⟩

theorem issued (ok : issue m = .ok p) : Ground.must Step m p.Next := by
  refine ⟨⟨_,_,ok,p.usual_next⟩,?_⟩
  rintro y ⟨q,eq,h⟩
  cases Except.ok.inj (eq.symm.trans ok)
  exact h

theorem controls (h : Step m y) : MXCSR.valid m.mxcsr = true := by
  obtain ⟨_,ok,_⟩ := h
  cases good : MXCSR.valid m.mxcsr with
  | true => rfl
  | false => rw [issue,Machine.issue,good] at ok; contradiction

end Oath.X64.Structural.Numeric
