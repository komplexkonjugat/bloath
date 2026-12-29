import Checks.X64Structural
import Oath.X64.NumericCert

namespace Checks.X64Numeric
open Oath.X64 Oath.X64.Structural
open Oath.BIR.Generic (FP Simd)
open Checks.X64Structural (base)
set_option backward.match.sparseCases false

def host (p : Numeric.Plan) (t : Numeric.Binary) (args : List Nat) : Host :=
  let sig := (p.signatures.lookup p.program.entry).getD ⟨[],none⟩
  let h := X64Structural.host t.toText []
  let start := (sig.params.zip args).foldl (fun (m : Machine) (a,n) =>
    match a.channel with
    | .integer r => {m with core := m.core.put r n}
    | .vector _ r => m.put r true 128 n
    | .stack i =>
      let mem := m.core.mem.install (X64Structural.sp+8+8*i) (Codec.emit n 8).toArray true true false
      {m with core := {m.core with mem}}) h.start
  {h with start,args}

def sn := 0x7f800042
def quiet := 0xffc00042

def elided :=
  [Neutral.mulOne,.addNegativeZero,.subZero,.divOne].all fun op =>
    !Numeric.allowed .f32 (op.result .f32 sn) sn &&
      Numeric.allowed .f32 (op.result .f32 sn) quiet

def exact :=
  let stable := [FP.Op.move .f32 (.reg 2) false,.bitcast .f32 2,.neg .f32 2,.math .f32 1 2]
  stable.all (fun op => !Numeric.choices op FP.f32.nan quiet && !Numeric.choices op sn quiet) &&
    Simd.select [1,0] [sn,0] [0,0x80000000] == [sn,0x80000000] &&
    Simd.reduceAdd .f32 [sn] == some sn && !Numeric.paired .f32 [FP.f32.nan,1] [quiet,0]

def reversed :=
  [true,false].all fun hi =>
    let op := GroundVector.extremum .f32 hi
    op 0 0x80000000 == 0x80000000 && op 0x80000000 0 == 0 &&
      op sn 1 == 1 && op 1 sn == sn

-- In binary32, (2^24 + 1) - 2^24 rounds to zero. Evaluating the
-- last two lanes first yields one. Adding an initial zero also changes
-- the sign of a reduction of two negative zeros.
def reassociated :=
  let plus := FP.f32.binary 16
  let a := 0x4b800000
  let b := 0x3f800000
  let c := 0xcb800000
  let neg := FP.f32.signBit
  Simd.reduceAdd .f32 [a,b,c] == some 0 && plus a (plus b c) == b &&
    Simd.reduceAdd .f32 [neg,neg] == some neg && plus (plus 0 neg) neg == 0

def invalidClamp :=
  let f := FP.f64
  let inf := f.infinity
  let unsigned := FP.Op.toInt f ⟨64,false⟩ 0
  !Numeric.choices unsigned (f.toInt 64 false inf) (SSE.toInt f 64 inf) &&
    !Numeric.choices unsigned (f.toInt 64 false (inf+1)) (SSE.toInt f 64 (inf+1)) &&
    !Numeric.choices (.toInt f ⟨8,true⟩ 0) (f.toInt 8 true inf) 128 &&
    f.toInt 64 false (Numeric.threshold f 64 - 1) == 2^64-2048 &&
    f.toInt 64 false (Numeric.threshold f 64) == 2^64-1

-- Each substitution has the same length and still decodes. Compare
-- against the original symbolic instruction as well as the byte stream.
def changed (orig alt : Asm) :=
  (Numeric.assemble base orig).any fun a =>
    (Numeric.assemble base alt).any fun b =>
      a.listing.expected == b.listing.expected &&
      !Numeric.reads a.listing.symbols base orig b.pieces && decide (a.listing.bytes ≠ b.listing.bytes)

def scalarMutation :=
  changed [Numeric.alu .f32 18] [Numeric.alu .f32 19] &&
    changed [.fixed (Numeric.Special.ceil .f64).field] [.fixed (Numeric.Special.floor .f64).field]

def vectorMutation :=
  changed [.fixed (Numeric.vex 0xfc 0x59 ⟨3,0,1⟩)] [.fixed (Numeric.vex 0xfc 0x58 ⟨3,0,1⟩)] &&
    changed [.fixed (Numeric.Special.extremum true).field] [.fixed (Numeric.Special.extremum false).field]

theorem replies :
    Numeric.choices (.binary .f32 16 1 2) FP.f32.nan quiet = true ∧
    Numeric.paired .f32 [FP.f32.nan,0,FP.f32.nan] [quiet,0,0x7fc00007] = true ∧
    Numeric.paired .f32 [FP.f32.nan,0] [sn,0] = false := by decide +kernel

theorem forms :
    (Numeric.Special.sqrt .f32).bytes = [0xc5,0xfa,0x51,0xc0] ∧
    (Numeric.Special.trunc .f64).bytes = [0xc4,0xe3,0x79,0x0b,0xc0,11] ∧
    (Numeric.Special.extremum false).bytes = [0xc5,0xfb,0x5d,0xc1] ∧
    (Numeric.reduction .f64 0 128 1).length = 3 ∧
    (Numeric.laneOp ⟨.f32,8⟩ 18 0 32 64).length = 4 ∧
    (Numeric.laneOp ⟨.f64,4⟩ 18 0 32 64).length = 20 := by decide +kernel

end Checks.X64Numeric
