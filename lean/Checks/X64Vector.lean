import Oath.X64

namespace Checks.X64Vector
open Oath.X64
open Oath.BIR.Generic (FP)
set_option backward.match.sparseCases false

def start (code : Bytes) (a b : Nat) : Machine :=
  let mem := (ByteMap.empty.install 0x1000 code true false true).install 0x2000
    (Codec.emit b 32).toArray true true false
  let m : Machine := {core := (State.put {pc := 0x1000,mem} GP.rsi 0x2000)}
  let m := m.put 0 true 256 (7*2^128 + 0x1100000000)
  (m.put 1 true 256 a).put 2 true 256 b

def out (s : Machine) (reply : Option Nat := none) : Option Nat :=
  (s.step reply).map fun t => (t.vec 0).bits

def scalarMoves :=
  let x := 0x2200000000
  let y := 0x7f800123
  let old := 7*2^128
  out (start #[0xf3,0x0f,0x10,0xc2] x y) == some (old+0x1100000000+y) &&
  out (start #[0xc5,0xf2,0x10,0xc2] x y) == some (x+y) &&
  out (start #[0xf3,0x0f,0x10,6] x y) == some (old+y) &&
  out (start #[0xc5,0xfa,0x10,6] x y) == some y

theorem scalar_merge : scalarMoves = true := by decide +kernel

def arithmeticReplies :=
  -- VADDSS: the upper three lanes come from XMM1, including a signaling
  -- pattern that must not be quieted by the low-lane operation.
  let keep := 0x7f800042*2^32
  let s := start #[0xc5,0xf2,0x58,0xc2] (keep+0x7f800001) 0
  out s == some (keep+0x7fc00000) && out s (some 0xffc00042) == some (keep+0xffc00042) &&
    (out s (some 0x7f800001)).isNone && (out s (some (keep+0x7fc00000))).isNone

theorem quiet_replies : arithmeticReplies = true := by decide +kernel

def scalarExtrema :=
  let neg := 2^63
  let nan := 0x7ff0000000000001
  out (start #[0xc5,0xf3,0x5f,0xc2] (3*2^64) neg) == some (3*2^64+neg) &&
    out (start #[0xc5,0xf3,0x5d,0xc2] 0 nan) == some nan

theorem scalar_order : scalarExtrema = true := by decide +kernel

def wrongOrder :=
  let vmax : Bytes := #[0xc5,0xf0,0x5f,0xc2]
  let vmin : Bytes := #[0xc5,0xf0,0x5d,0xc2]
  let sn := 0x7f800042
  out (start vmax 0 0x80000000) == some 0x80000000 &&
    out (start vmax 0x80000000 0) == some 0 &&
    out (start vmin sn 1) == some 1 && out (start vmin 1 sn) == some sn &&
    (out (start vmax 1 0x7fc00000) (some 0x7fc00001)).isNone

def invalidTrunc :=
  let cvt := fun x => ((start #[0xc5,0xfa,0x2c,0xc2] 0 x).step).bind (·.core.regs.read GP.rax)
  let sn := 0x7f800042
  let inf := FP.f32.infinity
  cvt sn == some 0x80000000 && cvt inf == some 0x80000000 &&
    cvt sn != some (FP.f32.toInt 32 true sn) && cvt inf != some (FP.f32.toInt 32 true inf)

def badElision :=
  let x := 0x7f800042
  !Neutral.domain .f32 x && Neutral.domain .f32 0x7fc00042 &&
    [Neutral.mulOne,.addNegativeZero,.subZero,.divOne].all (fun op =>
      op.result .f32 x == FP.f32.nan && op.result .f32 x != x)

def badControl :=
  let m := start #[0xc5,0xf2,0x58,0xc2] 1 1
  [0x9f80,0x1fc0,0x3f80,0x1f00].all fun csr =>
    (Machine.step {m with mxcsr := csr}).isNone

def badMask :=
  let m := 1 + 0x80000000*2^32
  Lane.maskMatches 4 m #[false,true,false,false] &&
    !Lane.maskMatches 4 m #[true,false,false,false] && !Lane.maskMatches 4 m #[false,true] &&
    (out ((start #[0xc4,0xe3,0x71,0x4a,0xc2,0x30] 1 (2*2^32)).put 3 true 128 m)
      == some (1+2*2^32))

end Checks.X64Vector
