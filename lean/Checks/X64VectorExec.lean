import Checks.Support
import Checks.X64Vector

namespace Checks.X64VectorExec
open Oath.X64 Checks.X64Vector

private def pack (xs : List Nat) := xs.foldr (fun x rest => x+2^32*rest) 0

private def lanes : Bool :=
  let a := pack [1,2,3,4,5,6,7,8]
  let b := pack [9,10,11,12,13,14,15,16]
  let pair := fun code => out (start code a b)
  pair #[0xc5,0xf4,0x58,0xc2] == some (pack [10,12,14,16,18,20,22,24]) &&
  pair #[0xc5,0xf7,0x7c,0xc2] == some (pack [3,7,19,23,11,15,27,31]) &&
  pair #[0xc5,0xf4,0xc6,0xc2,0x1b] == some (pack [4,3,10,9,8,7,14,13]) &&
  pair #[0xc4,0xe3,0x7d,4,0xc2,0xb1] == some (pack [10,9,12,11,14,13,16,15]) &&
  pair #[0xc4,0xe2,0x75,0x0c,0xc2] == some (pack [2,3,4,1,6,7,8,5]) &&
  pair #[0xc4,0xe3,0x7d,0x19,0xd0,1] == some (pack [13,14,15,16]) &&
  pair #[0xc4,0xe2,0x7d,0x18,0xc2] == some (pack (List.replicate 8 9))

private def payloads : Bool :=
  -- Only lanes 0 and 2 can change. A later VMOVD must observe the
  -- actual selected payload, without making another arithmetic choice.
  let s := start #[0xc5,0xf0,0x58,0xc2,0xc5,0xf9,0x7e,0xc0]
    (pack [0x7f800123,1,0x7fc00000,3]) 0
  let reply := pack [0xffc00042,1,0x7fc00017,3]
  out s (some reply) == some reply && (out s (some (reply+2^32))).isNone &&
    (s.drive [some reply,none]).any fun t =>
      t.core.regs.read GP.rax == some 0xffc00042 && t.mxcsr == 0x1f83

private def transport : Bool :=
  let x := 0xff800042
  let copy := start #[0xc5,0xf2,0x10,0xc2] 0 x
  out copy == some x && (out copy (some 0xffc00042)).isNone &&
  out (start #[0xc5,0xf0,0x57,0xc2] x 0x80000000) == some 0x7f800042 &&
  out (start #[0xc5,0xf0,0x54,0xc2] x 0x7fffffff) == some 0x7f800042 &&
  out (start #[0xc5,0xf0,0xc2,0xc2,0] (pack [x,0,1,2]) (pack [x,0x80000000,2,2])) ==
    some (pack [0,0xffffffff,0,0xffffffff]) &&
  ((start #[0xc5,0xf8,0x2e,0xc2] 0 x).step).any fun t =>
    t.core.flags.cf == some true && t.core.flags.pf == some true && t.core.flags.zf == some true

private def memory : Bool :=
  let v := pack [1,2,3,4,5,6,7,8]
  let store := start #[0xc5,0xfc,0x11,0x16,0xc5,0xfe,0x6f,6] 0 v
  let empty := store.put 2 true 256 0
  let hole := store.core.mem.install 0x201f #[1] true false false
  let denied := {empty with core := {empty.core with mem := hole}}
  let aligned := start #[0xc5,0xf8,0x28,6] 0 v
  let odd := {aligned with core := aligned.core.put GP.rsi 0x2001}
  (empty.drive [none,none]).any (fun t => (t.vec 0).bits == 0 && t.core.mem.load 0x2018 8 == some 0) &&
    out aligned == some (v%2^128) && odd.step.isNone && denied.step.isNone &&
    (denied.core.mem.load 0x2000 8 == some (v%2^64))

private def environment : Bool :=
  -- Halfway rounds to even. Underflow, overflow and division by zero
  -- set sticky bits; the rounding mode and masks remain unchanged.
  let one := 0x3f800000
  let halfUlp := 0x33800000
  let add : Bytes := #[0xc5,0xf2,0x58,0xc2]
  let mul : Bytes := #[0xc5,0xf2,0x59,0xc2]
  let div : Bytes := #[0xc5,0xf2,0x5e,0xc2]
  let result := fun code a b => ((start code a b).step).map (fun t => ((t.vec 0).bits,t.mxcsr))
  result add one halfUlp == some (one,0x1fa0) &&
  result add (one+1) halfUlp == some (one+2,0x1fa0) &&
  result mul 1 0x3f000000 == some (0,0x1fb2) &&
  result mul 0x7f7fffff 0x40000000 == some (0x7f800000,0x1fa8) &&
  result div one 0 == some (0x7f800000,0x1f84) &&
  result #[0xc5,0xf2,0x58,6] (3*2^32+one) one == some (3*2^32+0x40000000,0x1f80) &&
  result #[0xc5,0xf3,0x58,0xc2] 1 1 == some (2,0x1f82)

private def conversions : Bool :=
  let cvt := fun x => ((start #[0xc4,0xe1,0xfb,0x2c,0xc2] 0 x).step).bind (·.core.regs.read GP.rax)
  let si := start #[0xc4,0xe1,0xf2,0x2a,0xc3] 0 0
  cvt 0xfff0000000000000 == some (2^63) && cvt 0x43e0000000000000 == some (2^63) &&
  cvt 0xfff8000000000034 == some (2^63) && cvt 0xc00c000000000000 == some (2^64-3) &&
  out {si with core := si.core.put GP.rbx (2^64-1)} == some 0xbf800000 &&
  out (start #[0xc5,0xf3,0x5a,0xc2] 0 0x3ff0000000000000) == some 0x3f800000

private def zeros : Bool :=
  let x := 5*2^128 + 7
  let zero := fun code => ((start code x x).step).map (fun t => (t.vec 1).bits)
  zero #[0xc5,0xf8,0x77] == some 7 && zero #[0xc5,0xfc,0x77] == some 0

def tests : IO Unit := do
  require "x86-64: scalar merge and clears" (scalarMoves && zeros)
  require "x86-64: memory permissions and alignment" memory
  require "x86-64: RNE, subnormals, MXCSR and invalid modes" (environment && badControl)
  require "x86-64: signed conversions and integer indefinite" (conversions && invalidTrunc)
  require "x86-64: scalar and packed min/max order" (scalarExtrema && wrongOrder)
  require "x86-64: NaN replies and signaling inputs" (payloads && arithmeticReplies && badElision)
  require "x86-64: bit transport, masks and 128-bit groups" (transport && badMask && lanes)
  IO.println "Checked x86-64 SSE and AVX lanes, NaN choices, MXCSR, conversions and refusals"

end Checks.X64VectorExec
