import Checks.Support
import Checks.X64Machine

/- Machine-code fixtures run in the compiled suite without access to an
   assembler, executable memory or a particular host instruction set. -/
namespace Checks.X64Exec
open Oath.X64 Checks.X64Machine

-- Encoded instruction, input RAX, RBX, RCX and expected RAX.
private def rows : List (Bytes × Nat × Nat × Nat × Nat) :=
  [ (#[0x86,0xe0],0x1234,0,0,0x3412),                         -- xchg al,ah
    (#[0x48,0x63,0xc3],0,0x80000000,0,0xffffffff80000000),     -- movsxd
    (#[0x48,0x6b,0xc3,0x9f],0,2,0,2^64-194),                  -- imul imm8
    (#[0xf6,0xf3],0xaa0011,5,0,0xaa0203),                     -- div bl
    (#[0x48,0x0f,0xc8],0x1234,0,0,0x3412000000000000),        -- bswap
    (#[0x48,0x0f,0xa5,0xd8],1,2^63,1,3),                     -- shld
    (#[0x48,0x0f,0xad,0xd8],2,1,65,2^63+1),                  -- shrd
    (#[0xf3,0x48,0x0f,0xbc,0xc3],0,0,0,64),                  -- tzcnt
    (#[0xf3,0x48,0x0f,0xbd,0xc3],0,8,0,60),                  -- lzcnt
    (#[0xf3,0x48,0x0f,0xb8,0xc3],0,0x8000000000000007,0,4),  -- popcnt
    (#[0xc4,0xe2,0x78,0xf3,0xdb],2^64-1,12,0,4),             -- blsi eax
    (#[0xc4,0xe2,0xf8,0xf3,0xcb],0,12,0,8),                  -- blsr
    (#[0xc4,0xe2,0xf8,0xf3,0xd3],0,12,0,7),                  -- blsmsk
    (#[0xc4,0xe2,0xe0,0xf2,0xc1],0,0xf0,0x55,5),             -- andn
    (#[0xc4,0xe2,0xf0,0xf7,0xc3],0,0xfabc,0x0804,0xab),      -- bextr
    (#[0xc4,0xe2,0xf0,0xf5,0xc3],0,0xabc,8,0xbc),            -- bzhi
    (#[0xc4,0xe2,0xf1,0xf7,0xc3],0,7,65,14),                 -- shlx
    (#[0xc4,0xe2,0xf3,0xf7,0xc3],0,2^63,63,1),               -- shrx
    (#[0xc4,0xe2,0xf2,0xf7,0xc3],0,2^63,63,2^64-1),          -- sarx
    (#[0xc4,0xe2,0xe2,0xf5,0xc1],0,0x44,0x55,10),            -- pext
    (#[0xc4,0xe2,0xe3,0xf5,0xc1],0,10,0x55,0x44),            -- pdep
    (#[0xc4,0xe3,0xfb,0xf0,0xc3,0x21],0,2^33,0,1) ]          -- rorx

private def pairs : Bool :=
  let a := ((start #[0x48,0xf7,0xfb]).put GP.rax (2^64-13)).put GP.rdx (2^64-1)
  let b := ((start #[0xc4,0xe2,0xe3,0xf6,0xc1]).put GP.rdx (2^64-1)).put GP.rcx 2
  let c := (start #[0x0f,0x44,0xc3]).put GP.rax (2^64-1)
  ((a.put GP.rbx 4).step.toOption.any fun t =>
    t.regs.read GP.rax == some (2^64-3) && t.regs.read GP.rdx == some (2^64-1) && t.flags.cf.isNone) &&
  (b.step.toOption.any fun t =>
    t.regs.read GP.rax == some 1 && t.regs.read GP.rbx == some (2^64-2)) &&
  (State.step {c with flags := {zf := some false}}).toOption.any fun t =>
    t.regs.read GP.rax == some 0xffffffff

private def bitString : Bool :=
  -- BTC [RSI],RBX with RBX=-1; SETC AL. The selected bit is at RSI-1.
  let m := ByteMap.empty.install 0x2000 #[1,2,3,4,5,6,7,0x83,0x55] true true false
  let s := ((start #[0x48,0x0f,0xbb,0x1e,0x0f,0x92,0xc0] m).put GP.rsi 0x2008).put GP.rbx (2^64-1)
  (s.run 2).toOption.any fun t => t.regs.read GP.rax == some 1 &&
    t.mem.load 0x2000 8 == some 0x0307060504030201 && t.mem.load 0x2008 1 == some 0x55

private def updateByte (count expected : Nat) : Bool :=
  -- SHL AL,CL; OR [RSI],AL with guards on both sides.
  let s := (start #[0xd2,0xe0,8,6] data).put GP.rsi 0x2001
  let t := (s.put GP.rax 3).put GP.rcx count
  (t.run 2).toOption.any fun out =>
    out.mem.load 0x2000 4 == some (0x030200fa + 256*expected) &&
    out.flags.cf == some false && out.flags.ofl == some false && out.flags.af.isNone

private def frame : Bool :=
  -- CALL over UD2; PUSH RBP; MOV RBP,RSP; LEAVE; RET
  let m := ByteMap.empty.install 0x3000 (Array.replicate 16 0) true true false
  let s := (start #[0xe8,2,0,0,0,0x0f,0x0b,0x55,0x48,0x89,0xe5,0xc9,0xc3] m).put GP.rsp 0x3010
  (s.put GP.rbp 0xabc).step.toOption.any fun entry =>
    entry.pc == 0x1007 && entry.mem.load 0x3008 8 == some 0x1005 &&
      (entry.run 4).toOption.any (fun out => entry.returned out 0x1005)

def tests : IO Unit := do
  require "x86-64: register aliases, flags, endian order and JO" (aliases && carry && framed && overflowBranch)
  for (code,a,b,c,expected) in rows do
    let s := (((start code).put GP.rax a).put GP.rbx b).put GP.rcx c
    require s!"x86-64: {code}" (s.step.toOption.any (fun t =>
      t.pc == s.pc+code.size && t.regs.read GP.rax == some expected))
  require "x86-64: IDIV, MULX and untaken CMOV" pairs
  require "x86-64: negative bit offset and carry" bitString
  for (count,v) in [(0,3),(1,7),(7,129),(8,1),(9,1),(31,1),(32,3),(33,7)] do
    require s!"x86-64: byte update at count {count}" (updateByte count v)
  require "x86-64: call frame and return" frame
  require "x86-64: undefined inputs and traps" (noFlags && exceptions)
  require "x86-64: access and return refusals" (noAccess && noFetch && badReturn)
  IO.println s!"Checked {rows.length} x86-64 integer cases, register pairs, bit strings, byte updates, frames and refusals"

end Checks.X64Exec
