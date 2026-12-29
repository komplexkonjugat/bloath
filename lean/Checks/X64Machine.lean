import Oath.X64

namespace Checks.X64Machine
open Oath.X64
set_option backward.match.sparseCases false

def start (code : Bytes) (data : ByteMap := .empty) : State :=
  {pc := 0x1000,mem := data.install 0x1000 code true false true}

def failed (result : Effect State) (expected : Fault) : Bool :=
  match result with
  | .error e => decide (e = expected)
  | .ok _ => false

def aliases :=
  let r := Regs.zero.write GP.rax 64 0xfedcba9876543210
  let a := r.write GP.rax 8 0xff true
  let b := a.write GP.rax 8 0x56
  let c := b.write GP.rax 16 0xcafe
  a.read GP.rax == some 0xfedcba987654ff10 &&
    b.read GP.rax == some 0xfedcba987654ff56 && c.read GP.rax == some 0xfedcba987654cafe &&
    (c.write GP.rax 32 0xbabefeed).read GP.rax == some 0xbabefeed

theorem alias_writes : aliases = true := by decide +kernel

def carry :=
  let (x,f) := Flags.arithmetic false 8 255 0 true
  let (y,g) := f.incDec false 8 127
  let (z,h) := g.incDec true 8 128
  x == 0 && f.zf == some true && f.cf == some true && f.af == some true &&
    y == 128 && g.cf == f.cf && g.ofl == some true && g.condition 0 == some true &&
    z == 127 && h.cf == g.cf && h.ofl == some true && h.sf == some false

theorem flag_chain : carry = true := by decide +kernel

def data := ByteMap.empty.install 0x2000 #[0xfa,1,2,3,4,0xab] true true false

def framed :=
  data.load 0x2001 4 == some 0x04030201 &&
    (data.store 0x2001 4 0x12345678).any fun m =>
      m.load 0x2001 4 == some 0x12345678 && m.load 0x2000 2 == some 0x78fa &&
      m.load 0x2004 2 == some 0xab12

theorem little_endian : framed = true := by decide +kernel

def overflowBranch :=
  -- INC RAX; JO +2; UD2; NOP
  let s := (start #[0x48,0xff,0xc0,0x70,2,0x0f,0x0b,0x90]).put GP.rax (2^63-1)
  (s.run 2).toOption.any fun t =>
    t.pc == 0x1007 && t.regs.read GP.rax == some (2^63) && t.flags.cf.isNone

theorem take_overflow : overflowBranch = true := by decide +kernel

def noFlags :=
  failed (start #[0x11,0xd8]).step .undefinedFlag &&
    failed ((start #[0xc0,0xe0,2,0x70,0]).run 2) .undefinedFlag &&
    failed ((start #[0x0f,0xbc,0xc3,0x89,0xc1]).run 2) .undefinedValue

def noAccess :=
  let m := ByteMap.empty.install 0 #[1,2,3,4] false true false
  let guardPage := m.install 3 #[4] true false false
  failed (start #[0x8b,0x00]).step .read &&
    failed (start #[0x8b,0x00] m).step .read &&
    failed (start #[0x89,0x00] guardPage).step .write &&
    (data.store 0x2003 4 0).isNone && (data.load 0x2003 4).isNone &&
    (guardPage.store 0 4 0).isNone && guardPage.load 3 1 == some 4

def noFetch :=
  let rw := ByteMap.empty.install 0 #[0x90] true true false
  let gap := (rw.install 0 #[0x48,0x89,0xc8] false false true).install 1 #[0x89] true false false
  let wx := rw.install 0 #[0x90] true true true
  (ByteMap.empty.fetch 0).isNone && (rw.fetch 0).isNone && (gap.fetch 0).isNone &&
    (wx.fetch 0).isNone && (wx.store 0 1 1).isNone && failed (start #[0x48]).step .fetch

def exceptions :=
  let s := ((start #[0x48,0xf7,0xfb]).put GP.rax (2^63)).put GP.rdx (2^64-1)
  failed (s.put GP.rbx (2^64-1)).step .divide &&
    failed (start #[0xf7,0xf3]).step .divide && failed (start #[0x0f,0x0b]).step .ud

def badReturn :=
  let entry := (start #[0xc3]).put GP.rsp 0x2000
  let out := {entry.put GP.rsp 0x2008 with pc := 0x1234}
  entry.returned out 0x1234 &&
    Regs.saved.all fun i => !(entry.returned (out.put i 1) 0x1234)

end Checks.X64Machine
