import Oath.X64

namespace Checks.X64ABI
open Oath.X64
set_option backward.match.sparseCases false

-- A small mapped stack with a readable return slot. The optional gap
-- removes just the second descending page from the probe fixture.
def slots : TrapSlots := ⟨⟨0x2000,0x6b0⟩,0x488,0x434,0x430⟩

def memory (hole : Bool) : ByteMap :=
  let m : ByteMap := ⟨fun p =>
    if hole && 0x7000 ≤ p && p < 0x8000 then none
    else if (0x2000 ≤ p && p < 0x26b0) || (0x5000 ≤ p && p < 0x9008) then
      some ⟨0,true,true,false⟩ else none⟩
  m.install 0x9008 #[0x34,0x12,0,0,0,0,0,0] true true false

def entry (hole := false) : Machine :=
  let s : State := {pc := 0x1000,mem := memory hole}
  {core := (s.put GP.rsp 0x9008).put GP.rdi 10000001}

def wrapper : Wrapper := ⟨⟨[],8⟩,slots⟩

def exit (s : Machine) (t : TLS) (v : Nat) : Option Machine := do
  let mem ← slots.write s.core.mem t
  let core := (s.core.put GP.rsp 0x9010).put GP.rax v
  return {s with core := {core with pc := 0x1234,mem}}

def seen (t : TLS) (word : Nat) : Option Outcome := do
  let s := entry false
  wrapper.report s (← exit s t word) .rax 64

def registers : Bool :=
  let r := Regs.zero
  let r := ((r.write GP.rdi 64 1).write GP.rsi 64 2).write GP.rdx 64 3
  let r := ((r.write GP.rcx 64 4).write GP.r8 64 5).write GP.r9 64 6
  let s : Machine := ⟨{pc := 0,regs := r.write GP.rax 64 7},
    fun i => ⟨half (8+i.val),half 0⟩,0x1f80⟩
  SysV.integerArgs s == some [1,2,3,4,5,6] &&
    (SysV.vectorArgs s).map Fin.val == [8,9,10,11,12,13,14,15] &&
    (SysV.descriptor s 0 4).any (fun d => d.base == 1 && d.count == 2 && d.stride == 4) &&
    SysV.Result.read s 64 .rax == some 7 && SysV.Result.read s 64 .rdx == some 3 &&
    SysV.Result.read s 32 .xmm0 == some 8

theorem argument_classes : registers = true := by decide +kernel

def slices : Bool :=
  let ok := fun base n => (Slice.mk base n 4).domain ⟨0x5000,0x4000⟩ slots.block
  ok 0 0 && ok 0x1ffc 1 && !ok 0 1 && !ok 1 (2^48) && !ok (2^64-4) 1 &&
    !ok 0x1ffd 1 && !ok 0x4ffd 1 && !ok 0x6000 1

theorem slice_limits : slices = true := by decide +kernel

def clean : Bool :=
  let outer := 0x1010
  let c : Continuation := ⟨0x8000,outer,0x4000,Regs.zero⟩
  let stale : TLS := ⟨c.buffer,false,5⟩
  let t : TLS := ⟨0,true,9⟩
  decide (c.normal stale = some ⟨outer,false,0⟩) && decide (t.reset = t) &&
    decide (seen {} 0 = some (.normal 0)) &&
    decide (seen ⟨0,false,5⟩ 0 = some (.trap 4))

theorem channel_reset : clean = true := by decide +kernel

def clobbered : Bool :=
  let s := entry false
  (exit s {} 0).any fun out =>
    SysV.returned s {out with mxcsr := 0x1fbf} &&
    !SysV.returned s {out with mxcsr := 0x9f80} &&
    !SysV.returned s {out with core := out.core.put GP.rsp 0x9008} &&
    Regs.saved.all fun i => !SysV.returned s {out with core := out.core.put i 1}

def aliasZero :=
  let caught := seen ⟨0,false,5⟩ 0
  decide (caught = some (.trap 4)) && decide (caught ≠ some (.normal 0)) &&
    decide (caught ≠ seen {} 0) && (seen ⟨0,false,5⟩ 1).isNone

def wrongCode :=
  let caught := seen ⟨0,false,4⟩ 0
  decide (caught = some (.trap 3)) && decide (caught ≠ some (.trap 4)) &&
    (seen ⟨0,false,22⟩ 0).isNone

def bypassReset :=
  let c : Continuation := ⟨0x8000,0,0x4100,Regs.zero⟩
  (c.fire c.armed 4).any fun t =>
    (seen t 0).isNone && (c.caught t).isNone && (c.fire t 3).isNone &&
    (c.caught (Continuation.unwind t)).isSome && (seen ⟨0,true,0⟩ 0).isNone &&
    (seen ⟨c.buffer,false,5⟩ 0).isNone

def large : Wrapper := ⟨⟨[GP.rbp],3*4096⟩,slots⟩

def precondition (w : Wrapper) (hole : Bool) : Option Outcome := do
  let s := entry hole
  let n ← s.core.regs.read GP.rdi 32
  guard (10000000 < n)
  let out ← exit s ⟨0,false,5⟩ 0
  w.report s out .rax 64

def missingPage :=
  (Probe.loop (memory true) 0x9000 1).isSome &&
    (Probe.loop (memory true) 0x9000 2).isNone &&
    (large.enter (entry true)).isNone && (precondition large true).isNone

end Checks.X64ABI
