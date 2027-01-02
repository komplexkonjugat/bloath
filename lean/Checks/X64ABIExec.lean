import Checks.Support
import Checks.X64ABI

namespace Checks.X64ABIExec
open Oath.X64 Checks.X64ABI

-- Linked prologue and epilogue of the 625000-byte sieve. Neither
-- sequence references a relocated slot or branches outside itself.
private def prologue : Bytes :=
  #[0x55,0x48,0x89,0xe5,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,
    0x49,0x89,0xe3,0x49,0x81,0xeb,0,0x80,9,0,
    0x48,0x81,0xec,0,0x10,0,0,0x48,0xc7,4,0x24,0,0,0,0,0x4c,0x39,0xdc,0x75,0xec,
    0x48,0x81,0xec,0x98,0x0a,0,0]

private def epilogue : Bytes :=
  #[0x48,0x81,0xc4,0x98,0x8a,9,0,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]

private def sieve : Option Bool := do
  let sp := 0x100008
  let m : ByteMap := ⟨fun p => if 0x60000 ≤ p && p < sp then some ⟨0xa5,true,true,false⟩ else none⟩
  let m := (m.install sp #[0x34,0x12,0,0,0,0,0,0] true true false).install 0x4000
    (prologue ++ epilogue) true false true
  let regs := Regs.saved.foldl (fun r i => r.write i 64 (100+i.val)) Regs.zero
  let start : Machine := {core := {pc := 0x4000,regs := regs.write GP.rsp 64 sp,mem := m}}
  let f : Frame := ⟨[GP.rbp,GP.r15,GP.r14,GP.r13,GP.r12,GP.rbx],0x98a98⟩
  let a ← f.prologue start
  let body ← start.drive (List.replicate (10+4*152) none)
  let top := sp-48
  guard (body.core.pc == 0x4000+prologue.size && body.core.regs.read GP.rsp == some a.bottom &&
    a.bottom == top-0x98a98 && SysV.beforeCall a.bottom)
  for i in [:152] do
    let p := top-4096*(i+1)
    guard (body.core.mem.load p 8 == some 0 && a.mem.load p 8 == some 0 &&
      body.core.mem.load (p+8) 1 == some 0xa5)
  let clobber := Regs.saved.foldl (fun r i => r.set i none) body.core.regs
  let work := {body with core := {body.core with regs := clobber}}
  let out ← work.drive (List.replicate 8 none)
  let model ← f.epilogue work
  return SysV.returned start out && SysV.returned start model &&
    out.core.regs.read GP.rsp == some (sp+8) && out.core.pc == 0x1234

private def guarded : Option Bool := do
  let s := entry false
  let outer := 0x4000
  let m ← slots.write s.core.mem ⟨outer,false,9⟩
  let start := {s with core := {s.core with mem := m}}
  let w : Wrapper := ⟨⟨[GP.rbp],0x200⟩,slots⟩
  let e ← w.enter start
  let sp := e.allocation.bottom
  let m ← slots.write e.allocation.mem e.clean
  let core := ((start.core.put GP.rsp sp).put GP.rdi (sp+16)).put GP.rbx 0x123
  let called ← (State.push {core with mem := m} 0x1010).toOption
  let call := {start with core := called}
  let ctx ← Continuation.setjmp w e call
  let scratch : Volatile := ⟨fun i => (i.val+100).toUInt64,fun _ => .zero⟩
  let first := ctx.resume call false scratch
  guard (first.core.regs.read GP.rax == some 0 && first.core.pc == 0x1010 &&
    e.clean.code == 0 && ctx.outer == outer)
  let mem ← slots.write first.core.mem ctx.armed
  let failed := {first with core := {(first.core.put GP.rsp (sp-64)).put GP.rbx 9 with mem}}
  let again ← ctx.longjmp slots failed 4 scratch
  guard (again.core.regs.read GP.rax == some 1 && again.core.pc == 0x1010 &&
    again.core.regs.read GP.rsp == some sp && again.core.regs.read GP.rbx == some 0x123)
  let last ← ctx.caught (← slots.read again.core.mem)
  let mem ← slots.write again.core.mem last
  let body := {again with core := {(again.core.put GP.rax 0).put GP.rbx 0 with mem}}
  let out ← w.frame.epilogue body
  return last.jump == outer && decide (w.report start out .rax 64 = some (.trap 4))

private def small : Bool :=
  let m := memory false
  let ro := m.install 0x8001 #[0] true false false
  let code := m.install 0x8001 #[0x90] true true true
  [0,1,4095,4096,4097,8200].all (fun n =>
    (Probe.allocate m 0x9000 n).any (fun a => a.bottom+n == 0x9000)) &&
  (Probe.allocate ro 0x9000 4096).isNone && (Probe.allocate code 0x9000 4096).isNone &&
  (Probe.allocate ro 0x9000 4095).isNone && (Probe.allocate m 4096 4097).isNone &&
  !(SysV.beforeCall 0x9008) && !(SysV.aligned 0x9000) &&
  (precondition large false == some (.trap 4))

def tests : IO Unit := do
  require "x86-64: argument classes, slice limits and frame return" (registers && slices && clobbered)
  require "x86-64: linked stack probing loop, save and restore" (sieve == some true)
  require "x86-64: writable reservation before preconditions" (small && missingPage)
  require "x86-64: setjmp, unwind and enclosing boundary" (guarded == some true && clean)
  require "x86-64: trap channel and sentinel" (aliasZero && wrongCode && bypassReset)
  IO.println "Checked System V AMD64 frames, descending stack probes, Linux slices and trap returns"

end Checks.X64ABIExec
