import Oath.X64.LLVM.Run

/- The external boundary starts at the callee reached by CALL. These
   summaries are common to the architectural theorem and executable replay.
   The loader supplies the TLS base and resolved GOT entry. Libc owns the
   opaque jump buffer. Model its contents by a saved continuation. No
   service uses wrapper spill bytes or alters MXCSR controls. Formatting
   and cleanup are opaque: the diagnostic byte and temporary nesting depth
   are arbitrary, and the active flag must be clear after cleanup. -/
namespace Oath.X64.LLVM.Replay
open Oath.X64.LLVM.Target (Image)
set_option backward.match.sparseCases false

structure Host where
  tls : Nat
  setjmp : Nat
  volatile : Nat → Volatile
  cleanup : Nat → Nat × Nat

def Host.slots (h : Host) : TrapSlots := ⟨⟨h.tls,0x5d8⟩,0x488,0x434,0x430⟩

structure State where
  cpu : Machine
  saved : Option Continuation := none
  serial : Nat := 0
  calls : Nat := 0
  done : Bool := false

def count : Plan → Nat
  | .exact _ => 0
  | .produce _ => 1

def value (a : ABI) (m : Machine) : Option Nat :=
  if a.vector then SysV.Result.xmm0.read m a.width else SysV.Result.rax.read m a.width

def unwind (h : Host) (m : ByteMap) (k : Nat) (effects : Nat × Nat) : Option ByteMap := do
  let m ← m.store (h.tls+0x488) 8 0
  let m ← m.store (h.tls+0x430) 4 (Trap.code k)
  let m ← m.store (h.tls+0x5c8) 4 effects.1
  m.store (h.tls+0x30) 1 effects.2

def recover (h : Host) (s : State) (tag : Nat) : Option State := do
  let j ← s.saved
  let t ← h.slots.read s.cpu.core.mem
  let _ ← j.fire t tag
  let mem ← unwind h s.cpu.core.mem tag (h.cleanup s.calls)
  let m := {s.cpu with core := {s.cpu.core with mem}}
  -- The continuation still describes the reserved buffer after resuming;
  -- the published pointer was removed by unwind.
  return {s with cpu := j.resume m true (h.volatile s.calls),calls := s.calls+1}

def respond (e : Image) (h : Host) (edge : Edge) (s : State) (next : X64.State)
    (sp arg : Nat) : Option State := do
  let m := s.cpu
  let v := h.volatile s.calls
  let c : Continuation := ⟨arg,0,next.pc,next.regs⟩
  let r := {s with calls := s.calls+1,cpu := c.resume m false v}
  match edge with
  | .indirect p =>
    guard (e.service p "_setjmp" ∧ m.core.pc = h.setjmp ∧ m.core.mem.load p 8 = some h.setjmp)
    let t ← h.slots.read next.mem
    guard (t.inTrap = false ∧ t.code = 0 ∧ t.jump ≠ arg ∧ sp ≤ arg ∧ arg%16 = 0 ∧ arg+256 < 2^64)
    return {r with saved := some {c with outer := t.jump}}
  | .call p =>
    guard (m.core.pc = p)
    if e.service p "__tls_get_addr" true then
      guard (e.moduleAt arg)
      return {r with cpu := {r.cpu with core := r.cpu.core.put GP.rax h.tls}}
    if (e.blame p).isSome then
      let _ ← e.stringAt arg
      let _ ← e.stringAt (← next.regs.read GP.rsi)
      return {r with cpu := {r.cpu with core := r.cpu.core.put GP.rax (v.gp GP.rax).toNat}}
    e.record arg
    recover h s (← e.trap p)
  | _ => none

def service (e : Image) (h : Host) (l : Line) (s : State) : Option State := do
  let next ← (s.cpu.core.ret 0).toOption
  let sp ← next.regs.read GP.rsp
  guard (SysV.beforeCall sp = true ∧ next.pc = l.pc+l.inst.length)
  respond e h l.edge s next sp (← next.regs.read GP.rdi)

def finish (e : Image) (h : Host) (l : Line) (s : State) : Option State :=
  if l.inst.calls then service e h l s
  else some {s with done := Target.isReturn l.inst.operation.name}

-- A transition records the executed instruction, the architectural step
-- and the post-call contract separately. No step follows the caller's RET.
def Edge (e : Image) (h : Host) (ls : List Line) (s t : State) : Prop :=
  s.done = false ∧ ∃ l ∈ ls, s.cpu.core.pc = l.pc ∧ s.cpu.core.mem.fetch l.pc = some l.inst ∧
    ∃ p m, s.cpu.issue = .ok p ∧ s.cpu.Step m ∧
      finish e h l {s with cpu := m,serial := s.serial+count p} = some t

end Oath.X64.LLVM.Replay
