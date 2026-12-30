import Oath.X64.LLVM.Services
import Oath.X64.LLVM.Scalar

namespace Oath.X64.LLVM.Target
set_option backward.match.sparseCases false

-- `_setjmp` saves only nonvolatiles, the post-call SP and the
-- fall-through PC. No later spill may overlap the 256-byte buffer.
def capture (s : File) : Option File := do
  let .stack buf := s.gp 7 | none
  guard (s.jump.isNone && s.caught.isNone && !s.diagnostic &&
    decide (s.code = .word (.lit 0) ∧ s.parent = .parent ∧ s.sp ≤ buf ∧
      buf+256 ≤ 0 ∧ (buf+8)%16 = 0))
  guard (s.cells.all fun c => c.endAt ≤ buf || buf+256 ≤ c.addr)
  let j : Jump := ⟨s.pc,s.sp,preserve s.regs,buf⟩
  return {s.clobber.set 0 (.word (.lit 0)) with jump := some j}

def recover (s : File) (k : Nat) : Option File := do
  let j ← s.jump
  guard (s.caught.isNone && decide (k < 21 ∧ s.code = .word (.lit 0) ∧
    s.parent = .stack j.buffer ∧ s.sp = j.sp))
  -- The runtime unpublishes the buffer and clears in_trap before
  -- _longjmp. The code survives. The resumed entry must restore depth.
  let r := {s.clobber with
    regs := j.regs,pc := j.pc,sp := j.sp,parent := .unknown,
    code := .word (.lit (k+1)),caught := some k,depthOK := false}
  return r.set 0 (.word (.lit 1))

def call (e : Image) (s : File) (edge : Edge) : Option File := do
  guard s.aligned
  match edge with
  | .indirect p =>
    guard (e.service p "_setjmp")
    capture s
  | .call p =>
    if e.service p "__tls_get_addr" true then
      let .image desc := s.gp 7 | none
      guard (e.moduleAt desc)
      return s.clobber.set 0 (.tls 0)
    if (e.blame p).isSome then
      let .image x := s.gp 7 | none
      let .image y := s.gp 6 | none
      let _ ← e.stringAt x
      let _ ← e.stringAt y
      return s.clobber
    let .image record := s.gp 7 | none
    e.record record
    recover s (← e.trap p)
  | _ => none

def transfer (e : Image) (s : File) (l : Line) : Option Transfer := do
  let f := {s with pc := l.pc+l.inst.length}
  let op := l.inst.operation
  match op.name,op.operands,l.edge with
  | .jmp,_,.branch pc => return .go {s with pc}
  | .jcc cc,_,.branch pc => branch s.flags cc {s with pc} f
  | .cmov cc,[d,x],_ => f.cmov cc d x
  | .call,_,edge => return .go (← call e f edge)
  | _,_,_ => return .go (← f.compute op.name op.operands)

def isReturn : Mnemonic → Bool
  | .ret => true
  | _ => false

def execute (e : Image) (a : ABI) (s : File) (l : Line) : Option (Move File) := do
  if isReturn l.inst.operation.name && l.inst.operation.operands.isEmpty then
    return .go (.stop (← s.report a))
  return (← transfer e s l).move

def issue (e : Image) (a : ABI) (s : File) := do
  let l ← e.lines.find? (fun (l : Line) => l.pc == s.pc)
  execute e a s l

theorem fetched (ok : issue e a s = some mv) :
    ∃ l ∈ e.lines, l.pc = s.pc ∧ execute e a s l = some mv := by
  obtain ⟨l,h,step⟩ := Option.bind_eq_some_iff.mp ok
  have hit := List.find?_some h
  exact ⟨l,List.mem_of_find?_eq_some h,Nat.eq_of_beq_eq_true hit,step⟩

-- Re-entry at the saved continuation can revisit a prefix once.
def budget (e : Image) := 2*e.lines.length

def tree (e : Image) (a : ABI) (stale : Bool) :=
  explore (issue e a) (budget e) (.run (initial a e.elf.entry.value stale))

def read (elf : Bytes) (name : Octets) : Option Image := do
  let obj ← object elf name
  let lines ← agree obj.entry.value obj.body.toList obj.boundaries
  let e : Image := ⟨elf,obj,lines⟩
  let _ ← e.getter
  return e

theorem decoded (ok : read elf name = some e) :
    e.bytes = elf ∧ Bound elf name e.elf ∧
    Stream.Partition e.elf.entry.value e.elf.body.toList e.lines ∧
    e.lines.map Line.boundary = e.elf.boundaries ∧ e.getter = some () := by
  obtain ⟨obj,file,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lines,bits,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟩,getter,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨stream,bs,_⟩ := agree_sound bits
  exact ⟨rfl,bound file,(stream_sound stream).1,bs,getter⟩

end Oath.X64.LLVM.Target
