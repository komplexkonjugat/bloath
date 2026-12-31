import Oath.X64.Cuts

namespace Oath.X64.Structural
open Oath.BIR.Generic (Config Site)
set_option backward.match.sparseCases false

structure Host where
  tls : TrapSlots
  start : Machine
  args : List Nat

-- A caller supplies the mapping, register state and expected arguments.
-- The source entry, code and return address are reconstructed here.
def prepare (base : Nat) (p : Program) (text : Text) (h : Host) : Option (Image × Config) := do
  let f ← p.find p.entry
  let sp ← h.start.core.regs.read GP.rsp
  let stop ← h.start.core.mem.load sp 8
  let bytes := text.listing.bytes
  guard (h.start.core.pc = base ∧ (stop < base ∨ base+bytes.length ≤ stop) ∧
    h.start.core.mem.window base bytes.length = bytes ∧ arguments f h.start h.args = true)
  let e : Image := ⟨p,base,text,h.tls,h.start,stop⟩
  guard (e.label base = some (.entry p.entry))
  return (e,initial f h.args)

theorem prepared (ok : prepare base p text h = some (e,i)) :
    e.program = p ∧ e.base = base ∧ e.code = text ∧ e.start = h.start ∧ e.tls = h.tls ∧
    h.start.core.mem.Executable base text.listing.bytes ∧ h.start.core.pc = base ∧
    e.label base = some (.entry p.entry) ∧
    ∃ f sp, p.find p.entry = some f ∧ i = initial f h.args ∧ arguments f h.start h.args = true ∧
      h.start.core.regs.read GP.rsp = some sp ∧ h.start.core.mem.load sp 8 = some e.stop ∧
      (e.stop < base ∨ base+text.listing.bytes.length ≤ e.stop) := by
  obtain ⟨f,fn,h₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sp,rsp,h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨stop,ret,h₁⟩ := Option.bind_eq_some_iff.mp h₁
  simp only [guard] at h₁
  split at h₁
  · next valid =>
    obtain ⟨_,_,h₁⟩ := Option.bind_eq_some_iff.mp h₁
    split at h₁
    · next entry =>
      cases h₁
      exact ⟨rfl,rfl,rfl,rfl,rfl,ByteMap.window_exec
        (valid.2.2.1.trans (List.append_nil _).symm),valid.1,entry,
        f,sp,fn,rfl,valid.2.2.2,rsp,ret,valid.2.1⟩
    · contradiction
  · contradiction

structure Frames where
  stack : List Activation := []
  closing : Option Machine := none

def registerPair (m : Machine) (t : TLS) :=
  decide (m.core.regs.read GP.rdx = some t.code) && !t.inTrap &&
    (t.code == 0 || decide (m.core.regs.read GP.rax = some 0))

def pop (e : Image) (xs : Frames) (out : Machine) : Option Frames := do
  let a::rest := xs.stack | none
  let body ← xs.closing
  let tls ← e.tls.read out.core.mem
  guard (a.intact e.program body && SysV.returned a.initial out && registerPair out tls)
  if rest.isEmpty then
    guard (out.core.pc = e.stop)
    return ⟨[],some body⟩
  guard ((e.label out.core.pc) matches some (.resume _))
  return ⟨rest,none⟩

theorem popped (ok : pop e xs out = some ys) :
    ∃ a rest body tls, xs.stack = a::rest ∧ xs.closing = some body ∧
      (a.fn.frame e.program).Compliant a.initial a.alloc body ∧
      SysV.returned a.initial out = true ∧ e.tls.read out.core.mem = some tls ∧
      registerPair out tls = true ∧ ys.stack = rest := by
  unfold pop at ok
  split at ok
  · next a rest stack =>
    obtain ⟨body,close,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tls,read,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next good =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨intact,abi⟩,pair⟩ := (show (_ ∧ _) ∧ _ from by
        simp only [Bool.and_eq_true] at good; exact good)
      refine ⟨a,rest,body,tls,stack,close,compliant intact,abi,read,pair,?_⟩
      split at h
      · next empty =>
        split at h
        · cases h; exact (List.isEmpty_iff.mp empty).symm
        · contradiction
      · split at h <;> cases h <;> rfl
    · contradiction
  · contradiction

def push (e : Image) (xs : Frames) (m : Machine) (id : Nat) : Option Frames := do
  let a ← openFrame e m id
  guard xs.closing.isNone
  if let parent::_ := xs.stack then
    guard (SysV.beforeCall parent.alloc.bottom &&
      decide (m.core.regs.read GP.rsp = some (parent.alloc.bottom-8)))
  return ⟨a::xs.stack,none⟩

theorem pushed {id : Nat} (ok : push e xs m id = some ys) :
    ∃ a, ys.stack = a::xs.stack ∧ openFrame e m id = some a ∧
      ∀ b bs, xs.stack = b::bs → SysV.beforeCall b.alloc.bottom = true ∧
        m.core.regs.read GP.rsp = some (b.alloc.bottom-8) := by
  obtain ⟨a,opened,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases eq : xs.stack with
    | nil =>
      rw [eq] at h
      cases h
      exact ⟨_,rfl,opened,fun _ _ bad => by contradiction⟩
    | cons b bs =>
      rw [eq] at h
      simp only at h
      split at h
      · next good =>
        cases h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at good
        exact ⟨_,rfl,opened,fun _ _ same => by cases same; exact good⟩
      · contradiction
  · contradiction

-- Bind every live fetch to a decoded line, including the prologue,
-- stack probes and trap propagation outside source rows.
def Image.current (e : Image) (m : Machine) : Option Inst := do
  let l ← e.code.lines.find? fun l => l.pc == m.core.pc
  let ins ← m.core.mem.fetch m.core.pc
  guard (encode ins = encode l.inst)
  return ins

theorem current_line (ok : Image.current e m = some ins) :
    m.core.mem.fetch m.core.pc = some ins ∧
    ∃ l ∈ e.code.lines, l.pc = m.core.pc ∧ l.inst = ins := by
  obtain ⟨l,found,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨i,read,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next same =>
    cases h
    have eq := congrArg decode same
    rw [decode_encode,decode_encode] at eq
    have atPC := List.find?_some found
    exact ⟨read,l,List.mem_of_find?_eq_some found,Nat.eq_of_beq_eq_true atPC,
      (Option.some.inj eq).symm⟩
  · contradiction

-- All returns, including trap propagation through suspended callers,
-- have to cross their own leave label before RET can pop the frame.
def frames (e : Image) (xs : Frames) (m out : Machine) : Option Frames := do
  let ins ← e.current m
  if ins.operation.name matches .ret then pop e xs out
  else match e.label m.core.pc with
    | some (.entry id) => push e xs m id
    | some (.leave id) =>
      let a::_ := xs.stack | none
      guard (a.fn.id == id && xs.closing.isNone && a.intact e.program m)
      return {xs with closing := some m}
    | _ =>
      if ins.calls then
        let a::_ := xs.stack | none
        let some (.entry _) := e.label out.core.pc | none
        let some (.resume _) := e.label (m.core.pc+ins.length) | none
        guard (a.intact e.program m && SysV.beforeCall a.alloc.bottom)
      return xs

structure Result where
  body : Machine
  out : Machine
  answer : Outcome

def codeOf : Outcome → Nat
  | .normal _ => 0
  | .trap k => Trap.code k

def finish (e : Image) (xs : Frames) (out : Machine) (i : Config) : Option Result := do
  guard (out.core.pc = e.stop ∧ xs.stack.isEmpty = true)
  let body ← xs.closing
  let a ← openFrame e e.start e.program.entry
  let answer ← observe i
  guard (a.intact e.program body && decide (out.core.regs.read GP.rdx = some (codeOf answer)) &&
    decide ((e.handler a.fn).report e.start out .rax 64 = some answer))
  return ⟨body,out,answer⟩

structure Exit (e : Image) (i : Config) (r : Result) : Prop where
  pc : r.out.core.pc = e.stop
  source : observe i = some r.answer
  abi : SysV.returned e.start r.out = true
  channel : r.out.core.regs.read GP.rdx = some (codeOf r.answer)
  frame : ∃ f a, e.program.find e.program.entry = some f ∧
    (f.frame e.program).prologue e.start = some a ∧ a.bottom%16 = 0 ∧
    (f.frame e.program).Compliant e.start a r.body ∧
    (e.handler f).report e.start r.out .rax 64 = some r.answer

theorem finished (ok : finish e xs out i = some r) : r.out = out ∧ Exit e i r := by
  simp only [finish,guard] at ok
  split at ok
  · next halt =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,entry,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,seen,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next good =>
      cases h
      obtain ⟨init,find,alloc,align,_⟩ := opened entry
      obtain ⟨pair,ok⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨work,channel⟩ := Bool.and_eq_true_iff.mp pair
      have report := of_decide_eq_true ok
      obtain ⟨_,_,_,_,_,abi,_⟩ := Wrapper.report_sound report
      have obey := compliant work
      rw [init] at obey
      exact ⟨rfl,halt.1,seen,abi,of_decide_eq_true channel,a.fn,a.alloc,find,alloc,align,obey,report⟩
    · contradiction
  · contradiction

theorem Exit.value (ok : Exit e i r) (normal : r.answer = .normal word) :
    r.out.core.regs.read GP.rax = some word ∧
    ∃ t, e.tls.read r.out.core.mem = some t ∧ t.inTrap = false ∧ t.code = 0 := by
  obtain ⟨_,_,_,_,_,_,report⟩ := ok.frame
  rw [normal] at report
  exact Wrapper.clean_exit report

theorem Exit.trap {tag : Nat} (ok : Exit e i r) (caught : r.answer = .trap tag) :
    r.out.core.regs.read GP.rax = some 0 ∧
    ∃ t, e.tls.read r.out.core.mem = some t ∧ t.inTrap = false ∧ t.code = Trap.code tag ∧
      t.observe 0 ≠ some (.normal 0) := by
  obtain ⟨_,_,_,_,_,_,report⟩ := ok.frame
  rw [caught] at report
  exact Wrapper.caught_exit report

end Oath.X64.Structural
