import Oath.X64.SharedObject

/- ELF link coordinates. Model the one segment override in the resolver
   explicitly: ADD R10,FS:[0]. The Linux host supplies FS and the two
   relocated GOT cells. Every other wrapper instruction uses the ordinary
   machine transition, including the CALL, return and active-flag test. -/
namespace Oath.X64.Structural.DSO
open Oath.Ground (Path)
set_option backward.match.sparseCases false

def fsAdd : Octets := [0x64,0x4c,0x03,0x14,0x25,0,0,0,0]

def threadStep (fs : Nat) (s : Machine) : Option Machine := do
  let c := s.core
  guard (c.pc = tlsPC+7 ∧ c.mem.window c.pc 9 = fsAdd)
  let offset ← c.regs.read GP.r10
  let ptr ← c.mem.load fs 8
  let (n,flags) := Flags.arithmetic false 64 offset ptr false
  return {s with core := {c.put GP.r10 n with flags,pc := c.pc+9}}

def advance (fs : Nat) (s : Machine) :=
  if s.core.pc = tlsPC+7 then threadStep fs s else exactStep s

inductive Step (fs : Nat) (s out : Machine) : Prop where
  | cpu (ordinary : s.core.pc ≠ tlsPC+7) (step : Machine.Step s out)
  | thread (atPC : s.core.pc = tlsPC+7) (bytes : s.core.mem.Executable s.core.pc fsAdd)
      (reg : s.core.regs.read GP.r10 = some offset) (read : s.core.mem.load fs 8 = some ptr)
      (effect : Flags.arithmetic false 64 offset ptr false = (n,flags))
      (next : out = {s with core := {s.core.put GP.r10 n with flags,pc := s.core.pc+9}})

theorem step (ok : advance fs s = some out) : Step fs s out := by
  unfold advance at ok
  split at ok
  · simp only [threadStep,guard] at ok
    split at ok
    · next valid =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨offset,reg,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ptr,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact .thread valid.1 (ByteMap.window_exec (valid.2.trans (List.append_nil _).symm))
        reg read rfl rfl
    · contradiction
  · next other =>
    obtain ⟨⟨y,h⟩,unique⟩ := instruction ok
    exact .cpu other (unique y h ▸ h)

def steps (fs : Nat) (s : Machine) : Nat → Option Machine
  | 0 => some s
  | n+1 => do advance fs (← steps fs s n)

theorem stepped (h : steps fs s n = some out) : Path (Step fs) s n out := by
  induction n generalizing out with
  | zero => cases h; exact .nil
  | succ n ih =>
    obtain ⟨_,path,one⟩ := Option.bind_eq_some_iff.mp h
    exact .more (ih path) (step one)

structure Thread where
  fs : Nat
  base : Nat

def Thread.slots (t : Thread) := DSO.slots t.base

def Thread.ready (t : Thread) (s : Machine) :=
  let m := s.core.mem
  decide (m.load t.fs 8 = some t.fs ∧ m.load (got+24) 8 = some ((2^64+t.base-t.fs)%2^64) ∧
    m.load (got+32) 8 = some poolPC ∧ m.window tlsPC resolver.length = resolver)

def channels (s start : Machine) :=
  decide (s.core.regs.read GP.rsp = start.core.regs.read GP.rsp ∧
    SysV.integerArgs s = SysV.integerArgs start ∧ SysV.vectorArgs s = SysV.vectorArgs start ∧
    s.mxcsr = start.mxcsr ∧ s.core.regs.preserved start.core.regs = true)

def boot (t : Thread) (s : Machine) : Option Machine := do
  guard (t.ready s && decide (s.core.pc = entryPC ∧ s.core.mem.window entryPC wrapper.length = wrapper))
  let tls ← t.slots.read s.core.mem
  guard (tls.inTrap = false)
  let start ← steps t.fs s 12
  guard (channels s start && decide (start.core.pc = bodyPC ∧
    start.core.regs.read GP.r10 = some t.base ∧ start.core.mem.load (t.base+16) 8 = some poolPC ∧
    t.slots.read start.core.mem = some tls))
  return start

structure Entered (t : Thread) (s start : Machine) : Prop where
  loaded : t.ready s = true
  pc : s.core.pc = entryPC
  bytes : s.core.mem.Executable entryPC wrapper
  path : Path (Step t.fs) s 12 start
  idle : ∃ tls, t.slots.read s.core.mem = some tls ∧ tls.inTrap = false ∧
    t.slots.read start.core.mem = some tls
  arguments : channels s start = true
  body : start.core.pc = bodyPC
  chain : start.core.regs.read GP.r10 = some t.base
  pool : start.core.mem.load (t.base+16) 8 = some poolPC

theorem entered (h : boot t s = some start) : Entered t s start := by
  simp only [boot,guard] at h
  split at h <;> try contradiction
  next mapped =>
    obtain ⟨load,bytes⟩ := Bool.and_eq_true_iff.mp mapped
    obtain ⟨pc,rx⟩ := of_decide_eq_true bytes
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tls,read,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    next idle =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,run,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      next valid =>
        cases h
        obtain ⟨args,ok⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨body,chain,pool,post⟩ := of_decide_eq_true ok
        exact ⟨load,pc,ByteMap.window_exec (rx.trans (List.append_nil _).symm),
          stepped run,⟨tls,read,idle,post⟩,args,body,chain,pool⟩

theorem busy (read : t.slots.read s.core.mem = some tls) (active : tls.inTrap = true) :
    boot t s = none := by
  cases h : boot t s with
  | none => rfl
  | some start =>
    obtain ⟨_,same,idle,_⟩ := (entered h).idle
    cases Option.some.inj (same.symm.trans read)
    exact False.elim (Bool.false_ne_true (idle.symm.trans active))

-- A separate host call reads the thread-local code, even when active.
def getter (t : Thread) (s : Machine) : Option Machine := do
  guard (t.ready s && decide (s.core.pc = lastPC ∧ s.core.mem.window lastPC lastCode.length = lastCode))
  let tls ← t.slots.read s.core.mem
  let out ← steps t.fs s 11
  guard (SysV.returned s out && decide (t.slots.read out.core.mem = some tls ∧
    out.core.regs.read GP.rax = some tls.code))
  return out

theorem getter_sound (h : getter t s = some out) :
    s.core.pc = lastPC ∧ s.core.mem.Executable lastPC lastCode ∧
    Path (Step t.fs) s 11 out ∧ SysV.returned s out = true ∧
    ∃ tls, t.slots.read s.core.mem = some tls ∧ t.slots.read out.core.mem = some tls ∧
      out.core.regs.read GP.rax = some tls.code := by
  simp only [getter,guard] at h
  split at h <;> try contradiction
  next mapped =>
    obtain ⟨pc,rx⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp mapped).2
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tls,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,run,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    next valid =>
      cases h
      obtain ⟨abi,post⟩ := Bool.and_eq_true_iff.mp valid
      exact ⟨pc,ByteMap.window_exec (rx.trans (List.append_nil _).symm),stepped run,
        abi,tls,read,of_decide_eq_true post⟩

end Oath.X64.Structural.DSO
