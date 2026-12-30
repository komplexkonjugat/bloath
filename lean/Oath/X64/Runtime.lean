import Oath.X64.ABI

/- Linux cdylib call boundary. The runtime services below specify the
   observable register and thread-local effects of the imported routines.
   The export itself executes with Machine.step. No libc jmp_buf encoding,
   diagnostic text, allocator or foreign unwinder is assumed to be verified. -/
namespace Oath.X64
set_option backward.match.sparseCases false

-- Blood 0.0.27 TRAPS: the first fourteen ordinals are consecutive.
-- Six runtime-only slots precede Deadlock. Invalid ordinals map past
-- the table; the inverse never assigns them or the reserved slots.
namespace Trap

def slot (k : Nat) := if k < 14 then k else k+6
def code (k : Nat) := slot k + 1
def ordinal (i : Nat) : Option Nat :=
  if i < 14 then some i else if i = 20 then some 14 else none

theorem ordinal_iff : ordinal i = some k ↔ i = slot k ∧ k < 15 := by
  constructor
  · unfold ordinal
    split
    · next small =>
      intro h; cases h
      exact ⟨(ite_eq_left small).symm,Nat.lt_succ_of_lt small⟩
    · split
      · next dead => intro h; cases h; exact ⟨dead,by decide⟩
      · intro h; contradiction
  · rintro ⟨rfl,h⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|small
    · rfl
    · rw [slot,ite_eq_left small,ordinal,ite_eq_left small]

theorem bound (h : k < 15) : code k ≤ 21 := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|small
  · exact Nat.le_refl _
  · rw [code,slot,ite_eq_left small]
    exact Nat.le_trans small (by decide)

end Trap

-- Trap outcomes use BIR wire ordinals throughout, including LLVM.
inductive Outcome where
  | normal (bits : Nat)
  | trap (tag : Nat)
  deriving DecidableEq

/-- __blood_export_jmp, __blood_in_trap and the 32-bit value read by
    blood_last_trap_code() on the calling thread. Zero means no trap;
    nonzero values are one-based indices in the 21-entry runtime table. -/
structure TLS where
  jump : Nat := 0
  inTrap : Bool := false
  code : Nat := 0
  deriving DecidableEq

namespace TLS

-- A reentrant reset during cleanup must leave the active trap alone.
def reset (t : TLS) : TLS := if t.inTrap then t else {t with code := 0}

theorem reset_idle {t : TLS} (idle : t.inTrap = false) :
    t.reset = ⟨t.jump,false,0⟩ := by rw [reset,idle]; rfl

theorem reset_active {t : TLS} (busy : t.inTrap = true) : t.reset = t := ite_eq_left busy

def observe (t : TLS) (word : Nat) : Option Outcome :=
  if t.inTrap then none
  else match t.code with
    | 0 => some (.normal word)
    | slot+1 => if word = 0 then (Trap.ordinal slot).map Outcome.trap else none

theorem normal_iff {t : TLS} :
    t.observe word = some (.normal v) ↔ t.inTrap = false ∧ t.code = 0 ∧ word = v := by
  unfold observe
  cases t.inTrap <;> cases t.code <;> simp only [Bool.false_eq_true,ite_true,ite_false,
    Option.some.injEq,Outcome.normal.injEq,reduceCtorEq,eq_self,true_and,false_and]
  split
  · cases Trap.ordinal _ <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq]
  · simp only [reduceCtorEq]

theorem trap_iff {t : TLS} :
    t.observe word = some (.trap tag) ↔
      t.inTrap = false ∧ t.code = Trap.code tag ∧ word = 0 ∧ tag < 15 := by
  unfold observe
  cases t.inTrap <;> cases t.code <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,Option.some.injEq,reduceCtorEq,
      eq_self,true_and,false_and,Trap.code,Nat.succ.injEq]
  rename_i i
  split
  · next zero =>
    rw [zero, and_iff_right rfl, ← Trap.ordinal_iff]
    cases Trap.ordinal i <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,Outcome.trap.injEq,reduceCtorEq]
  · next ne => exact ⟨(fun h => nomatch h),fun h => False.elim (ne h.2.1)⟩

theorem sentinel {t : TLS} (caught : t.observe word = some (.trap tag)) :
    word = 0 ∧ t.code = Trap.code tag ∧ t.observe 0 ≠ some (.normal 0) := by
  obtain ⟨_,code,zero,_⟩ := trap_iff.mp caught
  exact ⟨zero,code,fun normal =>
    Nat.succ_ne_zero (Trap.slot tag) (code.symm.trans (normal_iff.mp normal).2.1)⟩

theorem wrong_code {t : TLS} (ne : t.code ≠ Trap.code tag) : t.observe word ≠ some (.trap tag) :=
  fun caught => ne (trap_iff.mp caught).2.1

theorem blocked {t : TLS} (busy : t.inTrap = true) : t.observe word = none :=
  ite_eq_left busy

end TLS

/-- Offsets are relative to the resolved TLS block of this image/thread.
    The three cells must be distinct, mapped and within that block. -/
structure TrapSlots where
  block : Area
  jump : Nat
  active : Nat
  code : Nat

namespace TrapSlots

def valid (l : TrapSlots) :=
  let j : Area := ⟨l.jump,8⟩
  let a : Area := ⟨l.active,1⟩
  let c : Area := ⟨l.code,4⟩
  l.block.base+l.block.size < 2^64 && l.jump+8 ≤ l.block.size &&
    l.active < l.block.size && l.code+4 ≤ l.block.size &&
    j.separate a && j.separate c && a.separate c

def read (l : TrapSlots) (m : ByteMap) : Option TLS := do
  guard l.valid
  let jump ← m.load (l.block.base+l.jump) 8
  let active ← m.load (l.block.base+l.active) 1
  let code ← m.load (l.block.base+l.code) 4
  guard (active ≤ 1 ∧ code ≤ 21)
  return ⟨jump,active == 1,code⟩

def write (l : TrapSlots) (m : ByteMap) (t : TLS) : Option ByteMap := do
  guard (l.valid && t.jump < 2^64 && t.code ≤ 21)
  let m ← m.store (l.block.base+l.jump) 8 t.jump
  let m ← m.store (l.block.base+l.active) 1 t.inTrap.toNat
  m.store (l.block.base+l.code) 4 t.code

end TrapSlots

structure Wrapper where
  frame : Frame
  slots : TrapSlots

structure Entry where
  allocation : Probe.Allocation
  clean : TLS

namespace Wrapper

-- A host entry is admitted only outside an active unwind. Both a leaf
-- and a guarded wrapper must first reserve the frame, then clear any
-- stale last-trap code. A leaf need not establish a jump buffer.
def enter (w : Wrapper) (s : Machine) : Option Entry := do
  let a ← w.frame.prologue s
  let t ← w.slots.read a.mem
  guard (SysV.beforeCall a.bottom && (w.frame.stack a).separate w.slots.block && !t.inTrap)
  return ⟨a,t.reset⟩

theorem entry_sound {w : Wrapper} (ok : w.enter s = some e) :
    w.frame.prologue s = some e.allocation ∧ SysV.beforeCall e.allocation.bottom = true ∧
    (w.frame.stack e.allocation).separate w.slots.block = true ∧
    ∃ t, w.slots.read e.allocation.mem = some t ∧ t.inTrap = false ∧ e.clean = ⟨t.jump,false,0⟩ := by
  obtain ⟨a,alloc,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,read,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next valid =>
    cases h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at valid
    exact ⟨alloc,valid.1.1,valid.1.2,t,read,valid.2,TLS.reset_idle valid.2⟩
  · contradiction

-- Check the actual return register at its ABI width before another C
-- call can overwrite it. Read the trap channel independently of it.
def report (w : Wrapper) (s out : Machine) (loc : SysV.Result) (width : Nat) : Option Outcome := do
  let e ← w.enter s
  let t ← w.slots.read out.core.mem
  guard (SysV.returned s out && t.jump == e.clean.jump)
  let word ← loc.read out width
  t.observe word

theorem report_sound {w : Wrapper} (ok : w.report s out loc width = some result) :
    ∃ e t word, w.enter s = some e ∧ w.slots.read out.core.mem = some t ∧
      SysV.returned s out = true ∧ t.jump = e.clean.jump ∧
      loc.read out width = some word ∧ t.observe word = some result := by
  obtain ⟨e,entry,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,read,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next valid =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨word,reg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨abi,jump⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨e,t,word,entry,read,abi,Nat.eq_of_beq_eq_true jump,reg,h⟩
  · contradiction

theorem clean_exit {w : Wrapper} (ok : w.report s out loc width = some (.normal bits)) :
    loc.read out width = some bits ∧ ∃ t, w.slots.read out.core.mem = some t ∧
      t.inTrap = false ∧ t.code = 0 := by
  obtain ⟨_,t,_,_,read,_,_,reg,seen⟩ := report_sound ok
  obtain ⟨idle,code,rfl⟩ := TLS.normal_iff.mp seen
  exact ⟨reg,t,read,idle,code⟩

theorem caught_exit {w : Wrapper} (ok : w.report s out loc width = some (.trap tag)) :
    loc.read out width = some 0 ∧ ∃ t, w.slots.read out.core.mem = some t ∧
      t.inTrap = false ∧ t.code = Trap.code tag ∧ t.observe 0 ≠ some (.normal 0) := by
  obtain ⟨_,t,_,_,read,_,_,reg,seen⟩ := report_sound ok
  obtain ⟨rfl,code,ne⟩ := TLS.sentinel seen
  exact ⟨reg,t,read,(TLS.trap_iff.mp seen).1,code,ne⟩

-- This applies also to a requires violation (wire tag 4). No early
-- assumption on the arguments can discharge the stack obligation.
theorem trap_stack {w : Wrapper} (ok : w.report s out loc width = some (.trap tag)) :
    ∃ a, w.frame.prologue s = some a ∧
      Probe.Writable s.core.mem (a.bottom+w.frame.locals) w.frame.locals := by
  obtain ⟨_,_,_,entry,_⟩ := report_sound ok
  have alloc := (entry_sound entry).1
  exact ⟨_,alloc,Frame.locals_writable alloc⟩

end Wrapper

/-- A saved continuation points just past the indirect `_setjmp` call,
    with the caller's stack pointer after the service's RET. -/
structure Continuation where
  buffer : Nat
  outer : Nat
  pc : Nat
  saved : Regs

-- Independent contents supplied by a returning service. These are
-- architectural words (for example XOR ESI,ESI may read and clear one).
-- No equality with the caller's volatile registers is required.
structure Volatile where
  gp : GP → UInt64
  vec : GP → Ymm

namespace Continuation

-- Linux x86-64 Blood reserves 256 bytes at alignment 16. The buffer
-- must lie within the locals of this activation, below its spill area.
def setjmp (w : Wrapper) (e : Entry) (call : Machine) : Option Continuation := do
  let addr ← call.core.regs.read GP.rdi
  let next ← (call.core.ret 0).toOption
  let sp ← next.regs.read GP.rsp
  let t ← w.slots.read next.mem
  guard (t = e.clean ∧ t.inTrap = false ∧ t.code = 0 ∧ t.jump ≠ addr ∧
    sp = e.allocation.bottom ∧ SysV.beforeCall sp = true ∧ sp ≤ addr ∧ addr%16 = 0 ∧
    addr+256 ≤ sp+w.frame.locals ∧ addr+256 < 2^64 ∧ next.regs.preserved next.regs = true)
  return ⟨addr,t.jump,next.pc,next.regs⟩

theorem setjmp_sound (ok : setjmp w e call = some c) :
    call.core.regs.read GP.rdi = some c.buffer ∧
    c.saved.read GP.rsp = some e.allocation.bottom ∧ c.outer = e.clean.jump ∧
    c.buffer%16 = 0 ∧ e.allocation.bottom ≤ c.buffer ∧
    c.buffer+256 ≤ e.allocation.bottom+w.frame.locals ∧
    ∃ next, (call.core.ret 0).toOption = some next ∧ next.pc = c.pc ∧
      w.slots.read next.mem = some e.clean ∧ e.clean.code = 0 ∧ e.clean.inTrap = false := by
  obtain ⟨addr,arg,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨next,ret,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sp,start,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,tls,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next valid =>
    cases h
    obtain ⟨rfl,idle,code,_,rfl,_,lo,align,hi,_⟩ := valid
    exact ⟨arg,start,rfl,align,lo,hi,next,ret,rfl,tls,code,idle⟩
  · contradiction

-- The first return is zero. On the nonlocal return only RSP, the
-- nonvolatile registers and the resume PC come from the continuation.
def resume (c : Continuation) (s : Machine) (again : Bool) (v : Volatile) : Machine :=
  let r : Regs := ⟨fun i =>
    if i = GP.rax then some (if again then 1 else 0)
    else if i = GP.rsp ∨ SysV.contains Regs.saved i = true then c.saved.value i
    else some (v.gp i)⟩
  {s with core := {s.core with pc := c.pc,regs := r,flags := {}},vec := v.vec}

theorem returns_twice (c : Continuation) (s : Machine) (v : Volatile) :
    (c.resume s false v).core.regs.read GP.rax 32 = some 0 ∧
    (c.resume s true v).core.regs.read GP.rax 32 = some 1 ∧
    (c.resume s true v).core.pc = c.pc ∧
    (c.resume s true v).core.regs.read GP.rsp = c.saved.read GP.rsp := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem resumed_saved (c : Continuation) (s : Machine) (v : Volatile) (mem : i ∈ Regs.saved) :
    (c.resume s again v).core.regs.value i = c.saved.value i := by
  have ne : i ≠ GP.rax := fun eq => Bool.false_ne_true
    (SysV.member.mpr (eq ▸ mem : GP.rax ∈ Regs.saved))
  simp only [resume,ite_eq_right ne,ite_eq_left (Or.inr (SysV.member.mpr mem))]

-- The store following _setjmp publishes the buffer. A trap consumes
-- it before cleanup. Recursive traps during cleanup cannot jump again.
def armed (c : Continuation) : TLS := ⟨c.buffer,false,0⟩

def fire (c : Continuation) (t : TLS) (tag : Nat) : Option TLS :=
  if t.inTrap = false ∧ t.jump = c.buffer ∧ 0 < c.buffer ∧ tag < 15
  then some ⟨0,true,Trap.code tag⟩ else none

def unwind (t : TLS) : TLS := {t with inTrap := false}

-- _longjmp(buf,1) occurs only after __blood_export_unwind has reset
-- __blood_in_trap. The wrapper restores its parent and zeroes the result.
def caught (c : Continuation) (t : TLS) : Option TLS :=
  if t.inTrap = false ∧ t.jump = 0 ∧ 0 < t.code ∧ t.code ≤ 21
  then some {t with jump := c.outer} else none

def normal (c : Continuation) (t : TLS) : Option TLS :=
  if t.inTrap = false ∧ t.jump = c.buffer then some {t.reset with jump := c.outer} else none

-- Service transition back into executable wrapper code. Clear the
-- published pointer while unwinding. The instructions after the call
-- will republish the buffer and then restore the enclosing pointer.
def longjmp (c : Continuation) (l : TrapSlots) (s : Machine) (tag : Nat)
    (v : Volatile) : Option Machine := do
  let t ← l.read s.core.mem
  let active ← c.fire t tag
  let busy ← l.write s.core.mem active
  let mem ← l.write busy (unwind active)
  let idle ← l.read mem
  guard (idle = unwind active)
  return c.resume {s with core := {s.core with mem}} true v

theorem longjmp_sound {c : Continuation} (ok : c.longjmp l s tag v = some out) :
    out.core.pc = c.pc ∧ out.core.regs.read GP.rsp = c.saved.read GP.rsp ∧
    out.core.regs.read GP.rax 32 = some 1 ∧ tag < 15 ∧
    l.read out.core.mem = some ⟨0,false,Trap.code tag⟩ := by
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨active,raised,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨busy,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mem,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨idle,read,h⟩ := Option.bind_eq_some_iff.mp h
  unfold fire at raised
  split at raised
  · next valid =>
    cases raised
    simp only [guard] at h
    split at h
    · next eq =>
      cases h
      rw [eq] at read
      exact ⟨rfl,rfl,rfl,valid.2.2.2,read⟩
    · contradiction
  · contradiction

theorem normal_reset {c : Continuation} (ok : c.normal t = some last) :
    last.jump = c.outer ∧ last.inTrap = false ∧ last.code = 0 ∧
    last.observe v = some (.normal v) := by
  unfold normal at ok
  split at ok
  · next ready =>
    rw [TLS.reset_idle ready.1] at ok
    cases ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  · contradiction

theorem caught_reset {c : Continuation} (ok : c.fire t tag = some active) :
    active.inTrap = true ∧ active.jump = 0 ∧ c.fire active other = none ∧
    c.caught active = none ∧ ∃ last, c.caught (unwind active) = some last ∧
      last.jump = c.outer ∧ last.inTrap = false ∧ last.observe 0 = some (.trap tag) := by
  unfold fire at ok
  split at ok
  · next valid =>
    cases ok
    have bound := valid.2.2.2
    refine ⟨rfl,rfl,ite_eq_right (fun h => Bool.false_ne_true h.1.symm),
      ite_eq_right (fun h => Bool.false_ne_true h.1.symm),⟨c.outer,false,Trap.code tag⟩,?_,rfl,rfl,?_⟩
    · exact ite_eq_left ⟨rfl,rfl,Nat.succ_pos _,Trap.bound bound⟩
    · exact TLS.trap_iff.mpr ⟨rfl,rfl,rfl,bound⟩
  · contradiction

end Continuation
end Oath.X64
