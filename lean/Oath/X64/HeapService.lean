import Oath.X64.StorageCert

/- The consumer binds three System V entry addresses. The call instruction
   and its pushed return word are ordinary x86-64 steps. Only the interval
   from the imported entry through its return is a service transition.

   (RDI, RSI, RDX) = (old pointer, old byte size, requested byte size).
   RAX is the result. A successful growth always moves, copies the old
   bytes, then retires the old allocation. A null result keeps the old
   allocation intact. No allocator operation can write arbitrary memory. -/
namespace Oath.X64.Structural.Heap
open Oath.BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false

inductive Service where
  | alloc | realloc | free
  deriving DecidableEq

structure Imports where
  alloc : Nat
  realloc : Nat
  free : Nat
  pool : Nat

def Imports.service (i : Imports) (pc : Nat) : Option Service :=
  if pc == i.alloc then some .alloc else if pc == i.realloc then some .realloc
  else if pc == i.free then some .free else none

def page (p : Nat) : Area := ⟨p-p%4096,4096⟩

def pages (base size : Nat) : Area :=
  ⟨base-base%4096,4096*((base%4096+size+4095)/4096)⟩

def Imports.valid (i : Imports) (code pool : Area) :=
  let entries := [i.alloc,i.realloc,i.free]
  entries.eraseDups.length == 3 && entries.all fun p =>
    0 < p && p < 2^64 && (page p).separate code && (page p).separate pool

structure Block where
  ptr : Nat
  bytes : Nat
  deriving DecidableEq

def Block.area (b : Block) : Area := ⟨b.ptr,b.bytes⟩
abbrev Blocks := List Block

structure Request where
  action : Service
  old : Block
  size : Nat

def Request.valid (q : Request) (bs : Blocks) :=
  match q.action with
  | .alloc => decide (q.old = Block.mk 0 0 ∧ 0 < q.size)
  | .realloc => decide (0 < q.old.ptr ∧ 0 < q.old.bytes ∧ q.old ∈ bs ∧ q.old.bytes < q.size)
  | .free => decide (0 < q.old.ptr ∧ 0 < q.old.bytes ∧ q.old ∈ bs ∧ q.size = 0)

def fresh (reserved : List Area) (bs : Blocks) (b : Block) :=
  decide (0 < b.ptr ∧ b.ptr%16 = 0 ∧ 0 < b.bytes ∧ b.ptr+b.bytes < 2^64) &&
    reserved.all (b.area.separate ·) && bs.all (fun a => b.area.separate a.area)

theorem disjoint (h : fresh reserved bs b = true) (atByte : b.area.Has p) :
    0 < b.ptr ∧ b.ptr%16 = 0 ∧ b.ptr+b.bytes < 2^64 ∧
    (∀ a ∈ reserved, ¬ a.Has p) ∧ (∀ a ∈ bs, ¬ a.area.Has p) := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.2,fun _ mem => Area.excluded (h.1.2 _ mem) atByte,
    fun _ mem => Area.excluded (h.2 _ mem) atByte⟩

def retire (m : ByteMap) (old : Block) : ByteMap :=
  ⟨fun p => if old.ptr ≤ p ∧ p < old.ptr+old.bytes then none else m.cell p⟩

def grow (m : ByteMap) (old b : Block) : ByteMap :=
  ⟨fun p => if b.ptr ≤ p ∧ p < b.ptr+b.bytes then
    if p-b.ptr < old.bytes then m.cell (old.ptr+(p-b.ptr))
    else some ⟨0,true,true,false⟩
  else (retire m old).cell p⟩

theorem released (h : old.area.Has p) : (retire m old).cell p = none :=
  ite_eq_left h

theorem copied (lt : i < old.bytes) (larger : old.bytes < b.bytes) :
    (grow m old b).cell (b.ptr+i) = m.cell (old.ptr+i) := by
  have hit : b.ptr ≤ b.ptr+i ∧ b.ptr+i < b.ptr+b.bytes :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left (Nat.lt_trans lt larger) _⟩
  simp only [grow,ite_eq_left hit,Nat.add_sub_cancel_left,ite_eq_left lt]

theorem invalidated (ok : fresh reserved bs b = true) (mem : old ∈ bs) (hit : old.area.Has p) :
    (grow m old b).cell p = none := by
  have no : ¬ b.area.Has p := fun h => (disjoint ok h).2.2.2.2 old mem hit
  exact (ite_eq_right no).trans (released hit)

theorem unchanged (a : ¬ b.area.Has p) (o : ¬ old.area.Has p) :
    (grow m old b).cell p = m.cell p := by
  have miss : ¬ (b.ptr ≤ p ∧ p < b.ptr+b.bytes) := a
  have oldMiss : ¬ (old.ptr ≤ p ∧ p < old.ptr+old.bytes) := o
  simp only [grow,retire,ite_eq_right miss,ite_eq_right oldMiss]

structure Cpu where
  machine : Machine
  blocks : Blocks := []
  failed : Bool := false

-- A missing service is different from a present service returning null.
-- The policy supplies only the result address, never bytes or registers.
abbrev Policy := Request → Blocks → Option Nat

structure Change where
  mem : ByteMap
  blocks : Blocks
  failed : Bool

def change (reserved : List Area) (m : ByteMap) (bs : Blocks) (q : Request)
    (ptr : Nat) : Option Change := do
  guard (q.valid bs)
  if q.action = .free then
    guard (ptr = 0)
    return ⟨retire m q.old,bs.erase q.old,false⟩
  if ptr = 0 then return ⟨m,bs,true⟩
  let b := Block.mk ptr q.size
  guard (fresh reserved bs b)
  return ⟨grow m q.old b,b::(if q.action = .alloc then bs else bs.erase q.old),false⟩

theorem effects (ok : change reserved m bs q ptr = some r) :
    q.valid bs = true ∧
    ((q.action = .free ∧ ptr = 0 ∧ r = ⟨retire m q.old,bs.erase q.old,false⟩) ∨
     (q.action ≠ .free ∧ ptr = 0 ∧ r = ⟨m,bs,true⟩) ∨
     (q.action ≠ .free ∧ ptr ≠ 0 ∧ fresh reserved bs ⟨ptr,q.size⟩ = true ∧
       r = ⟨grow m q.old ⟨ptr,q.size⟩,⟨ptr,q.size⟩::(if q.action = .alloc then bs else bs.erase q.old),false⟩)) := by
  simp only [change,guard] at ok
  split at ok
  · next valid =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨valid,?_⟩
    split at ok
    · next free =>
      split at ok
      · next zero => cases ok; exact .inl ⟨free,zero,rfl⟩
      · contradiction
    · next other =>
      split at ok
      · next zero => cases ok; exact .inr (.inl ⟨other,zero,rfl⟩)
      · next pos =>
        split at ok
        · next h => cases ok; exact .inr (.inr ⟨other,pos,h,rfl⟩)
        · contradiction
  · contradiction

def arguments (s : Machine) (kind : Service) : Option Request := do
  let regs := s.core.regs
  return ⟨kind,⟨← regs.read GP.rdi,← regs.read GP.rsi⟩,← regs.read GP.rdx⟩

-- Forget the other volatile integer registers and all status flags.
-- No live value may cross this boundary in any of them.
def returned (s : Machine) (mem : ByteMap) (result sp pc : Nat) : Machine :=
  let regs := [GP.rcx,GP.rdx,GP.rsi,GP.rdi,GP.r8,GP.r9,GP.r11].foldl
    (fun r i => r.set i none) s.core.regs
  {s with core := {pc,mem,regs := (regs.write GP.rax 64 result).write GP.rsp 64 (sp+8)}}

structure Runtime where
  reserved : List Area
  tls : Nat
  policy : Policy

def invoke (rt : Runtime) (kind : Service) (x : Cpu) : Option Cpu := do
  let s := x.machine
  let sp ← s.core.regs.read GP.rsp
  let pc ← s.core.mem.load sp 8
  let q ← arguments s kind
  let ptr ← rt.policy q x.blocks
  let r ← change rt.reserved s.core.mem x.blocks q ptr
  let out := returned s r.mem ptr sp pc
  guard (SysV.returned s out && decide (s.core.regs.read GP.r10 = some rt.tls ∧
    out.core.regs.read GP.r10 = some rt.tls ∧ out.core.regs.read GP.rax = some ptr))
  return ⟨out,r.blocks,x.failed || r.failed⟩

theorem invoked (ok : invoke rt kind x = some y) :
    SysV.returned x.machine y.machine = true ∧ x.machine.core.regs.read GP.r10 = some rt.tls ∧
    y.machine.core.regs.read GP.r10 = some rt.tls ∧
    ∃ q ptr r, arguments x.machine kind = some q ∧ rt.policy q x.blocks = some ptr ∧
      change rt.reserved x.machine.core.mem x.blocks q ptr = some r ∧
      y.machine.core.regs.read GP.rax = some ptr ∧ y.machine.core.mem = r.mem ∧
      y.blocks = r.blocks ∧ y.failed = (x.failed || r.failed) := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,req,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ptr,policy,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,chg,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1,h.2.2.1,q,ptr,r,req,policy,chg,h.2.2.2,rfl,rfl,rfl⟩
  · contradiction

theorem abi (ok : invoke rt kind x = some y) :
    x.machine.core.regs.preserved y.machine.core.regs = true ∧
    ∃ sp pc, x.machine.core.regs.read GP.rsp = some sp ∧ SysV.aligned sp = true ∧
      x.machine.core.mem.load sp 8 = some pc ∧ y.machine.core.pc = pc ∧
      y.machine.core.regs.read GP.rsp = some (sp+8) ∧ SysV.beforeCall (sp+8) = true := by
  obtain ⟨sp,pc,start,align,load,dest,finish,top,_,saved⟩ := SysV.frame_return (invoked ok).1
  exact ⟨saved,sp,pc,start,align,load,dest,finish,top⟩

abbrev Provider := Service → Cpu → Cpu → Prop

-- An installation owes availability and agreement for every admitted
-- call, including failure. The states are observations at the boundary:
-- private allocator state and the unobservable volatile values are absent.
def Contract (rt : Runtime) (provider : Provider) : Prop :=
  ∀ kind x y, invoke rt kind x = some y → Ground.must (provider kind) x (· = y)

def reference (rt : Runtime) : Provider := fun k x y => invoke rt k x = some y

theorem reference_contract (rt : Runtime) : Contract rt (reference rt) :=
  fun _ _ _ ok => ⟨⟨_,ok⟩,fun _ h => Option.some.inj (h.symm.trans ok)⟩

end Oath.X64.Structural.Heap
