import Checks.X64Storage
import Oath.X64.HeapCert

namespace Checks.X64Heap
open Oath.X64 Oath.X64.Structural
open Oath.BIR.Generic (Action Check Config Values)
open Checks.X64Structural (base sp tls block)
set_option backward.match.sparseCases false

def imports : Heap.Imports := ⟨0x20000,0x20020,0x20040,0x40000000⟩

-- One page per small allocation so that the native test can unmap
-- retired storage. A failed service returns zero; absence returns none.
def policy (fail : Option Heap.Service := none) : Heap.Policy := fun q bs =>
  if some q.action = fail ∨ q.action = .free then some 0 else
    some (bs.foldl (fun addr b => max addr (4096*((b.ptr+b.bytes+4095)/4096))) 0x50000000)

def host (p : Heap.Plan) (t : Text) (n : Nat) (service : Heap.Policy := policy) : Heap.Host :=
  let h := X64Storage.host t [.word n]
  let mem := h.start.core.mem.install imports.pool p.pool.bytes.toArray true false false
  ⟨{h with start := {h.start with core := {h.start.core with mem}}},imports,0x80000,service⟩

def old : Heap.Block := ⟨0x50000000,2⟩
def request : Heap.Request := ⟨.realloc,old,4⟩
def memory := ByteMap.empty.install old.ptr #[41,42] true true false

def growth : Bool :=
  (Heap.change [] memory [old] request (old.ptr+4096)).any fun r =>
    !r.failed && decide (r.mem.load (old.ptr+4096) 4 = some 0x2a29) &&
      decide (r.blocks = [Heap.Block.mk (old.ptr+4096) 4])

def stale : Bool :=
  (Heap.change [] memory [old] request (old.ptr+4096)).any fun r =>
    (r.mem.load old.ptr 1).isNone && (r.mem.store old.ptr 1 77).isNone &&
    (Heap.change [] r.mem r.blocks ⟨.free,old,0⟩ 0).isNone &&
    (Heap.change [] r.mem r.blocks request (old.ptr+8192)).isNone &&
    !Heap.accounts [old] r.blocks && !Heap.accounts [old,old] [old]

def exhausted : Bool :=
  (Heap.change [] memory [old] request 0).any fun r =>
    r.failed && decide (r.blocks = [old] ∧ r.mem.load old.ptr 2 = some 0x2a29) &&
    (Heap.change [] r.mem r.blocks ⟨.free,old,0⟩ 0).any fun x =>
      x.blocks.isEmpty && (x.mem.load old.ptr 1).isNone && (x.mem.store old.ptr 1 0).isNone

def entry : Heap.Cpu :=
  let regs := ((Regs.zero.write GP.rsp 64 sp).write GP.r10 64 0x2430).write GP.rdx 64 4
  let mem := ByteMap.empty.install sp (Codec.emit base 8).toArray true true false
  {machine := {core := {pc := imports.alloc,regs,mem}}}

def rt : Heap.Runtime := ⟨[⟨sp-4096,4104⟩,tls.block],0x2430,policy⟩

theorem allocated : (Heap.invoke rt .alloc entry).isSome = true := by decide +kernel

-- Neither a stuck import nor a provider that clobbers the static
-- chain can satisfy even the first admitted call of the contract.
theorem unavailable : ¬ Heap.Contract rt (fun _ _ _ => False) := by
  intro h
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp allocated
  obtain ⟨_,bad⟩ := (h .alloc entry _ ok).1
  exact bad

theorem clobbered : ¬ Heap.Contract rt (fun _ _ y => y.machine.core.regs.read GP.r10 = some 0) := by
  intro h
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp allocated
  obtain ⟨⟨y,bad⟩,all⟩ := h .alloc entry _ ok
  cases all y bad
  have eq := (Heap.invoked ok).2.2.1
  change out.machine.core.regs.read GP.r10 = some 0 at bad
  rw [bad] at eq
  contradiction

def missing :=
  (Heap.invoke {rt with policy := fun _ _ => none} .alloc entry).isNone &&
    (Heap.invoke {rt with tls := 0} .alloc entry).isNone &&
    (Heap.invoke rt .realloc entry).isNone &&
    !({imports with alloc := imports.free}).valid ⟨base,32⟩ ⟨imports.pool,10⟩

def collision :=
  let reserved := [Area.mk base 256,⟨sp-4096,4104⟩,tls.block,⟨0x30001,8⟩,
    ⟨imports.pool,12⟩] ++ Heap.services imports
  let alloc := Heap.change reserved memory [old] ⟨.alloc,⟨0,0⟩,32⟩
  [base-16,sp-8,0x2430,0x30000,imports.pool,imports.realloc,old.ptr,old.ptr-16,1,2^64-16].all
    (fun p => (alloc p).isNone) && (Heap.change [] memory [old] request old.ptr).isNone

def input : Values := fun
  | .slot 0 => some (.buffer (.word 8) 0 (fun _ => .word 123))
  | .reg 0 => some (.word 0)
  | .reg 1 => some (.text [])
  | _ => none

def initial : Config := (.run ⟨0,⟨0,0,input⟩,[]⟩,{memory := .empty})

def program (xs : List Action) : Program := ⟨0,[],block 0 0 xs⟩

def afterDrop :=
  let p := program [.drop 0,.bufLen 2 0 (.word 8)]
  (Storage.dispatched p initial).any fun i =>
    (Storage.dispatched p i).isNone && !Heap.droppable (program [.drop 0,.drop 0]) i ⟨0,0,1⟩

def guardFailure (c : Check) :=
  let p := fun mode => program [.guard c mode]
  (Storage.dispatched (p .checked) initial).any (fun i => decide (observe i = some (.trap 3))) &&
    (sourceStep (p .proved) initial).any (fun i => i.1 matches .stop _ (.proofGap _)) &&
    (Storage.dispatched (p .proved) initial).isNone

def bounds :=
  guardFailure (.bufGet 2 0 0 8) && guardFailure (.bufSet 0 0 0 8) && guardFailure (.strByte 2 1 0)

def emptyPop := guardFailure (.bufPop 2 0 8)

def removed :=
  let k := Oath.BIR.Generic.Site.mk 0 0 0
  let ops := [Heap.indexed k .proved false 0 24 32 8,Heap.indexed k .proved true 0 24 32 8,
    Heap.popLast k .proved 0 32 8,Heap.indexed k .proved false 40 24 32 8]
  ops.all Storage.noBranch && !Storage.noBranch (Heap.popLast k .checked 0 32 8) &&
    !Storage.noBranch (Heap.indexed k .checked true 0 24 32 8)

theorem descriptors :
    Heap.vector.size = 24 ∧ Heap.string.size = 16 ∧ growth = true ∧ exhausted = true ∧
      removed = true ∧ Heap.prologueKey 0 1 ≠ .localAt ⟨0,0,0⟩ 1 := by decide +kernel

-- Both alternative streams decode, including a rel32 retargeted to a
-- different installed service. The original symbolic row rejects them.
def changed (call : Bool) :=
  let code := fun kind size => [Heap.serviceCall kind,Part.fixed (Storage.access true size 2 1 0)]
  let orig := code .alloc 4
  let alt := if call then code .realloc 4 else code .alloc 1
  (Heap.assemble imports base [] orig).any fun a =>
    (Heap.assemble imports base [] alt).any fun b =>
      !reads a.listing.symbols base orig b.lines && decide (a.listing.bytes ≠ b.listing.bytes)

end Checks.X64Heap
