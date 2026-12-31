import Oath.X64.SharedCall

/- Structural completeness concerns the selected source, its lowering,
   the complete immutable object, and the independent validators. It
   does not assert termination, resource availability, or correctness
   of the system loader. Trace refinement retains the prefix invariants
   for each fragment. Finite invocations can also be checked directly. -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Generic
set_option backward.match.sparseCases false

def mapped (p : Plan) (t : Numeric.Binary) (mem : ByteMap) :=
  decide (mem.window 0x2000 services.length = services ∧ mem.window lastPC lastCode.length = lastCode ∧
    mem.window entryPC wrapper.length = wrapper ∧
    mem.window bodyPC t.listing.bytes.length = t.listing.bytes) &&
    Heap.readOnly mem poolPC p.pool

def check (m : V31.Module) (elf : Bytes) (a : Call) : Option Result := do
  guard (validate m elf)
  let pair ← compile m
  guard (mapped pair.1 pair.2 a.caller.core.mem)
  invoke pair.1 pair.2 a

structure Correspondence (m : V31.Module) (elf : Bytes) (p : Plan) (t : Numeric.Binary) : Prop where
  source : Compiled m p t
  rows : Rows m p t
  main : decodeElf elf name = some (image t.listing.bytes p.pool entry wrapper mainWalk)
  getter : decodeElf elf lastName = some (image t.listing.bytes p.pool last lastCode lastWalk)
  code : (elf.extract 0x2000 (0x2000+extent p.asm)).toList = t.listing.bytes
  data : (elf.extract 0x5000 (0x5000+p.pool.length)).toList = p.pool
  fetch : ∀ mem : ByteMap, mapped p t mem = true → ∀ l ∈ t.pieces, Numeric.Present mem l
  paths : ∀ (a : Call) start out, p.entry.valid .linux a.args = true → p.inputs a = true →
    Entered a.thread a.caller start → Returns p t a start out →
    ∃ r, r.out = out ∧ Observation p t a start r
  calls : ∀ a r, check m elf a = some r →
    mapped p t a.caller.core.mem = true ∧ Invocation p t a r

def Corresponds (m : V31.Module) (elf : Bytes) := ∃ p t, Correspondence m elf p t

variable {m : V31.Module} {p : Plan} {t : Numeric.Binary} {elf : Bytes}

theorem fetch (c : Compiled m p t) (h : mapped p t mem = true) :
    ∀ l ∈ t.pieces, Numeric.Present mem l := by
  have hit := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2
  exact fun _ inText => c.encoding.partition.fetch
    (ByteMap.window_exec (hit.trans (List.append_nil _).symm)) inText

theorem checked (ok : check m elf a = some r) :
    ValidatorAccepts m elf ∧ ∃ q code, compile m = some (q,code) ∧
      mapped q code a.caller.core.mem = true ∧ Invocation q code a r := by
  simp only [check,guard] at ok
  split at ok <;> try contradiction
  next valid =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pair,src,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next loaded =>
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨valid,pair.1,pair.2,src,loaded,invoked run⟩
    · cases ok

theorem corresponds (ok : emitElf m = some elf) : Corresponds m elf := by
  obtain ⟨⟨p,t⟩,src,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have c := compiled src
  obtain ⟨main,other⟩ := roundtrip c.capacity c.pool
  obtain ⟨_,_,code,data⟩ := spans c.capacity c.pool
  rw [c.size] at code
  refine ⟨p,t,c,rows c,main,other,code,data,fun _ => fetch c,
    fun _ _ _ _ input _ => reflect input,?_⟩
  intro a r h
  obtain ⟨_,_,_,same,rest⟩ := checked h
  cases Option.some.inj (src.symm.trans same)
  exact rest

/-- Obligation 3. No candidate bytes, successful decoding, invocation
    trace, proof of termination or target execution is an input. -/
theorem complete (support : Supported m) (wf : WellFormed m) :
    ∃ elf, emitElf m = some elf ∧ ValidatorAccepts m elf ∧ Corresponds m elf := by
  obtain ⟨elf,ok⟩ := Option.isSome_iff_exists.mp (exact_domain.mpr ⟨support,wf⟩)
  exact ⟨elf,ok,validation_iff.mpr ok,corresponds ok⟩

def emit (bir : BIR.Generic.V31.Bytes) : Option Bytes := do
  emitElf (← BIR.Generic.V31.decodeModule bir)

theorem wire (ok : emit bir = some elf) :
    ∃ m, BIR.Generic.V31.decodeModule bir = some m ∧ Supported m ∧ WellFormed m ∧
      ValidatorAccepts m elf ∧ Corresponds m elf := by
  obtain ⟨m,read,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,wf⟩ := exact_domain.mp (Option.isSome_iff_exists.mpr ⟨_,out⟩)
  exact ⟨m,read,s,wf,validation_iff.mpr out,corresponds out⟩

end Oath.X64.Structural.DSO
