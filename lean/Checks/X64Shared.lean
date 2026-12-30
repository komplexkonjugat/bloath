import Oath.X64.SharedComplete

namespace Checks.X64Shared
open Oath.X64 Oath.X64.Structural Oath.X64.Structural.DSO
set_option backward.match.sparseCases false

-- Locations in the ELF file, independent of the offsets used in the
-- reader. In particular st_value is the link VA, not the file position.
theorem fields (ok : emitElf m = some elf) :
    elf[16]? = some 3 ∧ elf[180]? = some 5 ∧ elf[0x268]? = some 0xe0 := by
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp only [DSO.indexed,cursor]
  exact ⟨rfl,rfl,rfl⟩

theorem first (ok : emitElf m = some elf) : elf[0x1fe0]? = some 0xf3 := by
  obtain ⟨⟨_,_⟩,src,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have c := compiled src
  have bytes := (entries c.capacity c.pool).1
  rw [slice_list,capacity c.capacity c.pool,ite_eq_left (by decide)] at bytes
  have same := Array.toList_inj.mpr (Option.some.inj bytes)
  rw [List.toList_toArray,List.toList_toArray] at same
  have front (bs : Octets) : bs.head? = (bs.take 32).head? := by cases bs <;> rfl
  rw [DSO.indexed,front,same]
  rfl

theorem replace (ok : emitElf m = some elf) (read : elf[i]? = some x) (ne : y ≠ x) :
    ¬ ValidatorAccepts m (elf.setIfInBounds i y) := by
  obtain ⟨pos,rfl⟩ := Array.getElem?_eq_some_iff.mp read
  rw [Array.setIfInBounds, dite_eq_left pos]
  exact byte_change ok pos ne

-- Valid, equal-size replacements. An inverted guard changes who can
-- enter the function. Four NOPs in place of VMULSS leave a signaling
-- input unquieted, even with a multiplier of exactly one.
def bypass :=
  let dest := Label.leave 1
  let ls := [(dest,bodyPC)]
  let other : Octets := [0x0f,0x84,0xfa,0xff,0xff,0xff]
  let expected := [Part.rel (.cc 5) dest]
  checkStream ls expected [0x0f,0x85,0xfa,0xff,0xff,0xff] &&
    (Numeric.decode bodyPC other).isSome && !checkStream ls expected other

def elision :=
  let other := List.replicate 4 (0x90 : UInt8)
  let expected := [Numeric.alu .f32 18]
  let sn := 0x7f800042
  let result := Neutral.mulOne.result .f32 sn
  checkStream [] expected [0xc5,0xfa,0x59,0xc1] &&
    (Numeric.decode bodyPC other).isSome && !checkStream [] expected other &&
    !Numeric.allowed .f32 result sn && Numeric.allowed .f32 result 0x7fc00042

def thread : DSO.Thread := ⟨0x9000,0x8fe0⟩
def sp := 0x100008
def stop := 0x7654

-- Nonzero saved jump pointer and stale code, negative TPOFF64, and
-- a distinct return PC outside every LOAD.
def install (m : ByteMap) (active := false) :=
  let m := m.install (got+24) (q (2^64-32) ++ q poolPC).toArray true false false
  let m := m.install thread.fs (q thread.fs).toArray true false false
  let m := m.install thread.base (d 5 ++ d active.toNat ++ q 123 ++ q 0).toArray true true false
  m.install sp (q stop).toArray true true false

def sample (pc : Nat) (active := false) : Machine :=
  let m := ByteMap.empty.install (sp-16) (zero 16).toArray true true false
  let m := (install m active).install tlsPC resolver.toArray true false true
  let m := m.install lastPC lastCode.toArray true false true
  let mem := m.install entryPC wrapper.toArray true false true
  {core := {pc,mem,regs := Regs.zero.write GP.rsp 64 sp}}

def ready := (boot thread (sample entryPC)).isSome &&
  (getter thread (sample lastPC)).any (fun s => decide (s.core.regs.read GP.rax = some 5))

theorem entry_and_getter : ready = true := by decide +kernel

def pending :=
  let s := sample entryPC true
  (boot thread s).isNone && (steps thread.fs s 15).any fun out =>
    SysV.returned s out && decide (out.core.regs.read GP.rax = some 0 ∧
      out.core.regs.read GP.rdx = some 5 ∧ SysV.Result.xmm0.read out 64 = some 0 ∧
      thread.slots.read out.core.mem = some ⟨123,true,5⟩)

end Checks.X64Shared
