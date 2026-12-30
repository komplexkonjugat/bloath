import Oath.Ground.Ledger
import Oath.X64.SharedComplete
import Oath.X64.LLVM.Calls.Validate
import Oath.X64.LLVM.Loops.Validate

/- A shared object request selects one linked root. The BIR export
   field, not a symbol proposed alongside the ELF, identifies it.
   The structural ABI always exposes this root as blood_entry. -/
namespace Oath.X64.LLVM.Fallback
open Oath.BIR.Generic.V31 (decodeModule)
open Ground
open GroundGate (Key Leaf Pair Route)
open Structural
set_option backward.match.sparseCases false

structure Subject where
  leaf : Leaf
  name : String
  image : BIR.Generic.V31.Module

def Subject.bir (s : Subject) := s.leaf.release.candidate
def Subject.symbol (s : Subject) := ascii s.name

def checkedPair (p : Pair) := BIR.Generic.Batch.validate p.requests p.original p.candidate

def resolve (k : Key) : Option Subject := do
  let l ← k.leaves.head?
  let name ← k.exports.head?
  let m ← decodeModule l.release.candidate
  let f ← m.frames.find? (·.fn.id == m.entry)
  Option.guard (fun _ => GroundGate.ready k && checkedPair l.verified && checkedPair l.release &&
    decide (k.profile = GroundGate.linux ∧ k.toolchain ≠ [] ∧ k.installation ≠ [] ∧
      k.leaves = [l] ∧ k.exports = [name] ∧ name ≠ "" ∧
      m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.linux.name ∧
      f.fn.tail.exportName = some ((ascii name).map UInt8.toNat))) ⟨l,name,m⟩

structure Bound (k : Key) (s : Subject) : Prop where
  ready : GroundGate.ready k = true
  verified : checkedPair s.leaf.verified = true
  release : checkedPair s.leaf.release = true
  profile : k.profile = GroundGate.linux
  pin : k.toolchain ≠ []
  contract : k.installation ≠ []
  leaves : k.leaves = [s.leaf]
  exports : k.exports = [s.name]
  name : s.name ≠ ""
  decoded : decodeModule s.bir = some s.image
  linux : s.image.abi = .library ∧ s.image.target = BIR.Opt.Release.Platform.linux.name
  entry : ∃ f ∈ s.image.frames, f.fn.id = s.image.entry ∧
    f.fn.tail.exportName = some (s.symbol.map UInt8.toNat)

theorem resolved (ok : resolve k = some s) : Bound k s := by
  simp only [resolve,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,read,f,hit,rfl,⟨⟨ready,a⟩,b⟩,profile,pin,contract,ls,ns,n,lib,target,ex⟩ := ok
  have root := List.find?_some hit
  exact ⟨ready,a,b,profile,pin,contract,ls,ns,n,read,⟨lib,target⟩,f,
    List.mem_of_find?_eq_some hit,Nat.eq_of_beq_eq_true root,ex⟩

-- Recovered physical coordinates do not authorize an edit. The
-- consumer's source gate must cover both domains, including Wide writes.
def Preserves (s : Subject) :=
  ∀ host target, GroundGate.Authorized s.leaf.verified host →
    GroundGate.Authorized s.leaf.release target →
    GroundGate.Preserved s.leaf.verified host ∧ GroundGate.Preserved s.leaf.release target

theorem Bound.preserved (h : Bound k s) : Preserves s :=
  fun _ _ verified release =>
    ⟨BIR.Generic.Batch.sound h.verified verified.2,BIR.Generic.Batch.sound h.release release.2⟩

-- Each validator reconstructs its instruction inventory. A present
-- index is compared within the corresponding validator. No index is
-- passed to the shared object assembler or its independent reader.
def fast (k : Key) (elf : Bytes) (h : Option Hint) :=
  (resolve k).any fun s =>
    LLVM.validate s.bir elf s.symbol h || Loops.validate s.bir elf s.symbol h ||
    Calls.validate s.bir elf s.symbol h

def emit (k : Key) : Option (Bytes × Unit) := do
  let s ← resolve k
  return (← DSO.emitElf s.image,())

def structural (k : Key) (elf : Bytes) (_ : Unit) :=
  (resolve k).any fun s => DSO.validate s.image elf

abbrev Offer := GroundFallback.Offer Bytes (Option Hint)
abbrev SourceGate := Key → Bool

def driver (source : SourceGate) : GroundFallback.Driver Bytes (Option Hint) Unit :=
  ⟨source,fast,emit,structural⟩

def build (source : SourceGate) (k : Key) (offer : Offer) :=
  GroundFallback.route (driver source) k offer

theorem automatic (yes : source k = true) (miss : offer k = some (elf,h))
    (decline : fast k elf h = false) :
    build source k offer = build source k (fun _ => none) := by
  apply GroundFallback.noCarry
  · simp [GroundFallback.due,GroundFallback.optimized,driver,yes,miss,decline]
  · simp [GroundFallback.due,GroundFallback.optimized,driver,yes]

-- The support and well-formedness tests concern only the frozen module.
-- No optimized output, replay, or candidate structural file is assumed.
theorem coverage (source : SourceGate) (k : Key) :
    (∀ offer, ∃ r b, (build source k offer).output = some (r,b)) ↔
      source k = true ∧ ∃ s, resolve k = some s ∧ DSO.Supported s.image ∧ DSO.WellFormed s.image := by
  unfold build
  rw [GroundFallback.coverage]
  constructor
  · rintro ⟨yes,b,_,hit,_⟩
    change emit k = some _ at hit
    obtain ⟨s,h,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,out,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨yes,s,h,DSO.exact_domain.mp (Option.isSome_iff_exists.mpr ⟨_,out⟩)⟩
  · rintro ⟨yes,s,h,support,wf⟩
    obtain ⟨elf,out,ok,_⟩ := DSO.complete support wf
    refine ⟨yes,elf,(),?_,?_⟩
    · change emit k = some _
      rw [emit,h]; simp only [bind,Option.bind,out]; rfl
    · change structural k elf () = true
      rw [structural,h]; exact ok

end Oath.X64.LLVM.Fallback
