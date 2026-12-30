import Oath.Ground.Ledger
import Oath.Wasm.LLVM.Optimized.Sound
import Oath.Wasm.LLVM.Fallback.Fold

/- A delivery unit selects one named root of its linked library. The
   consumer fixes the baseline, trap identity and memory permissions
   before the producer runs. Only the canonical key reaches the emitter.
   The module may contain additional, unselected LLVM siblings. -/
namespace Oath.Wasm.LLVM.Fallback
open Ground
open GroundGate (Key Leaf Pair)
open Structural
open BIR.Generic.V31 (decodeModule)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Subject where
  leaf : Leaf
  name : String
  image : BIR.Generic.V31.Module

def Subject.symbol (s : Subject) := s.name.toUTF8.data.toList.map UInt8.toNat
def Subject.bir (s : Subject) := s.leaf.release.candidate
def checkedPair (p : Pair) := BIR.Generic.Batch.validate p.requests p.original p.candidate

def resolve (k : Key) : Option Subject := do
  let l ← k.leaves.head?
  let name ← k.exports.head?
  let m ← decodeModule l.release.candidate
  let s := Subject.mk l name m
  let f ← m.frames.find? (·.fn.id == m.entry)
  Option.guard (fun _ => GroundGate.ready k && checkedPair l.verified && checkedPair l.release &&
    decide (k.profile = GroundGate.wasm ∧ k.toolchain ≠ [] ∧ k.installation ≠ [] ∧
      k.leaves = [l] ∧ k.exports = [name] ∧ name ≠ "" ∧
      m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.web.name ∧
      (m.frames.filter (·.fn.id == m.entry)).length = 1 ∧ f.fn.tail.exportName = some s.symbol)) s

structure Bound (k : Key) (s : Subject) : Prop where
  ready : GroundGate.ready k
  verified : checkedPair s.leaf.verified
  release : checkedPair s.leaf.release
  profile : k.profile = GroundGate.wasm
  pin : k.toolchain ≠ []
  contract : k.installation ≠ []
  leaves : k.leaves = [s.leaf]
  exports : k.exports = [s.name]
  name : s.name ≠ ""
  decoded : decodeModule s.bir = some s.image
  web : s.image.abi = .library ∧ s.image.target = BIR.Opt.Release.Platform.web.name
  unique : (s.image.frames.filter (·.fn.id == s.image.entry)).length = 1
  entry : ∃ f ∈ s.image.frames, f.fn.id = s.image.entry ∧ f.fn.tail.exportName = some s.symbol

theorem resolved (ok : resolve k = some s) : Bound k s := by
  simp only [resolve,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,read,f,hit,rfl,⟨⟨ready,a⟩,b⟩,profile,pin,contract,ls,ns,n,lib,target,eq,ex⟩ := ok
  have root := List.find?_some hit
  exact ⟨ready,a,b,profile,pin,contract,ls,ns,n,read,⟨lib,target⟩,eq,f,
    List.mem_of_find?_eq_some hit,Nat.eq_of_beq_eq_true root,ex⟩

def Preserves (s : Subject) :=
  ∀ host web, GroundGate.Authorized s.leaf.verified host →
    GroundGate.Authorized s.leaf.release web →
    GroundGate.Preserved s.leaf.verified host ∧ GroundGate.Preserved s.leaf.release web

theorem Bound.preserved (h : Bound k s) : Preserves s :=
  fun _ _ verified release =>
    ⟨BIR.Generic.Batch.sound h.verified verified.2,BIR.Generic.Batch.sound h.release release.2⟩

inductive Permission where
  | clean
  | area (a : Loops.Area)
  | memory (p : Optimized.Policy)

structure Baseline where
  bytes : Bytes
  physical : Nat := 0
  pointer : Bytes := []
  base : Nat := 0
  permission : Permission := .clean

abbrev Lookup := Key → Option Baseline
abbrev Offer := GroundFallback.Offer Bytes (Option Sidecar)
abbrev SourceGate := Key → Bool

def Baseline.target (a : Baseline) (s : Subject) : Target := ⟨s.symbol,a.physical,a.pointer,a.base⟩
def Baseline.scalar (a : Baseline) (s : Subject) : Job :=
  ⟨a.bytes,[⟨a.target s,s.leaf.release⟩]⟩
def Baseline.loops (a : Baseline) (s : Subject) (area : Loops.Area) : Loops.Job :=
  ⟨a.bytes,[⟨a.target s,s.leaf.release,area⟩]⟩
def Baseline.optimized (a : Baseline) (s : Subject) (p : Option Optimized.Policy) : Optimized.Job :=
  ⟨a.bytes,[⟨a.target s,s.leaf.release,p⟩]⟩

-- A reserved interval, owner or cyclic policy cannot be dropped on a
-- second attempt. Only the default closed ABI admits all three checks.
def Baseline.validate (a : Baseline) (s : Subject) (bs : Bytes) (h : Sidecar) :=
  match a.permission with
  | .clean => (a.scalar s).check bs h || (a.loops s Loops.clean).check bs h ||
      (a.optimized s none).check bs h
  | .area area => (a.loops s area).check bs h
  | .memory p => (a.optimized s (some p)).check bs h

def fast (lookup : Lookup) (k : Key) (bs : Bytes) (hint : Option Sidecar) :=
  (resolve k).any fun s => (lookup k).any fun a =>
    (hints [a.target s] bs).any fun h =>
      hint.all (fun claimed => decide (claimed = h)) && a.validate s bs h

inductive Method where
  | cfg | registers | heap | fold
  deriving DecidableEq

def methods : List Method := [.cfg,.registers,.heap,.fold]

def selection (s : Subject) : Method → Option Complete.Selection
  | .cfg => some ⟨[(s.image.entry,s.symbol)],[],[],pageSize⟩
  | .registers => some ⟨[],[(.registers,s.image.entry,s.symbol)],[],pageSize⟩
  | .heap => some ⟨[],[(.heap,s.image.entry,s.symbol)],[],pageSize⟩
  | .fold => none

def compile (s : Subject) (m : Method) :=
  match selection s m with
  | some sel => Complete.compile s.bir sel
  | none => Complete.Fold.emit s.image s.symbol

def accept (s : Subject) (m : Method) (bs : Bytes) :=
  match selection s m with
  | some sel => Complete.accept s.bir sel bs
  | none => Complete.Fold.check s.image s.symbol bs

theorem binding : accept s m bs ↔ compile s m = some bs := by
  unfold accept compile
  cases selection s m
  · exact Complete.Fold.binding
  · exact Complete.binding

def choose (s : Subject) : List Method → Option (Bytes × Method)
  | [] => none
  | m::ms => match compile s m with
    | some bs => some (bs,m)
    | none => choose s ms

def emit (k : Key) : Option (Bytes × Method) := (resolve k).bind (choose · methods)
def structural (k : Key) (bs : Bytes) (m : Method) :=
  (resolve k).any fun s => accept s m bs

def driver (source : SourceGate) (lookup : Lookup) :
    GroundFallback.Driver Bytes (Option Sidecar) Method :=
  ⟨source,fast lookup,emit,structural⟩

def build (source : SourceGate) (lookup : Lookup) (k : Key) (offer : Offer) :=
  GroundFallback.route (driver source lookup) k offer

theorem automatic {lookup : Lookup} (yes : source k = true) (miss : offer k = some (bs,h))
    (decline : fast lookup k bs h = false) :
    build source lookup k offer = build source lookup k (fun _ => none) := by
  apply GroundFallback.noCarry
  · simp [GroundFallback.due,GroundFallback.optimized,driver,yes,miss,decline]
  · simp [GroundFallback.due,GroundFallback.optimized,driver,yes]

theorem chosen (ok : choose s ms = some (bs,m)) : m ∈ ms ∧ compile s m = some bs := by
  induction ms with
  | nil => contradiction
  | cons a ms ih =>
    rw [choose] at ok
    split at ok
    · cases ok; exact ⟨.head _,by assumption⟩
    · exact ⟨.tail _ (ih ok).1,(ih ok).2⟩

theorem available (mem : m ∈ ms) (h : compile s m = some bs) :
    ∃ b t, choose s ms = some (b,t) := by
  induction ms with
  | nil => contradiction
  | cons a ms ih =>
    rw [choose]
    split
    · exact ⟨_,_,rfl⟩
    · next no =>
      rcases List.mem_cons.mp mem with rfl|tail
      · rw [no] at h; contradiction
      · exact ih tail

-- Layout and checked source rows are enough for coverage. No condition
-- on a proposed binary, its hints, or even producer availability.
def Supported (s : Subject) (m : Method) :=
  match selection s m with
  | some sel => ∃ p d, Complete.readProgram s.bir sel = some p ∧ Complete.Supported p d
  | none => Complete.Fold.signature s.image s.symbol ∧ ∃ g,
      Complete.Fold.lower s.image.image.code s.image.entry = some g ∧
      g.valid s.image.image.code ∧ g.well s.symbol

theorem support : Supported s m ↔ ∃ bs, compile s m = some bs := by
  unfold Supported compile
  cases selection s m with
  | some sel =>
    constructor
    · rintro ⟨p,d,read,h⟩
      change ∃ bs, Complete.compile s.bir sel = some bs
      rw [Complete.compile,read,Option.bind_eq_bind,Option.bind_some]
      exact ⟨_,(Complete.completeness h).1⟩
    · rintro ⟨bs,ok⟩
      obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨d,h,_⟩ := Complete.emitted h
      exact ⟨p,d,read,h⟩
  | none =>
    constructor
    · rintro ⟨sig,g,low,valid,well⟩
      exact ⟨_,Option.map_eq_some_iff.mpr ⟨g,by
        simp only [Complete.Fold.build,sig,low,valid,well,bind,Option.bind,guard,ite_true]; rfl,rfl⟩⟩
    · rintro ⟨bs,ok⟩
      obtain ⟨g,b,_⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨sig,_,rest⟩ := Complete.Fold.built b
      obtain ⟨_,b⟩ := Structural.guarded b
      obtain ⟨_,low,b⟩ := Option.bind_eq_some_iff.mp b
      obtain ⟨_,eq⟩ := Structural.guarded b
      cases eq
      exact ⟨sig,g,low,rest⟩

theorem coverage (source : SourceGate) (lookup : Lookup) (k : Key) :
    (∀ offer, ∃ r b, (build source lookup k offer).output = some (r,b)) ↔
      source k = true ∧ ∃ s, resolve k = some s ∧ ∃ m ∈ methods, Supported s m := by
  unfold build
  rw [GroundFallback.coverage]
  constructor
  · rintro ⟨yes,b,m,hit,_⟩
    change emit k = some _ at hit
    obtain ⟨s,read,ok⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨yes,s,read,m,(chosen ok).1,support.mpr ⟨b,(chosen ok).2⟩⟩
  · rintro ⟨yes,s,read,m,mem,h⟩
    obtain ⟨_,compiled⟩ := support.mp h
    obtain ⟨b,t,ok⟩ := available mem compiled
    exact ⟨yes,b,t,Option.bind_eq_some_iff.mpr ⟨s,read,ok⟩,
      (Option.any_eq_true ..).mpr ⟨s,read,binding.mpr (chosen ok).2⟩⟩

end Oath.Wasm.LLVM.Fallback
