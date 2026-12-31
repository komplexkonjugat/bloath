import Oath.X64.LLVM.Loops.Elimination

/- Full architectural prefixes, including the services between CALL
   and the next fetch. There is no global instruction count hypothesis.
   The stack premise applies before the first instruction and therefore
   also to calls which will fail their source precondition. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic (Config Wide Execution)
open Oath.BIR.Generic renaming V31.Bytes → BIRBytes
open Oath.Ground (Path Eventually must)
open Arch
open Replay (Host)
set_option backward.match.sparseCases false

structure Certificate where
  source : BIR.Generic.V31.Module
  image : Target.Image
  interface : Interface
  clean : Loop
  stale : Loop

def check (bir : BIRBytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :
    Option Certificate := do
  let m ← BIR.Generic.V31.decodeModule bir
  let g ← signature m name
  let e ← Target.read elf name
  let clean ← certify m g e false
  let stale ← certify m g e true
  Option.guard (fun _ => integerCode m.image.code && sidecar.all (fun h => decide (h = hint e)))
    ⟨m,e,g,clean,stale⟩

def validate (bir : BIRBytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :=
  (check bir elf name sidecar).isSome

def Certificate.loop (c : Certificate) (flag : Bool) := if flag then c.stale else c.clean
def Certificate.entry (c : Certificate) (name : Octets) (b : World) (xs : List Nat) (mode : BIR.Mode) :=
  (c.interface.exported c.source.entry name).start (c.interface.args b.arg xs) mode

structure Checked (bir : BIRBytes) (elf : Bytes) (name : Octets) (c : Certificate) : Prop where
  decoded : BIR.Generic.V31.decodeModule bir = some c.source
  signature : Loops.signature c.source name = some c.interface
  file : Target.read elf name = some c.image
  cuts : ∀ flag, certify c.source c.interface c.image flag = some (c.loop flag)
  integer : integerCode c.source.image.code = true

variable {bir : BIRBytes} {elf : Bytes} {name : Octets} {sidecar : Option Hint} {c : Certificate}
  {b : World} {h : Host} {xs : List Nat}

theorem checked (ok : check bir elf name sidecar = some c) :
    Checked bir elf name c ∧ ∀ u, sidecar = some u → regenerate elf name = some u := by
  simp only [check,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true] at ok
  obtain ⟨m,decode,g,sg,e,file,f,clean,t,stale,rfl,int,extra⟩ := ok
  refine ⟨⟨decode,sg,file,fun flag => ?_,int⟩,?_⟩
  · cases flag
    · exact clean
    · exact stale
  · rintro u rfl
    have eq : u = hint e := of_decide_eq_true extra
    rw [regenerate,file,eq]; rfl

theorem no_authority (ok : check bir elf name sidecar = some c) : check bir elf name = some c := by
  have v := (checked ok).1
  simp only [check,bind,Option.bind,v.decoded,v.signature,v.file,v.cuts,v.integer]
  rfl

def Enabled (b : World) (h : Host) (s : Replay.State) :=
  ∃ q, Step b.image h s q ∧ ∃ l, Fetched b.image s l ∧
    ∀ m, s.cpu.Step m → finish b.image h l {s with cpu := m} = some q

def Agrees (p : BIR.Generic.Code) (i : Config) (mode : BIR.Mode) (b : World)
    (h : Host) (a : ABI) (s : Replay.State) :=
  ∃ o t reason w n, Returned b h a s.cpu o ∧ Source.sees mode (.stop t reason,w) o ∧
    Path (Wide p) i n (.stop t reason,w) ∧ Execution p i reason

-- This generalizes the scalar fixed-budget contract to unbounded loops.
structure Arch.Refines (c : Certificate) (name : Octets) (b : World) (h : Host) (xs : List Nat)
    (mode : BIR.Mode) : Prop where
  arguments : (c.interface.exported c.source.entry name).valid .linux (c.interface.args b.arg xs) = true
  authorized : Authorized c.source.image.code (c.entry name b xs mode)
  probes : ∀ n s, Path (Step b.image h) {cpu := b.start} n s →
    ∃ z, Path (ProbedStep b.sp b.image h (bottom b.image)) ({cpu := b.start},0) n (s,z) ∧
      ∀ q, Step b.image h s q → ∃ w, ProbeEdge b.sp b.image (bottom b.image) s q z w
  prefixes : ∀ n s, Path (Step b.image h) {cpu := b.start} n s →
    Framed b (bottom b.image) s ∧ (s.done = false → Enabled b h s) ∧
      ∃ k j, Path (Wide c.source.image.code) (c.entry name b xs mode) k j ∧
        Linked b h c.source.entry c.interface.abi mode (c.loop b.stale)
          (c.interface.seed b.image b.stale) s j
  paths : ∀ n s, Path (Step b.image h) {cpu := b.start} n s → s.done = true →
    Agrees c.source.image.code (c.entry name b xs mode) mode b h c.interface.abi s
  live : ∀ why, Execution c.source.image.code (c.entry name b xs mode) why →
    Eventually (must (Step b.image h)) (fun s => s.done = true) {cpu := b.start}
  divergence : Infinite (Step b.image h) {cpu := b.start} ↔
    Infinite (Wide c.source.image.code) (c.entry name b xs mode)

theorem refinement (ok : Checked bir elf name c) (image : b.image = c.image)
    (init : Installed b h c.interface.abi) (safe : Safe b (bottom b.image) b.start.core.mem)
    (domain : Domain c.interface b (bottom b.image) xs) (mode : BIR.Mode) :
    Arch.Refines c name b h xs mode := by
  have cert := ok.cuts b.stale
  rw [← image] at cert
  obtain ⟨lo,body,first⟩ := certified cert
  have v : Verified b h c.source.image.code c.source.entry c.interface.abi (c.loop b.stale)
      (c.interface.seed b.image b.stale) :=
    ⟨⟨_,_,ok.file.trans (congrArg some image.symm)⟩,init.host,first,body⟩
  have start : AtMark b h c.source.entry c.interface.abi mode (c.loop b.stale)
      (c.interface.seed b.image b.stale) {cpu := b.start} (c.entry name b xs mode) 0 := by
    refine .inl ⟨entry_ok (signature_ok ok.signature).2.1 init (lo.symm ▸ domain)
      (lo.symm ▸ safe) _ _ _,?_⟩
    unfold Interface.seed
    cases c.interface.view <;> rfl
  have r : Linked b h c.source.entry c.interface.abi mode (c.loop b.stale)
      (c.interface.seed b.image b.stale) {cpu := b.start} (c.entry name b xs mode) := ⟨0,start⟩
  refine ⟨domain.valid ..,v.authorized r,?_,?_,?_,fun _ => v.terminates r,v.diverges ok.integer r⟩
  · intro n s path
    exact lo ▸ v.probes start path
  · intro n s path
    obtain ⟨k,j,src,after,_⟩ := Ground.track (v.link mode) r path
    change Linked .. at after
    refine ⟨lo ▸ after.framed,?_,k,j,widen src,after⟩
    intro live
    obtain ⟨q,_,_,step,_⟩ := v.next after live
    exact ⟨q,step.enabled⟩
  · intro n s path done
    obtain ⟨k,j,src,after,_⟩ := Ground.track (v.link mode) r path
    change Linked .. at after
    obtain ⟨_,_,o,returned,seen⟩ := after.exit done
    obtain ⟨t,why,w,rfl⟩ := observed seen
    exact ⟨o,t,why,w,k,returned,seen,widen src,completed src .done⟩

structure Correspondence (bir : BIRBytes) (elf : Bytes) (name : Octets) (c : Certificate) :
    Prop extends Checked bir elf name c where
  canonical : BIR.Generic.V31.decode bir = some c.source.image
  linux : c.source.abi = .library ∧ c.source.target = BIR.Opt.Release.Platform.linux.name
  exportField : ∃ f ∈ c.source.frames, f.fn.id = c.source.entry ∧
    f.fn.tail.exportName = some (name.map UInt8.toNat) ∧
    BIR.Opt.Release.exportAt c.source (c.source.entry,name.map UInt8.toNat) =
      some (c.interface.exported c.source.entry name) ∧
    ∃ t, BIR.Generic.V31.nth c.source.types f.fn.result = some (.number t) ∧ t.bits = c.interface.width
  bound : Target.Bound elf name c.image.elf
  isolated : ∀ s ∈ c.image.elf.exports, s.name ≠ name →
    apart c.image.elf.entry.value c.image.elf.entry.size s.value s.size = true
  complete : Stream.Partition c.image.elf.entry.value c.image.elf.body.toList c.image.lines
  getter : c.image.getter = some ()
  valid : c.interface.abi.valid = true
  architectural : ∀ b h xs, b.image = c.image → Installed b h c.interface.abi →
    Safe b (bottom b.image) b.start.core.mem → Domain c.interface b (bottom b.image) xs →
    ∀ mode, Arch.Refines c name b h xs mode

theorem sound (ok : check bir elf name sidecar = some c) : Correspondence bir elf name c := by
  have v := (checked ok).1
  obtain ⟨valid,_,abi,linux,field⟩ := signature_ok v.signature
  obtain ⟨_,bound,part,_,getter⟩ := Target.decoded v.file
  exact ⟨v,Option.map_eq_some_iff.mpr ⟨_,v.decoded,rfl⟩,⟨abi,linux⟩,field,bound,
    fun _ => Target.siblings bound,part,getter,valid,fun _ _ _ => refinement v⟩

theorem validated (ok : validate bir elf name sidecar = true) :
    ∃ c, check bir elf name = some c ∧ Correspondence bir elf name c := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,no_authority hit,sound hit⟩

def edited (src dst : BIRBytes) (rs : List BIR.Generic.Batch.Request) (elf : Bytes) (name : Octets)
    (sidecar : Option Hint := none) := BIR.Generic.Batch.validate rs src dst && validate dst elf name sidecar

theorem edited_ok (ok : edited src bir rs elf name sidecar = true) :
    ∃ p c, BIR.Generic.V31.decode src = some p ∧ BIR.Generic.Batch.Exact p rs src bir ∧
      check bir elf name = some c ∧ Correspondence bir elf name c ∧
      ∀ b h xs, b.image = c.image → Installed b h c.interface.abi →
        Safe b (bottom b.image) b.start.core.mem → Domain c.interface b (bottom b.image) xs →
        ∀ mode, BIR.Generic.Equivalent p.code c.source.image.code (c.entry name b xs mode) := by
  obtain ⟨batch,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,decode,dst,exact⟩ := BIR.Generic.Batch.validated batch
  obtain ⟨c,hit,corr⟩ := validated pass
  refine ⟨p,c,decode,exact,hit,corr,?_⟩
  intro b h xs image init safe domain mode
  have auth := (corr.architectural b h xs image init safe domain mode).authorized
  have eq := Option.some.inj (corr.canonical.symm.trans dst)
  rw [eq] at auth ⊢
  exact BIR.Generic.simultaneous (elimination auth)

end Oath.X64.LLVM.Loops
