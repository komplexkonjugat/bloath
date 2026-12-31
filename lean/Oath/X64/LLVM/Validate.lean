import Oath.X64.LLVM.Refinement
import Oath.Ground.Composition
import Oath.Source.Linked

/- Scalar translation validation. The compact sidecar can index the
   selected entry; neither its addresses nor its bytes drive execution.
   The v33 signature, both TLS cases and the source and target trees
   are always reconstructed by the consumer. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic
open GroundProgress (Point Words)
set_option backward.match.sparseCases false

structure Hint where
  symbol : Octets
  entry : Nat
  rows : List (Nat × Octets)
  deriving DecidableEq

def hint (e : Target.Image) : Hint :=
  ⟨e.elf.entry.name,e.elf.entry.value,e.lines.map fun l => (l.pc,encode l.inst)⟩

def regenerate (elf : Bytes) (name : Octets) := hint <$> Target.read elf name

structure Certificate where
  source : V31.Module
  image : Target.Image
  abi : ABI
  summary : Tree

def matchesBoth (e : Target.Image) (a : ABI) (t : Tree) :=
  decide (Target.tree e a false = some t ∧ Target.tree e a true = some t)

def check (bir : V31.Bytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :
    Option Certificate := do
  let m ← V31.decodeModule bir
  let a ← select m name
  let e ← Target.read elf name
  let t ← sourceTree m a
  Option.guard (fun _ => sidecar.all (fun h => decide (h = hint e)) && matchesBoth e a t)
    ⟨m,e,a,t⟩

def validate (bir : V31.Bytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :=
  (check bir elf name sidecar).isSome

structure Checked (bir : V31.Bytes) (elf : Bytes) (name : Octets) (c : Certificate) : Prop where
  decoded : V31.decodeModule bir = some c.source
  selected : select c.source name = some c.abi
  file : Target.read elf name = some c.image
  source : sourceTree c.source c.abi = some c.summary
  target : ∀ stale, Target.tree c.image c.abi stale = some c.summary

theorem checked (ok : check bir elf name sidecar = some c) :
    Checked bir elf name c ∧ ∀ h, sidecar = some h → regenerate elf name = some h := by
  simp only [check,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true,
    matchesBoth,decide_eq_true_eq] at ok
  obtain ⟨m,b,a,sel,e,read,t,src,rfl,extra,clean,stale⟩ := ok
  refine ⟨⟨b,sel,read,src,fun flag => ?_⟩,?_⟩
  · cases flag
    · exact clean
    · exact stale
  · rintro h rfl
    have eq : h = hint e := of_decide_eq_true extra
    rw [regenerate,read,eq]; rfl

theorem no_authority (ok : check bir elf name sidecar = some c) :
    check bir elf name = some c := by
  have h := (checked ok).1
  rw [check,h.decoded]
  simp only [bind,Option.bind,h.selected,h.file,h.source,Option.guard,Option.all,matchesBoth,
    h.target,Bool.true_and]
  rfl

theorem same_tree (ok : Checked bir elf name c)
    (src : sourceTree c.source c.abi = some t) (dst : Target.tree c.image c.abi stale = some u) :
    t = u :=
  Option.some.inj (src.symm.trans (ok.source.trans ((ok.target stale).symm.trans dst)))

-- A scalar result is compared at its exact observed width. In particular
-- a literal or input cannot stand in for an arithmetic NaN production.
theorem disagreement (ok : Checked bir elf name c)
    (src : sourceTree c.source c.abi = some t) (dst : Target.tree c.image c.abi stale = some u)
    (diff : t.eval ρ ≠ u.eval ρ) : False := diff (congrArg (Tree.eval ρ) (same_tree ok src dst))

structure Correspondence (bir : V31.Bytes) (elf : Bytes) (name : Octets) (c : Certificate) :
    Prop extends Checked bir elf name c where
  canonical : V31.decode bir = some c.source.image
  linux : c.source.target = BIR.Opt.Release.Platform.linux.name
  exportField : ∃ f ∈ c.source.frames, f.fn.id = c.source.entry ∧
    f.fn.tail.exportName = some (name.map UInt8.toNat) ∧
    BIR.Opt.Release.exportAt c.source (c.source.entry,name.map UInt8.toNat) =
      some (entry c.source.entry name c.abi)
  bound : Target.Bound elf name c.image.elf
  isolated : ∀ s ∈ c.image.elf.exports, s.name ≠ name →
    apart c.image.elf.entry.value c.image.elf.entry.size s.value s.size = true
  complete : Stream.Partition c.image.elf.entry.value c.image.elf.body.toList c.image.lines
  getter : c.image.getter = some ()
  valid : c.abi.valid = true
  architectural : ∀ b h, b.image = c.image → Arch.Installed b h c.abi →
    Arch.Refines c.source name b h c.abi
  -- If an optimized entry returns the original bits in place of one
  -- of the four neutral arithmetic results, that input must be quiet.
  elision : ∀ stale t u ρ fmt x op reply, sourceTree c.source c.abi = some t →
    Target.tree c.image c.abi stale = some u → x < 2^fmt.width →
    t.eval ρ = .normal (choose fmt (Neutral.result fmt x op) reply) →
    u.eval ρ = .normal x → Neutral.domain fmt x = true
  live : ∀ w stale, Ground.Eventually (Ground.must (GroundProgress.Edge c.image c.abi w stale))
    (fun y => GroundProgress.safe c.image c.abi stale y ∧ ∃ o, GroundProgress.out w y o) .enter
  paths : ∀ w stale n y o, Ground.Path (GroundProgress.Edge c.image c.abi w stale) .enter n y →
    GroundProgress.out w y o → ∀ mode, ∃ tape s, Target.Exit s c.abi ⟨w,tape⟩ o ∧
      ∃ k j, Ground.Path (Wide c.source.image.code)
        ((entry c.source.entry name c.abi).start (args ⟨w,tape⟩ c.abi.inputs) mode) k j ∧
        Source.sees mode j o

theorem sound (ok : check bir elf name sidecar = some c) :
    Correspondence bir elf name c := by
  have h := (checked ok).1
  obtain ⟨_,linux,f,mem,id,key,ex,sg,_,params,res,vec⟩ := selected h.selected
  have valid := valid_result res
  rw [params,vec] at valid
  obtain ⟨_,file,part,_,getter⟩ := Target.decoded h.file
  refine ⟨h,Option.map_eq_some_iff.mpr ⟨_,h.decoded,rfl⟩,linux,⟨f,mem,id,key,ex⟩,file,
    fun _ => Target.siblings file,part,getter,valid,?_,?_,
    fun w stale => GroundProgress.total (h.target stale) w,
    fun _ stale _ _ _ path stop mode => GroundProgress.agree h.source (h.target stale) path stop mode name⟩
  · intro b host image init
    exact Arch.refinement (h.file.trans (congrArg some image.symm)) init h.source
      (by rw [image]; exact h.target _)
  · intro stale t u ρ fmt x op reply src dst small neutral copy
    rw [same_tree h src dst,copy] at neutral
    exact elision_domain small (Outcome.normal.inj neutral.symm)

theorem validated (ok : validate bir elf name sidecar = true) :
    ∃ c, check bir elf name = some c ∧ Correspondence bir elf name c := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,no_authority hit,sound hit⟩

end Oath.X64.LLVM
