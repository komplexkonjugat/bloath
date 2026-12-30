import Oath.Wasm.Replay.Source
import Oath.BIR.Generic.SafetyAuthorization
import Oath.BIR.Release

/- Reconstruct edit authority on the original. Before using it on a
   different link, compare both envelopes and relocate every physical
   field, including mirrors. Keep both pre-edit and post-edit paths. -/
namespace Oath.Wasm.Replay
open BIR.Generic
set_option backward.match.sparseCases false
variable {name : Bytes}

def roots (id : Nat) (ws : List Nat) (i : Config) :=
  ∃ c : Call, Fits ws c.words ∧ i = c.start id

def accepts (ws : List Nat) (p : Safety.FrameCode) :=
  decide (p.needs 0 = []) && p.params.all fun
    | (.slot i,t) => decide (t.kind = none ∧ t.aggregate = none ∧
        Source.byIndex ws i = some t.elem.bits)
    | _ => false

theorem arguments {c : Call} (ok : accepts ws p = true) (args : Fits ws c.words) :
    p.Arguments (Structural.input c.words) c.world.memory := by
  obtain ⟨empty,all⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro l t mem
    have h := List.all_eq_true.mp all (l,t) mem
    cases l with
    | reg => contradiction
    | slot i =>
      obtain ⟨k,a,ty⟩ := of_decide_eq_true h
      constructor
      · intro w scalar
        change (if t.kind.isNone && t.aggregate.isNone then some t.elem else none) = some w at scalar
        simp only [k,a,Option.isNone_none,Bool.and_self,ite_true,Option.some.injEq] at scalar
        cases scalar
        exact ⟨_,by rw [Structural.input,args.slot i,ty]; rfl,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      · intro _ h; rw [k] at h; contradiction
  · intro l t mem; rw [of_decide_eq_true empty] at mem; contradiction

def permits (name ws : Bytes) (v : Ground.GroundGate.Pair) (plans : Safety.Plans) :=
  Safety.authorize name v.original v.candidate plans v.requests &&
    ((V31.decodeModule v.original).bind Safety.recover).any (accepts ws)

def Safe (name ws : Bytes) (v : Ground.GroundGate.Pair) :=
  ∃ m f, Safety.Bound name v.original v.candidate v.requests m f ∧
    ∀ c : Call, Fits ws c.words → Keeps (Wide m.image.code) (Safety.AllGuards f) (c.start m.entry)

theorem permitted (ok : permits name ws v plans) : Safe name ws v := by
  obtain ⟨pass,types⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨m,f,b⟩ := Safety.bound pass
  rw [b.original,Option.bind_some,b.frame,Option.any_some] at types
  refine ⟨m,f,b,fun c args => ?_⟩
  rw [← b.subject.2.1,← b.subject.2.2]
  exact b.complete.root (w := c.world) (arguments types args)

-- A pinned reference without a safety certificate can authorize only
-- an identity batch. Its kernel proof is checked independently.
def Covered (ws : Bytes) (v : Ground.GroundGate.Pair) :=
  ∀ m, V31.decodeModule v.original = some m → Batch.Covers m.image.code v.requests (roots m.entry ws)

theorem covered {v : Ground.GroundGate.Pair} (ok : v.requests = [] ∨ Safe name ws v) : Covered ws v := by
  intro m read
  rcases ok with empty|⟨_,_,b,run⟩
  · rw [empty]
    rintro _ _ ⟨ctl,_⟩ _
    cases ctl with
    | stop => trivial
    | run => exact fun _ mem => False.elim (List.not_mem_nil mem)
  · cases Option.some.inj (read.symm.trans b.original)
    rintro _ ⟨c,args,rfl⟩
    exact b.guards (run c args)

open BIR.Opt
open Ground

def params : List Nat → Nat → List (Nat × Release.Param)
  | [],_ => []
  | w::ws,i => (i,.word w)::params ws (i+1)

def entry (id : Nat) (symbol ws : Bytes) : Release.Export := ⟨id,symbol,params ws 0⟩

def Signature (m : Image) (symbol ws : Bytes) :=
  Release.exportAt m (m.entry,symbol) = some (entry m.entry symbol ws)

structure Links where
  verified : GroundGate.Pair
  release : GroundGate.Pair
  deriving DecidableEq

def platform (t : Source.Target) : Release.Platform :=
  if t = .linux64 then .linux else .web

def Links.valid (l : Links) (t : Source.Target) (symbol ws : Bytes) :=
  let v := l.verified
  let r := l.release
  (V31.decodeModule r.original).any fun b =>
    (V31.decodeModule r.candidate).any fun d =>
      (Release.inventory b [(b.entry,symbol)]).any fun roster =>
        decide (r.requests = v.requests.map (Release.relocate b.image) ∧ d.entry = b.entry ∧
          Release.exportAt b (b.entry,symbol) = some (entry b.entry symbol ws) ∧
          Release.exportAt d (d.entry,symbol) = some (entry d.entry symbol ws)) &&
        Release.verify roster (platform t).name .web v.requests v.original v.candidate r.original r.candidate

theorem relocate {rs : List Batch.Request} {a b : V31.Image}
    (eq : Immutable.relative a.code = Immutable.relative b.code)
    (h : Batch.Covers a.code rs dom) :
    Batch.Covers b.code (rs.map (Release.relocate b)) dom := by
  rintro i input ⟨ctl,w⟩ visit
  have seen := ((Release.relative_wide (policy := none) (i := i) eq).visits _).mp visit
  cases ctl with
  | stop => trivial
  | run =>
    intro r mem site
    obtain ⟨orig,inside,rfl⟩ := List.mem_map.mp mem
    exact h i input _ seen orig inside site

structure Square (l : Links) (t : Source.Target) (symbol ws : Bytes) (a b d : Image) : Prop where
  original : V31.decodeModule l.verified.original = some a
  before : V31.decodeModule l.release.original = some b
  final : V31.decodeModule l.release.candidate = some d
  link : ∃ r, Release.Bound r (platform t).name .web l.verified.requests
    l.verified.original l.verified.candidate l.release.original l.release.candidate a b ∧
    l.release.requests = l.verified.requests.map (Release.relocate b.image)
  host : GroundGate.Preserved l.verified (roots a.entry ws)
  target : GroundGate.Preserved l.release (roots a.entry ws)
  input : Signature b symbol ws
  output : Signature d symbol ws
  first : Ground.Refines (bir ws a.entry a.image.code) (bir ws b.entry b.image.code)
  second : Ground.Refines (bir ws b.entry b.image.code) (bir ws d.entry d.image.code)

private theorem preserve {p : GroundGate.Pair} {m : Image}
    (wire : V31.decodeModule p.original = some m)
    (checked : Batch.validate p.requests p.original p.candidate)
    (proof : Batch.Covers m.image.code p.requests dom) : GroundGate.Preserved p dom := by
  refine Batch.sound checked ?_
  intro i read _
  rw [V31.decode,wire,Option.map_some] at read
  cases read
  exact proof

theorem square {l : Links} (auth : Covered ws l.verified) (ok : l.valid t symbol ws) :
    ∃ a b d, Square l t symbol ws a b d := by
  obtain ⟨b,before,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨d,last,rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨r,_,link⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨sig,check⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨same,final,pre,post⟩ := of_decide_eq_true sig
  obtain ⟨a,_,h⟩ := Release.verified check
  cases Option.some.inj (h.release.symm.trans before)
  have reports := auth _ h.source
  have host := preserve (p := l.verified) h.source h.checked reports
  have target : GroundGate.Preserved l.release (roots a.entry ws) := by
    apply preserve h.release
    · rw [same]; exact h.relocated
    · rw [same]; exact relocate h.linked.relative reports
  refine ⟨a,b,d,h.source,h.release,last,⟨r,h,same⟩,host,target,pre,post,?_,?_⟩
  · rw [h.linked.entry]
    intro c args
    have eq := Release.relative_wide (policy := none) (i := c.start b.entry) h.linked.relative
    exact ⟨args,fun j v => ⟨(eq.visits j).mp v.1,v.2⟩⟩
  · obtain ⟨_,_,old,new,_,_,paths⟩ := target
    rw [V31.decode,h.release,Option.map_some] at old
    rw [V31.decode,last,Option.map_some] at new
    cases old; cases new
    rw [final]
    intro c args
    have eq := (paths (c.start b.entry) ⟨c,args,congrArg (Call.start c) h.linked.entry.symm⟩).2
    exact ⟨args,fun j v => ⟨(eq.visits j).mp v.1,v.2⟩⟩

end Oath.Wasm.Replay
