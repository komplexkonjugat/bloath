import Oath.X64.Replay.Source
import Oath.BIR.Generic.SafetyAuthorization
import Oath.BIR.Release
import Oath.Ground.Hidden

/- A plan is interpreted on the original link. Transfer its coverage
   along the link before the edit, including visits following arbitrary
   floating replies. Neither the target nor a sidecar selects sites. -/
namespace Oath.X64.Replay
open Oath.BIR.Generic
open Oath.BIR.Opt
open Oath.Ground
set_option backward.match.sparseCases false

def roots (id : Nat) (ws : List Nat) (i : Config) := ∃ x, i = start id ws x

def fits (ws : List Nat) (p : Safety.FrameCode) :=
  decide (p.needs 0 = []) && p.params.all fun
    | (.slot i,t) => decide (t.kind = none ∧ t.aggregate = none ∧
        Oath.Source.byIndex ws i = some t.elem.bits)
    | _ => false

theorem arguments (ok : fits ws p = true) (x : Words) :
    p.Arguments (values ws x) world.memory := by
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
        simp only [k,a,Option.isNone_none,Bool.and_self,ite_true,
          Option.some.injEq] at scalar
        cases scalar
        exact ⟨_,by rw [values,ty]; rfl,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      · intro _ h; rw [k] at h; contradiction
  · intro l t mem; rw [of_decide_eq_true empty] at mem; contradiction

-- A graph alone cannot authorize an edit. On the identity path there
-- are no requests to cover; source validation still checks every step.
def permits (name ws : List Nat) (pair : GroundGate.Pair) : Option Safety.Plans → Bool
  | none => decide (pair.requests = [])
  | some plans =>
    Safety.authorize name pair.original pair.candidate plans pair.requests &&
    ((V31.decodeModule pair.original).bind Safety.recover).any (fits ws)

theorem permitted {pair : GroundGate.Pair} {m : V31.Module}
    (read : V31.decodeModule pair.original = some m)
    (ok : permits name ws pair plans = true) :
    Batch.Covers m.image.code pair.requests (roots m.entry ws) := by
  cases plans with
  | none =>
    rw [of_decide_eq_true ok]
    rintro _ _ ⟨ctl,_⟩ _
    cases ctl with
    | stop => trivial
    | run => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | some plans =>
    obtain ⟨pass,types⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,p,b,all⟩ := Safety.flow_authorized pass
    cases Option.some.inj (read.symm.trans b.original)
    rw [read,Option.bind_some,b.frame,Option.any_some] at types
    rintro _ ⟨x,rfl⟩
    rw [← b.subject.2.2]
    exact (all _ world (arguments types x)).1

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

structure Links where
  verified : GroundGate.Pair
  release : GroundGate.Pair
  deriving DecidableEq

def Links.valid (l : Links) (name symbol ws : List Nat) (plans : Option Safety.Plans) :=
  let host := Release.Platform.linux.name
  let v := l.verified
  let r := l.release
  permits name ws v plans && (V31.decodeModule r.original).any fun b =>
    (Release.inventory b [(b.entry,symbol)]).any fun roster =>
      decide (r.requests = v.requests.map (Release.relocate b.image)) &&
      Release.verify roster host .linux v.requests v.original v.candidate r.original r.candidate

structure Square (l : Links) (ws : List Nat) (a d : V31.Module) : Prop where
  original : V31.decodeModule l.verified.original = some a
  final : V31.decodeModule l.release.candidate = some d
  links : ∃ r b, Release.Bound r Release.Platform.linux.name .linux l.verified.requests
    l.verified.original l.verified.candidate l.release.original l.release.candidate a b ∧
    l.release.requests = l.verified.requests.map (Release.relocate b.image)
  host : GroundGate.Preserved l.verified (roots a.entry ws)
  target : GroundGate.Preserved l.release (roots a.entry ws)
  paths : ∀ x, EquivalentWide a.image.code d.image.code (start a.entry ws x)

private theorem preserve {p : GroundGate.Pair} {m : V31.Module}
    (wire : V31.decodeModule p.original = some m)
    (checked : Batch.validate p.requests p.original p.candidate)
    (covers : Batch.Covers m.image.code p.requests dom) : GroundGate.Preserved p dom := by
  refine Batch.sound checked ?_
  intro i read _
  rw [V31.decode,wire,Option.map_some] at read
  cases read
  exact covers

theorem square {l : Links} (ok : l.valid name symbol ws plans = true) :
    ∃ a d, Square l ws a d := by
  obtain ⟨auth,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,wire,inv⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨r,_,link⟩ := (Option.any_eq_true ..).mp inv
  obtain ⟨shift,check⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨a,b,h⟩ := Release.verified check
  cases Option.some.inj (h.release.symm.trans wire)
  have reports := permitted h.source auth
  have same := of_decide_eq_true shift
  have host := preserve (p := l.verified) h.source h.checked reports
  have target : GroundGate.Preserved l.release (roots a.entry ws) := by
    apply preserve h.release
    · rw [same]; exact h.relocated
    · rw [same]; exact relocate h.linked.relative reports
  obtain ⟨c,d,hc,hd,after⟩ := h.candidates
  refine ⟨a,d,h.source,hd,⟨r,_,h,same⟩,host,target,?_⟩
  obtain ⟨_,_,old,new,_,_,paths⟩ := host
  rw [V31.decode,h.source,Option.map_some] at old
  rw [V31.decode,hc,Option.map_some] at new
  cases old; cases new
  intro x
  exact Release.compose (paths _ ⟨x,rfl⟩).2 (Release.relative_wide after.relative)

end Oath.X64.Replay
