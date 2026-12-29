import Oath.BIR.Generic.ReleaseLink
import Oath.BIR.Generic.ImmutableEdits

/- Release correspondence for a complete linked batch. A platform selects
   the entry domain and restricts floating writes. The consumer must still
   establish safety on every prefix, including the path to rejection.
   These claims concern BIR, before lowering or installation. -/
namespace Oath.BIR.Opt.Release
open Generic
set_option backward.match.sparseCases false

variable {p q z : Code} {i : Config} {allow : Policy} {policy : Option Policy}
  {r : Roster} {rs : List Batch.Request} {domain : Domain} {hash : Measure}

theorem relative_wide (same : Immutable.relative p = Immutable.relative q) :
    EquivalentWide p q i policy := by
  apply equivalentWide_of_packets
  · intro j _
    rw [← Immutable.dispatch_relative q,← same,Immutable.dispatch_relative]
  · have outlet_eq (code : Code) (s : Generic.State) :
        outlet (Immutable.relative code) s = outlet code s := by
      simp only [outlet,Immutable.fetch_relative]
      cases fetch code (point s) <;> rfl
    intro s
    rw [← outlet_eq q,← same,outlet_eq]
  · intro s k o
    rw [← Immutable.blame_relative q,← same,Immutable.blame_relative]

theorem compose (left : EquivalentWide p q i policy) (right : EquivalentWide q z i policy) :
    EquivalentWide p z i policy :=
  equivalentWide_of_packets (fun j v =>
    (right.packets j ((left.visits j).mpr v)).trans (left.packets j v))
    (fun s => (right.outlets s).trans (left.outlets s))
    (fun s k o => (right.attribution s k o).trans (left.attribution s k o))

theorem Rejects.transport (h : Rejects p i v allow) (eq : EquivalentWide p q i (some allow)) :
    Rejects q i v allow :=
  ⟨h.run.transport (fun j visit => eq.packets j (Visits.packet visit _)),
    fun _ _ _ visit => h.exits _ _ _ ((eq.visits _).mp visit),
    fun path run => h.finite path ((eq.infinite path).mp run)⟩

theorem Rejects.ordinary (run : Execution p i v)
    (plain : p.all fun row => !row.2.action.floating) : Rejects p i v allow := by
  have packet {j k} (move : Policy.moves (some allow) p j k) : Step (dispatch p) j k := by
    rcases move with step|⟨_,_,_,⟨s,w,t,rfl,out,_⟩,_⟩
    · exact step
    obtain ⟨ins,hit,h⟩ := Option.bind_eq_some_iff.mp out
    obtain ⟨xs,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have flag := List.all_eq_true.mp plain (point s,ins) (by rw [eq]; exact List.mem_append_right xs (.head _))
    simp at flag
    rw [flag] at h
    contradiction
  refine ⟨run,?_,fun path stream => run.terminates path ⟨stream.1,fun n => packet (stream.2 n)⟩⟩
  intro s w result seen
  exact run.unique (Visits.fixed (seen.lift fun h => Policy.packet _ (packet h)))

-- The original evidence is reusable across physical relocations.
-- Batch.flow and Batch.total produce this coverage for local plans and
-- total executions, respectively. Neither a roster nor an interval is
-- evidence about an execution.
structure Coverage (domain : Domain) (allow : Policy) (entries : List Export)
    (rs : List Batch.Request) (p : Code) : Prop where
  starts : Batch.Covers p rs (domain.starts entries)
  outside : domain.denies entries p allow

structure Correspondence (domain : Domain) (allow : Policy) (r : Roster)
    (rs : List Batch.Request) (host src dst before after : Bytes)
    (a b : V31.Module) (c d : V31.Image) : Prop where
  target : Uses domain.arch allow
  bound : Bound r host domain.arch rs src dst before after a b
  sourceCandidate : V31.decode dst = some c
  releaseCandidate : V31.decode after = some d
  sourceBytes : Batch.Exact a.image rs src dst
  releaseBytes : Batch.Exact b.image (rs.map (relocate b.image)) before after
  sourceEdit : c = Batch.candidate a.image rs
  releaseEdit : d = Batch.candidate b.image (rs.map (relocate b.image))
  entries : ∀ i, domain.starts r.exports i →
    EquivalentWide a.image.code c.code i (some allow) ∧
    EquivalentWide a.image.code b.image.code i (some allow) ∧
    EquivalentWide c.code d.code i (some allow) ∧
    EquivalentWide b.image.code d.code i (some allow)
  denial : ∀ e ∈ r.exports, ∀ args, e.valid domain.arch args → domain.inside e args = false →
    ∃ o, ∀ mode, Rejects b.image.code (e.start args mode) (rejection mode o) allow ∧
      Rejects d.code (e.start args mode) (rejection mode o) allow

-- One independently measured pair per target. The two sides of each
-- square use the same policy, including on all external continuations.
theorem batch_sound (target : Uses domain.arch allow)
    (ok : check hash pin r host domain.arch rs src dst before after)
    (auth : ∀ p, V31.decode src = some p → Batch.Exact p rs src dst →
      Coverage domain allow r.exports rs p.code) :
    measure hash domain.arch before after = pin ∧ pin.valid ∧
    ∃ a b c d, Correspondence domain allow r rs host src dst before after a b c d := by
  obtain ⟨digest,valid,pass⟩ := checked ok
  obtain ⟨a,b,link⟩ := verified pass
  obtain ⟨p,c,hp,hc,exactSrc,edit,eq⟩ := Batch.sound link.checked
    (fun p read bytes => (auth p read bytes).starts)
  obtain ⟨q,hq,hd,exactDst⟩ := Batch.validated link.relocated
  have old : V31.decode src = some a.image := by rw [V31.decode,link.source]; rfl
  have rel : V31.decode before = some b.image := by rw [V31.decode,link.release]; rfl
  cases Option.some.inj (hp.symm.trans old)
  cases Option.some.inj (hq.symm.trans rel)
  obtain ⟨u,v,hu,hv,changed⟩ := link.candidates
  have srcEq := hc
  rw [V31.decode,hu,Option.map_some] at srcEq
  have dstEq := hd
  rw [V31.decode,hv,Option.map_some] at dstEq
  let d := Batch.candidate b.image (rs.map (relocate b.image))
  have same : Immutable.relative c.code = Immutable.relative d.code := by
    rw [← Option.some.inj srcEq,show d = v.image from (Option.some.inj dstEq).symm]
    exact changed.relative
  refine ⟨digest,valid,a,b,c,d,target,link,hc,hd,exactSrc,exactDst,edit,rfl,?_,?_⟩
  · intro entry start
    have hostEdit := (eq entry start).2.restrict allow
    have next : EquivalentWide c.code d.code entry (some allow) := relative_wide same
    exact ⟨hostEdit,relative_wide link.linked.relative,next,
      compose (relative_wide link.linked.relative.symm) (compose hostEdit next)⟩
  · intro e mem args fits outside
    obtain ⟨o,denied⟩ := (auth _ old exactSrc).outside e mem args fits outside
    refine ⟨o,fun mode => ⟨(denied mode).transport (relative_wide link.linked.relative),?_⟩⟩
    have start : domain.starts r.exports (e.start args mode) := ⟨e,mem,args,fits,mode,rfl⟩
    exact (denied mode).transport (compose ((eq _ start).2.restrict allow) (relative_wide same))

private theorem ext_bytes {xs ys : Bytes} (same : ∀ i, V31.nth xs i = V31.nth ys i) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => have h := same 0; contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have h := same 0; contradiction
    | cons y ys =>
      have h : some x = some y := same 0
      rw [Option.some.inj h,ih (ys := ys) (fun i => same (i+1))]

theorem exact_candidate (left : Batch.validate rs src a) (right : Batch.validate rs src b) :
    a = b := by
  obtain ⟨_,_,_,x⟩ := Batch.validated left
  obtain ⟨_,_,_,y⟩ := Batch.validated right
  apply ext_bytes
  intro i
  let law : LawfulBEq Nat := @LawfulBEq.mk Nat _ ⟨fun {a} => Nat.beq_refl a⟩ Nat.eq_of_beq_eq_true
  cases @List.instDecidableMemOfLawfulBEq Nat _ law i (Batch.offsets rs) with
  | isFalse mem => exact (x.elsewhere i mem).symm.trans (y.elsewhere i mem)
  | isTrue mem =>
    obtain ⟨r,h,fields⟩ := List.mem_flatMap.mp mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp fields
    obtain ⟨_,_,_,_,_,l⟩ := x.located r h
    obtain ⟨_,_,_,_,_,r⟩ := y.located r h
    exact (l s hs).2.2.2.2.trans (r s hs).2.2.2.2.symm

theorem exact_link (left : verify r host arch rs src dst before a)
    (right : verify r host arch rs src dst before b) : a = b := by
  obtain ⟨_,_,l⟩ := verified left
  obtain ⟨_,_,h⟩ := verified right
  cases Option.some.inj (h.release.symm.trans l.release)
  exact exact_candidate l.relocated h.relocated

end Oath.BIR.Opt.Release
