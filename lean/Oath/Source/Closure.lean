import Oath.Source.Resolution

namespace Oath.Source
set_option backward.match.sparseCases false

theorem resolved {s r} (h : resolve s = some r) :
    ∃ c, s.index = some c ∧
      (demand s.target s.entry).run c.resolve 65536 = some (some r.program,r.reads) ∧
      r.program.valid s.target s.entry = true := by
  obtain ⟨c,hc,run⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨c,hc,?_⟩
  unfold resolveCatalog at run
  obtain ⟨⟨p,rs⟩,he,ok⟩ := Option.bind_eq_some_iff.mp run
  cases p with
  | none => contradiction
  | some p =>
    change (if p.valid s.target s.entry then some (Resolution.mk p rs) else none) = some r at ok
    split at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨he,by assumption⟩

theorem confirmed {s a} (ok : confirms s a = true) :
    s = a.subject ∧ ∃ r, resolve s = some r ∧ r.program = a.program := by
  cases h : resolve s with
  | none => simp [confirms,h] at ok
  | some r =>
    simp [confirms,h] at ok
    exact ⟨ok.1,r,rfl,ok.2⟩

theorem key_sources {k entry ds s} (h : fromKey k entry ds = some s) :
    s.sources = k.sources ∧ k.sources = canonical k.sources ∧
      s.entry = entry ∧ s.descriptors = ds ∧ Ground.GroundGate.supported k.profile = true := by
  unfold fromKey at h
  obtain ⟨_,hg,hp⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj hp
  unfold guard at hg
  split at hg <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨rfl,ok.2,rfl,rfl,ok.1⟩

theorem typing_unique {s a b} (ha : resolve s = some a) (hb : resolve s = some b) :
    a.program.types = b.program.types ∧ a.program.bodies = b.program.bodies ∧ a.reads = b.reads := by
  cases Option.some.inj (ha.symm.trans hb)
  exact ⟨rfl,rfl,rfl⟩

-- Each query made during typing selected exactly one declaration in
-- the consumer's catalog, including type and constant lookups.
theorem reads_exact {s r} (h : resolve s = some r) :
    ∃ c, s.index = some c ∧
      ∀ a ∈ r.reads, c.rows.filter (a.1.select c) = [a.2] := by
  obtain ⟨c,hc,run,_⟩ := resolved h
  exact ⟨c,hc,fun a m => selected ((Demand.replay run).1 a m)⟩

-- Arbitrarily replace, add or delete unrelated siblings in any package.
-- Even the order of the body and layout tables remains unchanged.
theorem siblings {s r} (h : resolve s = some r) {other : Selection} {c : Catalog}
    (idx : other.index = some c) (t : other.target = s.target) (e : other.entry = s.entry)
    (same : ∀ a ∈ r.reads, c.resolve a.1 = some a.2) : resolve other = some r := by
  obtain ⟨_,_,run,valid⟩ := resolved h
  obtain ⟨bound,again⟩ := Demand.replay run
  have replay := again c.resolve fun a m => (same a m).trans (bound a m).symm
  unfold resolve
  rw [idx,t,e]
  apply Option.bind_eq_some_iff.mpr
  refine ⟨c,rfl,?_⟩
  unfold resolveCatalog
  apply Option.bind_eq_some_iff.mpr
  refine ⟨_,replay,?_⟩
  change (if r.program.valid s.target s.entry then some (Resolution.mk r.program r.reads)
          else none) = some r
  simp only [valid,↓reduceIte]

-- Conversely the exact resolution cannot survive the loss or change
-- of even one of its demanded definitions.
theorem closure_iff {s r} (h : resolve s = some r) {other : Selection} {c : Catalog}
    (idx : other.index = some c) (t : other.target = s.target) (e : other.entry = s.entry) :
    resolve other = some r ↔ ∀ a ∈ r.reads, c.resolve a.1 = some a.2 := by
  refine ⟨fun ok => ?_,siblings h idx t e⟩
  obtain ⟨d,hd,run,_⟩ := resolved ok
  cases Option.some.inj (hd.symm.trans idx)
  exact (Demand.replay run).1

inductive Reached (bs : List Body) (root : Signature) : Signature → Prop where
  | entry : Reached bs root root
  | call {b : Body} {sig} : b ∈ bs → Reached bs root b.sig → sig ∈ b.calls → Reached bs root sig

private theorem all_reached {bs root} {seen : List Signature} {tail : List Body}
    (inside : ∀ b ∈ tail, b ∈ bs) (prior : ∀ sig ∈ seen, Reached bs root sig)
    (ok : requested seen tail = true) : ∀ b ∈ tail, Reached bs root b.sig := by
  induction tail generalizing seen with
  | nil => simp
  | cons b rest ih =>
    simp only [requested,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reach := prior b.sig ok.1
    have next : ∀ sig ∈ b.calls ++ seen, Reached bs root sig := by
      intro sig m
      rcases List.mem_append.mp m with called | earlier
      · exact .call (inside b (List.mem_cons_self ..)) reach called
      · exact prior sig earlier
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact reach
    · exact ih (fun y hy => inside y (List.mem_cons_of_mem _ hy)) next ok.2 x m

theorem exact_instances {s r} (h : resolve s = some r) :
    ∃ root tail, r.program.bodies = root::tail ∧ root.sig.symbol = s.entry ∧
      r.program.signatures.Nodup ∧ ∀ sig, sig ∈ r.program.signatures ↔
        Reached r.program.bodies root.sig sig := by
  obtain ⟨_,_,_,ok⟩ := resolved h
  simp only [Program.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨_,uniq⟩,closed⟩,start⟩ := ok
  cases eq : r.program.bodies with
  | nil => rw [eq] at start; contradiction
  | cons b bs =>
    rw [eq] at start
    simp only [Bool.and_eq_true,decide_eq_true_eq] at start
    have mem : b ∈ r.program.bodies := by rw [eq]; exact List.mem_cons_self ..
    refine ⟨b,bs,rfl,start.1.1.1,uniq,?_⟩
    rw [← eq]
    intro sig
    constructor
    · intro m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      rw [eq] at hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact .entry
      · exact all_reached (fun y hy => by rw [eq]; exact List.mem_cons_of_mem _ hy)
          (fun _ hm => .call mem .entry hm) start.2 x tail
    · intro reach
      cases reach with
      | entry => exact List.mem_map.mpr ⟨b,mem,rfl⟩
      | call m _ edge => exact closed _ m _ edge

theorem type_order {s r} (h : resolve s = some r) :
    (r.program.types.map Cell.form).Nodup ∧
    ∀ a ∈ r.program.types.zipIdx, (∀ i ∈ a.1.form.children, i < a.2) ∧
      layout s.target (r.program.types.take a.2) a.1.form = some a.1.plan := by
  obtain ⟨_,_,_,ok⟩ := resolved h
  simp only [Program.valid,Bool.and_eq_true] at ok
  simpa only [validTypes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using ok.1.1.1.1.1

theorem body_checked {s r} (h : resolve s = some r) {b} (m : b ∈ r.program.bodies) :
    b.sig.result < r.program.types.length ∧
    (∀ p ∈ b.sig.inputs, p.ty < r.program.types.length) ∧
    ∀ step ∈ b.steps, validStep r.program.types b.slots step = true := by
  obtain ⟨_,_,_,ok⟩ := resolved h
  simp only [Program.valid,Bool.and_eq_true,List.all_eq_true] at ok
  have v := ok.1.1.1.1.2 b m
  simp only [Body.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  exact ⟨v.1.1.1,v.1.2,v.2⟩

theorem cleanup_exact {s r} (h : resolve s = some r) {b} (m : b ∈ r.program.bodies)
    {scope ds} (cleanup : Step.cleanup scope ds ∈ b.steps) :
    ds = drops r.program.types scope ∧ ∀ i ∈ ds, i < b.slots := by
  have v := (body_checked h m).2.2 _ cleanup
  change (checkDrops r.program.types scope ds &&
    scope.all (fun x => x.slot < b.slots && x.ty < r.program.types.length)) = true at v
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  refine ⟨of_decide_eq_true v.1,fun i hi => ?_⟩
  obtain ⟨x,mx,_,_,_,rfl⟩ := (drops_exact v.1 i).mp hi
  exact (v.2 x mx).1

theorem permissions {s r} (h : resolve s = some r) {b} (m : b ∈ r.program.bodies) (x : Local) :
    (Step.load x ∈ b.steps → x.live = true) ∧
    (Step.store x ∈ b.steps → x.live = true ∧ x.writable = true) ∧
    (Step.take x ∈ b.steps → x.live = true ∧ x.owner = true) := by
  have ok := (body_checked h m).2.2
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩
  · exact (Bool.and_eq_true_iff.mp (ok _ a)).2
  · have v := Bool.and_eq_true_iff.mp (ok _ a)
    exact ⟨(Bool.and_eq_true_iff.mp v.1).2,v.2⟩
  · have v := Bool.and_eq_true_iff.mp (ok _ a)
    exact ⟨(Bool.and_eq_true_iff.mp v.1).2,v.2⟩

end Oath.Source
