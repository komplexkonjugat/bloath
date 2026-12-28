import Oath.BIR.Generic.SafetyFlow

/- The consumer supplies the original, the expected entry name and the
   proposed edits. Reconstruct the entire inventory before interpreting any
   ranges. An inferred guard can never contribute an edit. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

structure Plans where
  primary : List Nat
  inferred : Option (List Nat) := none

def FrameCode.primary (p : FrameCode) :=
  if (p.inventory false).isEmpty then p.inventory true else p.inventory false

def FrameCode.mixed (p : FrameCode) :=
  !(p.inventory false).isEmpty && !(p.inventory true).isEmpty

def join (p : FrameCode) (src : List Nat) (plans : Plans) : Bool :=
  decide ((p.inventory false ++ p.inventory true).Nodup) &&
  validate src plans.primary p.primary &&
  if p.mixed then plans.inferred.any fun bytes => validate src bytes (p.inventory true)
  else plans.inferred.isNone

def authorize (name src dst : List Nat) (plans : Plans) (rs : List Batch.Request) : Bool :=
  (V31.decodeModule src).any fun m => (selectEntry m name).any fun p =>
    decide (Batch.sites rs = p.inventory false) && join p src plans && Batch.validate rs src dst

variable {p : FrameCode} {m : V31.Module} {rs : List Batch.Request} {w : World}

structure Complete (p : FrameCode) : Prop where
  disjoint : (p.inventory false ++ p.inventory true).Nodup
  primary : Certified p p.primary
  covers : ∀ b k, k ∈ p.inventory b → Certified p (p.inventory b)

theorem joined (wire : V31.decodeModule src = some m) (frame : recover m = some p)
    (ok : join p src plans) : Complete p := by
  obtain ⟨left,extra⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨disjoint,first⟩ := Bool.and_eq_true_iff.mp left
  have primary := certify wire frame first
  refine ⟨of_decide_eq_true disjoint,primary,?_⟩
  intro b k mem
  unfold FrameCode.primary at primary
  cases b with
  | false =>
    rw [ite_eq_right (by simp [List.ne_nil_of_mem mem])] at primary
    exact primary
  | true =>
    split at primary
    · exact primary
    · next checked =>
      have mixed : p.mixed := by simp [FrameCode.mixed,checked,List.ne_nil_of_mem mem]
      rw [ite_eq_left mixed] at extra
      obtain ⟨bytes,_,pass⟩ := (Option.any_eq_true ..).mp extra
      exact certify wire frame pass

def AllGuards (p : FrameCode) : Config → Prop
  | (.run t,u) => Guarded p.code t u.memory
  | (.stop ..,_) => True

theorem Complete.guards {move : Config → Config → Prop} (proof : Complete p)
    (run : ∀ xs, Certified p xs → Keeps move (Covered p xs) e) :
    Keeps move (AllGuards p) e := by
  rintro ⟨ctl,u⟩ seen
  cases ctl with
  | stop => exact True.intro
  | run t =>
    by_cases entry : t.id = p.entry
    · intro i c mode hit act
      have mem := p.listed (k := point t) entry hit act
      exact run _ (proof.covers _ _ mem) _ seen (.inr mem) i c mode hit act
    · exact run _ proof.primary _ seen (.inl entry)

-- A single accepted plan family works for all typed invocations. In
-- particular neither the identity of a caller nor any facts learned
-- before this invocation can narrow the range of an argument.
theorem Complete.callers (proof : Complete p) (typed : p.Arguments args w.memory)
    (stack : List (Saved Datum)) :
    Keeps (Within p.code stack.length) (AllGuards p) (.run (p.initialState args stack),w) :=
  proof.guards fun _ cert => cert.nested _ w stack (p.input typed stack)

theorem Complete.root (proof : Complete p) (typed : p.Arguments args w.memory) :
    Keeps (Wide p.code) (AllGuards p) (.run (p.initialState args []),w) :=
  proof.guards fun _ cert => cert.root _ w (p.input typed [])

structure Bound (name src dst : List Nat) (rs : List Batch.Request) (m : V31.Module)
    (p : FrameCode) : Prop where
  original : V31.decodeModule src = some m
  named : m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)]
  frame : recover m = some p
  edited : V31.decode dst = some (Batch.candidate m.image rs)
  exact : Batch.Exact m.image rs src dst
  requests : Batch.sites rs = p.inventory false
  complete : Complete p

theorem bound (ok : authorize name src dst plans rs) : ∃ m p, Bound name src dst rs m p := by
  obtain ⟨m,wire,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨p,selected,pass⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨named,frame⟩ := selected_entry selected
  obtain ⟨left,batch⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨requests,good⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨image,read,edited,exact⟩ := Batch.validated batch
  rw [V31.decode,wire,Option.map_some] at read
  cases read
  exact ⟨m,p,wire,named,frame,edited,exact,of_decide_eq_true requests,joined wire frame good⟩

-- The subject used by the guard proof is the decoded original, including
-- the actual entry, even when two definitions share an identical layout.
theorem Bound.subject (h : Bound name src dst rs m p) :
    V31.decode src = some m.image ∧ p.code = m.image.code ∧ p.entry = m.entry := by
  exact ⟨by rw [V31.decode,h.original]; rfl,recovered h.frame⟩

theorem wrong_consumer (wire : V31.decodeModule src = some m)
    (wrong : m.names.filter (fun n => n.1 == m.entry) ≠ [(m.entry,name)]) :
    authorize name src dst plans rs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,h⟩ := bound ok
  cases Option.some.inj (wire.symm.trans h.original)
  exact wrong h.named

-- Recover the obligation from a fetched row, even if the caller supplied
-- no targets or only a checked selection. Both plans read the same src.
theorem existing_selection (h : authorize name src dst plans rs)
    (wire : V31.decodeModule src = some m) (frame : recover m = some p)
    (entry : k.definition = p.entry) (hit : fetch p.code k = some i)
    (act : i.action = .guard c mode) (stock : existing mode) :
    ∃ bytes pl, (if p.mixed then plans.inferred else some plans.primary) = some bytes ∧
      decodePlan p bytes = some pl ∧ pl.inferred ∧ k ∈ pl.sites ∧ k ∉ Batch.sites rs := by
  obtain ⟨_,_,b⟩ := bound h
  cases Option.some.inj (wire.symm.trans b.original)
  cases Option.some.inj (frame.symm.trans b.frame)
  have mem := p.listed entry hit act
  rw [stock] at mem
  have disjoint := (List.nodup_append.mp b.complete.disjoint).2.2
  have noEdit : k ∉ Batch.sites rs := by
    rw [b.requests]
    exact fun bad => disjoint _ bad _ mem rfl
  obtain ⟨_,read,rest⟩ := (Option.any_eq_true ..).mp h
  cases Option.some.inj (wire.symm.trans read)
  obtain ⟨_,sel,pass⟩ := (Option.any_eq_true ..).mp rest
  cases Option.some.inj (frame.symm.trans (selected_entry sel).2)
  obtain ⟨both,extra⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2
  have checked : ∃ bytes, (if p.mixed then plans.inferred else some plans.primary) = some bytes ∧
      validate src bytes (p.inventory true) := by
    split
    · next mixed =>
      rw [ite_eq_left mixed] at extra
      exact (Option.any_eq_true ..).mp extra
    · next single =>
      have empty : (p.inventory false).isEmpty := by
        simpa [FrameCode.mixed,List.ne_nil_of_mem mem] using single
      exact ⟨_,rfl,by simpa only [FrameCode.primary,ite_eq_left empty] using (Bool.and_eq_true_iff.mp both).2⟩
  obtain ⟨bytes,which,ok⟩ := checked
  obtain ⟨_,_,pl,decoded,_,recoveredFrame,plan,valid,_⟩ := validate_sound ok
  cases Option.some.inj (wire.symm.trans decoded)
  cases Option.some.inj (frame.symm.trans recoveredFrame)
  have all := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).2
  have target := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)).2
  rw [hit,Option.any_some,act] at target
  exact ⟨bytes,pl,which,plan,(of_decide_eq_true target).symm.trans stock,
    (metadata valid).2.1.symm ▸ mem,noEdit⟩

theorem Bound.checked (h : Bound name src dst rs m p) (mem : r ∈ rs) :
    r.site ∈ p.inventory false ∧ r.site ∉ p.inventory true ∧
    ∃ i, fetch p.code r.site = some i ∧ i.action = .guard r.check .checked := by
  obtain ⟨_,i,_,hit,coords,_⟩ := h.exact.located r mem
  have target : r.site ∈ p.inventory false := h.requests ▸ List.mem_map_of_mem mem
  have separate := (List.nodup_append.mp h.complete.disjoint).2.2
  rw [← (recovered h.frame).1] at hit
  exact ⟨target,fun bad => separate _ target _ bad rfl,i,hit,coords.2.2.2.2.2.2.1⟩

theorem Bound.guards {move : Config → Config → Prop} (h : Bound name src dst rs m p)
    (all : Keeps move (AllGuards p) e) : Keeps move (Batch.Guards rs) e := by
  rintro ⟨ctl,u⟩ seen
  cases ctl with
  | stop => exact True.intro
  | run t =>
    intro r mem site
    obtain ⟨_,_,i,hit,act⟩ := h.checked mem
    rw [← site] at hit
    exact (all _ seen i _ _ hit act).1

theorem flow_authorized (ok : authorize name src dst plans rs) :
    ∃ m p, Bound name src dst rs m p ∧
      ∀ args (w : World), p.Arguments args w.memory →
        Keeps (Wide m.image.code) (Batch.Guards rs) (.run (p.initialState args []),w) ∧
        ∀ stack, Keeps (Within m.image.code stack.length) (Batch.Guards rs)
          (.run (p.initialState args stack),w) := by
  obtain ⟨m,p,h⟩ := bound ok
  refine ⟨m,p,h,?_⟩
  intro args w typed
  rw [← (recovered h.frame).1]
  exact ⟨h.guards (h.complete.root typed),fun stack => h.guards (h.complete.callers typed stack)⟩

-- CLI requests are recovered from the original, including every mirror
-- field. Batch.validate then compares them to the actual edited envelope.
def request (p : FrameCode) (k : Site) : Option Batch.Request := do
  let i ← fetch p.code k
  let .guard c .checked := i.action | none
  return ⟨k,i.frame,c,i.origin,i.fields⟩

def replay (name src dst : List Nat) (plans : Plans) (targets : List Site) :=
  (V31.decodeModule src).any fun m => (selectEntry m name).any fun p =>
    decide (targets = p.primary) &&
    ((p.inventory false).mapM (request p)).any (authorize name src dst plans)

theorem replay_authorized (ok : replay name src dst plans targets) :
    ∃ rs, authorize name src dst plans rs := by
  obtain ⟨_,_,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨_,_,pass⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨rs,_,valid⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp pass).2
  exact ⟨rs,valid⟩

end Oath.BIR.Generic.Safety
