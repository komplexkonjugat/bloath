import Oath.BIR.Generic.SafetyWire

/- Safety of an invocation is a property of all its finite prefixes.
   The proof tracks the actual saved frames, including a helper's caller.
   A return to that caller ends the invocation; the caller's own plan is
   responsible for its continuation. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

def Keeps (step : Config → Config → Prop) (goal : Config → Prop) (e : Config) :=
  ∀ i, Visits step e i → goal i

structure InductiveProof (step : Config → Config → Prop) (inv goal : Config → Prop)
    (e : Config) : Prop where
  initial : inv e
  advance : ∀ {i j}, inv i → step i j → inv j
  implies : ∀ {i}, inv i → goal i

theorem InductiveProof.keeps {step : Config → Config → Prop}
    (proof : InductiveProof step inv goal e) : Keeps step goal e := by
  intro i seen
  apply proof.implies
  induction seen with
  | start => exact proof.initial
  | step _ move ih => exact proof.advance ih move

def Batch.Guards (rs : List Batch.Request) : Config → Prop
  | (.run t,u) => ∀ r ∈ rs, point t = r.site → Precondition r.check t u.memory
  | (.stop ..,_) => True

theorem Batch.canonical (proof : Keeps (Wide p) (Guards rs) e) : Authorized p rs e :=
  fun r mem s w seen => proof (.run s,w) seen.1.wide r mem seen.2

namespace Safety

-- Check actual values against *every* recovered parameter, independent of
-- plan annotations or caller-specific ranges. Values need not be distinct.
def FrameCode.Arguments (p : FrameCode) (args : Values) (m : Memory) :=
  (∀ x t, (x,t) ∈ p.params →
    (∀ ty, t.scalar = some ty → ∃ n, args x = some (.word n) ∧ n < ty.modulus) ∧
    (∀ k, t.kind = some k → ∃ v, args x = some v ∧ Typed m x k v)) ∧
  ∀ x info, (x,info) ∈ p.needs 0 → ∃ v, args x = some v ∧ info.Holds v

def FrameCode.initialState (p : FrameCode) (args : Values) (stack : List (Saved Datum)) : State :=
  ⟨p.entry,⟨0,0,args⟩,stack⟩

variable {p : FrameCode} {pl : Plan} {s : State} {w : World} {stack : List (Saved Datum)}
  {targets : List Site} {rs : List Batch.Request} {m : V31.Module}

theorem FrameCode.input (typed : p.Arguments args mem) (saved : List (Saved Datum)) :
    p.Input (p.initialState args saved) mem saved := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro x ty h
    obtain ⟨t,slot,scalar⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp slot
    exact (typed.1 x t (by rw [eq]; exact List.mem_append_right l (.head _))).1 ty scalar
  · intro x k h
    obtain ⟨t,slot,kind⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp slot
    exact (typed.1 x t (by rw [eq]; exact List.mem_append_right l (.head _))).2 k kind
  · intro x i h
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact typed.2 x i (by rw [eq]; exact List.mem_append_right l (.head _))

-- Inspect the original action, including already inferred arithmetic,
-- reads, writes, pops and both assertions on an IndexMax access.
def FrameCode.inventory (p : FrameCode) (inferred : Bool) : List Site :=
  p.code.filterMap fun (k,i) =>
    match i.action with
    | .guard _ mode => if k.definition = p.entry ∧ existing mode = inferred then some k else none
    | _ => none

theorem FrameCode.listed (entry : k.definition = p.entry) (hit : fetch p.code k = some i)
    (act : i.action = .guard c mode) : k ∈ p.inventory (existing mode) := by
  obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact List.mem_filterMap.mpr ⟨(k,i),by rw [eq]; exact List.mem_append_right l (.head _),
    by simp [act,entry]⟩

-- A zero-depth start admits the entire original transition relation.
-- For a nested start, exclude exactly the steps returning below its
-- incoming depth. A stop (including denial) always belongs to the prefix.
def InScope (depth : Nat) : Config → Prop
  | (.run t,_) => depth ≤ t.saved.length
  | (.stop ..,_) => True

def Within (code : Code) (depth : Nat) (i j : Config) :=
  Wide code i j ∧ InScope depth j

def Active (p : FrameCode) (pl : Plan) (stack : List (Saved Datum)) : Config → Prop
  | (.run t,u) => Executing p pl t u stack
  | (.stop ..,_) => True

def Covered (p : FrameCode) (targets : List Site) : Config → Prop
  | (.run t,u) => (t.id ≠ p.entry ∨ point t ∈ targets) → Guarded p.code t u.memory
  | (.stop ..,_) => True

theorem stopped (move : Wide code (.stop t reason,w) j) : False := by
  cases move with
  | canonical tick => obtain ⟨r,_⟩ := tick; exact nomatch r

theorem incoming (ok : check p targets pl) (input : p.Input s w.memory stack) :
    InductiveProof (Within p.code stack.length) (Active p pl stack) (Covered p targets) (.run s,w) := by
  refine ⟨During.resumed (start ok input),?_,?_⟩
  · rintro ⟨ctl,v⟩ ⟨next,u⟩ live ⟨move,inside⟩
    cases ctl with
    | stop => exact False.elim (stopped move)
    | run =>
      cases next with
      | stop => exact True.intro
      | run => exact preserves ok live move inside
  · rintro ⟨ctl,u⟩ live
    cases ctl with
    | stop => exact True.intro
    | run t =>
      intro selected
      cases live with
      | inside _ safe => exact safe
      | resumed inv =>
        have same : t.id = p.entry := by
          obtain ⟨_,_,_,pre,_⟩ := inv
          exact pre.definition
        obtain ⟨i,c,mode,hit,op,_,pre⟩ := at_target ok inv (selected.resolve_left (fun ne => ne same))
        intro j d b got act
        cases Option.some.inj (hit.symm.trans got)
        cases op.symm.trans act
        exact pre

-- Both components come from validate_sound on the same original. The
-- invariant retains reachability so that each visit specializes WideGuards
-- after the actual sequence of replies and arithmetic choices.
theorem root_proof (ok : check p targets pl) (input : p.Input s w.memory)
    (run : ∀ t u, WideReachable p.code (.run s,w) (.run t,u) → Executing p pl t u)
    (safe : WideGuards p targets (.run s,w)) :
    InductiveProof (Wide p.code) (fun i => WideReachable p.code (.run s,w) i ∧ Active p pl [] i)
      (Covered p targets) (.run s,w) := by
  refine ⟨⟨.start,run s w .start⟩,?_,?_⟩
  · rintro ⟨ctl,v⟩ ⟨next,u⟩ ⟨seen,live⟩ move
    refine ⟨.step seen move,?_⟩
    cases ctl with
    | stop => exact False.elim (stopped move)
    | run =>
      cases next with
      | stop => exact True.intro
      | run => exact preserves ok live move (Nat.zero_le _)
  · rintro ⟨ctl,u⟩ ⟨seen,_⟩
    cases ctl with
    | stop => exact True.intro
    | run t =>
      intro selected
      exact selected.elim (helper_guard ok input seen) (safe t u seen)

structure Certified (p : FrameCode) (targets : List Site) : Prop where
  root : ∀ s (w : World), p.Input s w.memory → Keeps (Wide p.code) (Covered p targets) (.run s,w)
  nested : ∀ s (w : World) stack, p.Input s w.memory stack →
    Keeps (Within p.code stack.length) (Covered p targets) (.run s,w)

theorem certify (wire : V31.decodeModule src = some m) (frame : recover m = some p)
    (ok : validate src candidate targets) : Certified p targets := by
  obtain ⟨a,b,pl,decoded,_,recoveredFrame,_,pass,result⟩ := validate_sound ok
  cases Option.some.inj (wire.symm.trans decoded)
  cases Option.some.inj (frame.symm.trans recoveredFrame)
  refine ⟨?_,fun _ _ _ input => (incoming pass input).keeps⟩
  intro s w input
  obtain ⟨run,safe,_⟩ := result s w input
  rw [← (recovered frame).1] at run
  exact (root_proof pass input run safe).keeps

end Safety
end Oath.BIR.Generic
