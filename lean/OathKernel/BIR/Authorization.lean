import OathKernel.BIR.VisitJob
import Oath.BIR.Generic.CallEdits
import Oath.Ground.Gate

/- Only an empty support can authorize an unconditional edit. Close the
   graph before converting normal executions to coverage of the proposed
   physical batch. A consumer's permission for a provider is insufficient. -/
namespace OathKernel.GroundBridge
open Oath.BIR.Generic Oath.Ground BIR
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000

def unconditional (e : GraphCheck.Evidence) := e.residual.isEmpty

theorem residual_refused (used : l ∈ e.residual) : unconditional e = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [List.isEmpty_iff.mp ok] at used
  contradiction

-- This word adapter has a deterministic packet semantics. Exclude both
-- scalar and lane floating operations before lifting to Wide visits.
def integer (p : Code) := p.all fun i => !i.2.action.floating

theorem ordinary (ok : integer p) (e : Wide p i j) : Step (dispatch p) i j := by
  have plain {k a} (hit : fetch p k = some a) : a.action.floating = false := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have mem : (k,a) ∈ p := by rw [eq]; exact List.mem_append_right l (.head _)
    exact Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp ok _ mem)
  cases e with
  | canonical h => exact h
  | scalar hit op | lanes hit op =>
    have h := plain hit
    rw [op] at h
    contradiction

theorem reached (ok : integer p) (seen : Oath.BIR.Generic.Visits (Wide p) i j) :
    Reachable p i j := by
  induction seen with
  | start => exact .start
  | step _ e ih => exact .step ih (ordinary ok e)

theorem covers {m : V31.Module} {v : GroundGate.Pair}
    (read : V31.decodeModule v.original = some m) (plain : integer m.image.code)
    (valid : Batch.validate v.requests v.original v.candidate)
    (runs : ∀ i, dom i → ∃ n, Execution m.image.code i (.returned (.word n))) :
    Batch.Covers m.image.code v.requests dom := by
  obtain ⟨_,wire,_,exactBytes⟩ := Batch.validated valid
  rw [V31.decode,read,Option.map_some] at wire
  cases wire
  rintro i input ⟨ctl,w⟩ visit
  cases ctl with
  | stop => trivial
  | run s =>
    obtain ⟨_,h⟩ := runs i input
    exact fun r mem atSite => exactBytes.authorized (h.safe _) r mem s w
      ⟨reached plain visit,atSite⟩

theorem preserved {m : V31.Module} {v : GroundGate.Pair}
    (read : V31.decodeModule v.original = some m)
    (valid : Batch.validate v.requests v.original v.candidate)
    (proof : Batch.Covers m.image.code v.requests dom) : GroundGate.Preserved v dom := by
  apply Batch.sound valid
  intro _ wire _
  rw [V31.decode,read,Option.map_some] at wire
  cases wire
  exact proof

-- A fueled batch covers the actual verified starts of the implementation
-- only. It cannot grant an unbounded word or slice ABI by itself.
def VisitRoots (r : BIR.Visits.Request) (t : BIR.Visits.Receipt) (i : Config) :=
  ∃ x ∈ r.required, BIR.Visits.Started t.programs.right x i

theorem same_start (a : BIR.Visits.Started p x i) (b : BIR.Visits.Started p x j) : i = j := by
  cases p <;> cases x <;> first | contradiction | exact a.2.2.trans b.2.2.symm

theorem visit_pdo {v : GroundGate.Pair} {r : BIR.Visits.Request}
    (check : BIR.Visits.inspect r s pin proof = some t)
    (same : raw r.other.link.bytes = v.original)
    (valid : Batch.validate v.requests v.original v.candidate)
    (plain : ∀ m, V31.decodeModule v.original = some m → integer m.image.code) :
    t.evidence.residual = [] ∧ GroundGate.Preserved v (VisitRoots r t) := by
  have h := BIR.Visits.inspect_sound check
  obtain ⟨m,linked⟩ := (BIR.Visits.prepare_exact h.read).right
  have read := linked.1
  rw [same] at read
  refine ⟨h.closed,preserved read valid (covers read (plain _ read) valid ?_)⟩
  rintro i ⟨x,mem,init⟩
  obtain ⟨n,_,_,_,_,a,link,j,start,run,_⟩ := h.all mem
  cases Option.some.inj (link.1.symm.trans linked.1)
  exact ⟨n,(same_start init start).symm ▸ run⟩

structure Packet where
  review : Review
  capture : Capture
  proof : Bytes

def Packet.check (a : Packet) := inspect a.review a.capture a.proof

def implementation (r : Review) (p : BIR.Plan) : Side :=
  if r.role.paired then p.implementation else p.reference

def Packet.matches (a : Packet) (name ws : List Nat) (v : GroundGate.Pair) (t : Receipt) :=
  let r := a.review
  let i := implementation r t.plan
  decide ((r.role = .base ∨ r.role.paired = true) ∧ raw r.other.name = name ∧
    ws = [r.key.input.ty.width] ∧ raw r.other.bytes = v.original ∧ i.slot = 0) &&
    integer i.image.image.code

def authorizePDO (a : Packet) (name ws : List Nat) (v : GroundGate.Pair) : Bool :=
  a.check.any fun t => unconditional t.evidence && a.matches name ws v t &&
    Batch.validate v.requests v.original v.candidate

theorem refuse_pdo (ok : a.check = some t) (used : l ∈ t.evidence.residual) :
    authorizePDO a name ws v = false := by
  rw [authorizePDO,ok,Option.any_some,residual_refused used]
  rfl

structure Authority (a : Packet) (name ws : List Nat) (v : GroundGate.Pair) (t : Receipt) : Prop where
  inspected : Inspected a.review a.capture a.proof t
  closed : t.evidence.residual = []
  accepted : Job.Accepted (assemble a.review t.plan t.quotation (fun _ _ => False))
    a.capture.subject GraphCheck.workCap a.capture.pin a.proof t.evidence
  role : a.review.role = .base ∨ a.review.role.paired = true
  symbol : raw a.review.other.name = name
  widths : ws = [a.review.key.input.ty.width]
  wire : raw a.review.other.bytes = v.original
  slot : (implementation a.review t.plan).slot = 0
  plain : integer (implementation a.review t.plan).image.image.code
  valid : Batch.validate v.requests v.original v.candidate
  runs : ∀ x, Required a.review x → ∃ n, n < a.review.key.result.bound ∧
    Runs t.plan.reference x n ∧ Runs (implementation a.review t.plan) x n

theorem authorize_sound (pass : authorizePDO a name ws v) : ∃ t, Authority a name ws v t := by
  obtain ⟨t,check,pass⟩ := (Option.any_eq_true ..).mp pass
  obtain ⟨both,valid⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨empty,matchPin⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨shape,plain⟩ := Bool.and_eq_true_iff.mp matchPin
  obtain ⟨role,symbol,widths,wire,slot⟩ := of_decide_eq_true shape
  have closed := List.isEmpty_iff.mp empty
  have h := inspect_exact check
  have yes := h.accepted (Job.noResidual (assemble a.review t.plan t.quotation
    (fun _ _ => False)) closed).trueInWorld
  refine ⟨t,h,closed,yes,role,symbol,widths,wire,slot,plain,valid,?_⟩
  intro x req
  have claim := BIR.closed check closed x req
  unfold implementation
  split
  next pair => exact claim.2 pair
  obtain ⟨n,bound,run⟩ := claim.1
  exact ⟨n,bound,run,run⟩

variable {a : Packet} {t : Receipt} {v : GroundGate.Pair} {name ws : List Nat}

theorem Authority.selected (h : Authority a name ws v t) :
    Selected a.review.key a.review.other (implementation a.review t.plan) := by
  unfold implementation
  split
  · exact h.inspected.derived.right
  next single =>
    have eq : a.review.other = a.review.key.original := by
      rw [Review.other,h.role.resolve_right single]
    rw [eq]
    exact h.inspected.derived.left

theorem Authority.read (h : Authority a name ws v t) :
    V31.decodeModule v.original = some (implementation a.review t.plan).image := by
  rw [← h.wire]; exact h.selected.decoded

end OathKernel.GroundBridge
