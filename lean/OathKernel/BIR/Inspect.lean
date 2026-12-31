import OathKernel.BIR.Quotation

/- A capture is an untrusted echo. Only derive and quote choose statements.
   The proof producer supplies the detached stream. Permission to leave a
   grant open is separate from the truth needed to use its conclusion. -/
namespace OathKernel.BIR
open GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000

structure Capture where
  subject : Subject
  roles : List Binding
  pin : Bytes

def site : Leaf := ⟨0,0,1,4⟩

def permit (k : BaseKey) (l : Leaf) := k.provider.isSome && decide (l = site)

def assemble (r : Review) (p : Plan) (q : Quotation) (η : Relations) : Job Nat where
  expected := r.subject
  consumerPin := q.pin
  root := q.root
  η := η
  permitted := fun l => permit r.key l
  required := Required r
  represents := fun x ρ => ρ = env x
  correct := fun a x => Derived r a p ∧ ClaimAt r p x

def admit (r : Review) (p : Plan) : Option Nat := do
  let k := r.key
  let v ← replay k p.reference k.witness
  if r.role.paired then
    if replay k p.implementation k.witness = some v then some v else none
  else some v

def Admitted (r : Review) (p : Plan) (v : Nat) :=
  Required r r.key.witness ∧ v < r.key.result.bound ∧ Runs p.reference r.key.witness v ∧
    (r.role.paired = true → Runs p.implementation r.key.witness v)

theorem admit_sound (h : Derived r actual p) (ok : admit r p = some v) : Admitted r p v := by
  obtain ⟨a,ref,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bound,run⟩ := replay_sound h.left ref
  split at ok
  · split at ok
    next right =>
      cases ok
      exact ⟨h.live,bound,run,fun _ => (replay_sound h.right right).2⟩
    contradiction
  next single => cases ok; exact ⟨h.live,bound,run,fun eq => (single eq).elim⟩

-- A Point replays both sides on the same permitted input. The graph
-- still ends at Base, so a candidate can never supply reference totality.
def pointCheck (k : BaseKey) (p : Plan) : Role → Bool
  | .point _ x a b => decide (x < k.input.bound ∧ a ≠ b ∧
      replay k p.reference x = some a ∧ replay k p.implementation x = some b)
  | _ => true

def Point (r : Review) (p : Plan) :=
  ∀ l x a b, r.role = .point l x a b → DistinctAt r p x a b

theorem point_sound (h : Derived r actual p) (ok : pointCheck r.key p r.role = true) :
    Point r p := by
  intro l x a b role
  rw [role,pointCheck] at ok
  obtain ⟨bound,ne,left,right⟩ := of_decide_eq_true ok
  exact ⟨bound,ne,(replay_sound h.left left).2,(replay_sound h.right right).2⟩

structure Receipt where
  plan : Plan
  quotation : Quotation
  admission : Nat
  evidence : Evidence

def inspect (r : Review) (c : Capture) (ds : Bytes) : Option Receipt := do
  let p ← derive r c.subject
  let q := quote r p
  if c.roles = q.roles ∧ q.Valid ∧ pointCheck r.key p r.role then
    let v ← admit r p
    let e ← JobAdapter.checkJob ⟨r.subject,q.pin,body q.root⟩ c.subject workCap c.pin ds (permit r.key)
    return ⟨p,q,v,e⟩
  else none

structure Inspected (r : Review) (c : Capture) (ds : Bytes) (t : Receipt) : Prop where
  read : derive r c.subject = some t.plan
  derived : Derived r c.subject t.plan
  quoted : t.quotation = quote r t.plan
  layout : t.quotation.Valid = true
  roles : c.roles = bindings r
  pinned : c.pin = t.quotation.pin
  replay : checkGraph workCap t.quotation.pin ds = some t.evidence
  literal : t.evidence.inputs = (t.quotation.pin,ds)
  root : t.evidence.last.frame.publicRows = t.quotation.root
  bound : ∀ η, Job.ExactBinding (assemble r t.plan t.quotation η) c.subject c.pin t.evidence
  witness : Admitted r t.plan t.admission
  point : Point r t.plan
  ordered : t.evidence.residual.Nodup
  exactSupport : ∀ l, l ∈ t.evidence.residual ↔ Exposed t.evidence.reg.net t.evidence.root l
  allowed : ∀ l ∈ t.evidence.residual, permit r.key l = true

variable {r : Review} {c : Capture} {ds : Bytes} {t : Receipt} {η : Relations}

theorem inspect_exact (ok : inspect r c ds = some t) : Inspected r c ds t := by
  unfold inspect at ok
  obtain ⟨p,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨v,live,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e,check,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have deriv := derive_exact read
    have fit := (quote_exact good.2.1).1
    obtain ⟨fresh,bound,allowed⟩ := (JobAdapter.check_job_correspondence
      (j := assemble r p (quote r p) (fun _ _ => False)) (permit := permit r.key)
      fit (fun _ => Iff.rfl)).mp check
    obtain ⟨d,_,_,_,uniq,support,_⟩ := graph_sound fresh
    have pin : c.pin = (quote r p).pin := bound.statement
    exact ⟨read,deriv,rfl,good.2.1,good.1,pin,pin ▸ fresh,
      d.exactInputs.trans (congrArg (·,ds) pin),bound.root,
      fun _ => ⟨deriv.literal,pin,bound.root⟩,admit_sound deriv live,point_sound deriv good.2.2,
      uniq,support,allowed⟩
  contradiction

theorem Inspected.admission (h : Inspected r c ds t) (η : Relations) :
    Job.Admission (assemble r t.plan t.quotation η) := by
  rw [h.quoted]
  exact ⟨_,env r.key.witness,h.witness.1,rfl,quote_premise ..⟩

theorem Inspected.accepted (h : Inspected r c ds t)
    (world : Holds t.evidence.reg t.evidence.root η) :
    Job.Accepted (assemble r t.plan t.quotation η) c.subject workCap c.pin ds t.evidence := by
  refine ⟨by rw [h.pinned]; exact h.replay,h.bound η,h.admission η,?_,?_,⟨h.allowed,world⟩⟩
  · rw [h.quoted]
    exact fun x _ => ⟨env x,rfl,quote_premise ..⟩
  rw [h.quoted]
  intro x ρ req rep _ conclusion
  change ρ = env x at rep
  subst ρ
  have d := h.derived
  have subj : Derived r r.subject t.plan := by rw [← d.literal]; exact d
  exact ⟨subj,quote_adequate (η := η) d req conclusion⟩

theorem inspect_sound (ok : inspect r c ds = some t) :
    Inspected r c ds t ∧
    (∀ η, Job.Admission (assemble r t.plan t.quotation η)) ∧
    ∀ η, Holds t.evidence.reg t.evidence.root η →
      Job.Accepted (assemble r t.plan t.quotation η) c.subject workCap c.pin ds t.evidence ∧
      ∀ x, Required r x → ClaimAt r t.plan x := by
  have h := inspect_exact ok
  refine ⟨h,h.admission,?_⟩
  intro η world
  have accepted := h.accepted world
  obtain ⟨_,_,_,_,_,_,sound⟩ := Job.consumer_sound accepted
  exact ⟨accepted,fun x req => (sound x req).2⟩

theorem closed (ok : inspect r c ds = some t) (empty : t.evidence.residual = []) :
    ∀ x, Required r x → ClaimAt r t.plan x :=
  ((inspect_sound ok).2.2 (fun _ _ => False)
    (Job.noResidual (assemble r t.plan t.quotation (fun _ _ => False)) empty).trueInWorld).2

-- Projecting the Base from a Pair means replaying a standalone graph.
-- Its Check and residual support cannot be inherited from the Pair.
theorem base_prefix (k : BaseKey) (p : Plan) (candidate : Link) :
    (quote ⟨k,.base⟩ p).pin = [71,3,1,0] ++ (base k p.reference).part ∧
    (quote ⟨k,.pair candidate⟩ p).pin =
      [71,3,2,0] ++ (base k p.reference).part ++ (pair k p).part (base k p.reference) ∧
    ∀ x a b, (quote ⟨k,.point candidate x a b⟩ p).pin = (quote ⟨k,.base⟩ p).pin :=
  ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem recheck_base (ok : inspect r c ds = some t) (role : r.role.paired = false)
    (world : Holds t.evidence.reg t.evidence.root η) :
    checkGraph workCap ([71,3,1,0] ++ (base r.key t.plan.reference).part) ds = some t.evidence ∧
    ∀ x, Required r x → TotalAt r t.plan x := by
  obtain ⟨h,_,use⟩ := inspect_sound ok
  have replay := h.replay
  rw [h.quoted] at replay
  simp only [quote,role,Bool.false_eq_true,ite_false,Quotation.pin] at replay
  exact ⟨replay,fun x req => ((use η world).2 x req).1⟩

end OathKernel.BIR
