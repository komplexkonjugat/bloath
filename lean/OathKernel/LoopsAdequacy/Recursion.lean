import OathKernel.LoopsAdequacy.Loops
import Oath.BIR.Generic.CallDomain
import Oath.BIR.Generic.CallEdits
import Oath.BIR.Generic.CounterExecution
import Oath.BIR.Generic.ObservationRun

/- A comparison quantifies independently over each side's depth. The
   reference consumer selects both entries and the interval before
   replay. Only the reference must deny inputs outside that interval. -/
namespace OathKernel.LoopsAdequacy
open Oath.BIR Oath.BIR.Generic
open Recursion (Side)
open Scalar (Inputs)

set_option backward.match.sparseCases false

namespace Task
variable {X Y : Type}

-- A sum of starts gives the *same* interpretation to the induction
-- relation throughout a paired job. Each arm retains its own depth.
def both (l : Task X) (r : Task Y) : Task (Sum X Y) where
  required := Sum.elim l.required r.required
  depth := Sum.elim l.depth r.depth
  stage := Sum.elim l.stage r.stage
  result := Sum.elim l.result r.result

theorem paired {l : Task X} {r : Task Y} (left : l.Steps) (right : r.Steps)
    (ok : Replay f expected actual) :
    (∀ x, l.required x → l.result x) ∧ (∀ y, r.required y → r.result y) := by
  have steps : (l.both r).Steps := by
    obtain ⟨x,valid⟩ := left.live
    refine ⟨⟨.inl x,valid⟩,?_,?_,?_⟩
    · rintro (a|b)
      · exact left.base a
      · exact right.base b
    · rintro (a|b)
      · exact left.next a
      · exact right.next b
    · rintro (a|b)
      · exact left.finish a
      · exact right.finish b
  have done := sound steps ok
  exact ⟨fun x => done (.inl x),fun y => done (.inr y)⟩

end Task

variable {src dst : Image} {p q : V31.Module} {l r : Side} {budget : Nat}
  {plan : Recursion.Plan} {b : Recursion.Body} {request : Selection} {actual : Subject}
  {c : Scalar.Contract} {depth : Inputs → Nat}
  {spec : Function} {first second : Nat} {left right : Nat → Nat}

-- The first recursive demand is mandatory. A failed reply cannot be
-- hidden by a sibling or by a later return in the caller.
theorem native_recursive_rank (step : Recursion.Progress mode b inv rank post)
    (entry : ∀ more, Rank.Replies inv rank (Recursion.Meets post) k more →
      want (Report.callEntry mode b x more))
    (valid : inv n) (edge : Recursion.first (fun _ => n) b.step = some j) :
    Report.Local mode x k want (.calls plan b) ∧ rank j < rank n :=
  ⟨⟨inv,rank,Recursion.Meets post,step,entry⟩,step.decreases valid edge⟩

theorem native_recursive_contract (h : ContractProof src p (.calls plan b) budget c depth)
    (ok : Replay .calls (subject .calls request src) actual) :
    actual = subject .calls request src ∧ V31.decodeModule src.bytes = some p ∧
    Recursion.layout p c.name = some plan ∧ c.Adequate p plan.signature :=
  ⟨ok.exact,h.decoded,h.name ▸ h.path.1,h.sound ok⟩

theorem native_recursive_bounded (h : BoundedProof src p (.calls plan b) budget spec first left)
    (ok : Replay .calls (subject .calls spec.selection src) actual) :
    actual = subject .calls spec.selection src ∧ V31.decodeModule src.bytes = some p ∧
    Recursion.layout p src.name = some plan ∧ spec.Adequate first p plan.signature :=
  ⟨ok.exact,h.decoded,h.path.1,h.of_runs (Task.sound h.steps ok)⟩

-- Scalar reconstruction inlines all acyclic helper frames. A normal
-- exit of the linked module justifies edits at any visited call depth.
theorem native_helper_edits {layout : Scalar.Layout} {path : Scalar.Path}
    (h : ContractProof src p (.scalar layout path) budget c depth)
    (ok : Replay .calls (subject .calls request src) actual)
    (valid : Scalar.Represents c.params x) (yes : c.pre.eval x = some true)
    (edit : Batch.validate rs src.bytes dst.bytes = true) :
    c.Adequate p layout ∧ V31.decode dst.bytes = some (Batch.candidate p.image rs) ∧
      Batch.Exact p.image rs src.bytes dst.bytes ∧
      Equivalent p.image.code (Batch.candidate p.image rs).code (Scalar.start layout x .contract) := by
  have good := h.sound ok
  obtain ⟨_,fin,_⟩ := (good.point x valid).returns yes
  exact ⟨good,fin.edited h.decoded edit⟩

theorem native_caller_blame {s : Oath.BIR.Generic.State}
    (saved : s.saved = caller :: rest)
    (site : fetch code ⟨caller.id,caller.frame.block,caller.frame.pc⟩ = some call)
    (hit : fetch code (point s) = some i) (trap : i.action = .trap 4) (w : World) :
    (∀ j, Step (dispatch code) (.run s,w) j ↔
      j = (.stop s (.trap 4 call.origin (some caller.id)),{w with memory := w.memory.unwind})) ∧
    OCV.stopped code s (.trap 4 call.origin (some caller.id)) =
      some (.trap 4 (caller.id,call.origin) (some (s.id,i.origin))) := by
  obtain ⟨siteEq,step⟩ := caller_blame saved site hit trap w
  refine ⟨step,?_⟩
  change (fetch code (point s)).bind (fun inst =>
    if inst.action = .trap 4 ∧ s.saved.isEmpty = false ∧
        blame code s 4 inst.origin = (caller.id,call.origin) then
      some (OCV.Result.trap 4 (caller.id,call.origin) (some (s.id,inst.origin))) else none) = _
  rw [hit,Option.bind_some,ite_eq_left ⟨trap,by rw [saved]; rfl,siteEq⟩]

theorem native_recursive_refuse_fault
    (valid : Scalar.Represents c.params x)
    (stop : Reachable p.image.code (Scalar.start plan.signature x .contract) (.stop s e,w))
    (bad : ¬ Scalar.NormalOrDenied e) :
    ¬ (ContractProof src p (.calls plan b) budget c depth ∧
      Replay .calls (subject .calls request src) actual) := by
  rintro ⟨h,ok⟩
  exact ((h.sound ok).point x valid).total.refuse bad stop

theorem native_recursive_refuse_infinite (valid : spec.domain x = true)
    (stream : Infinite p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs x) .frozen) seq) :
    ¬ (BoundedProof src p (.calls plan b) budget spec first left ∧
      Replay .calls (subject .calls spec.selection src) actual) := by
  rintro ⟨h,ok⟩
  exact ((native_recursive_bounded h ok).2.2.2.point x valid).2.terminates _ stream

theorem native_recursive_refuse_unchanged (valid : spec.domain x = true)
    (enter : Recursion.first (Scalar.Bounded.inputs x) b.entry = some n)
    (again : Recursion.first (fun _ => n) b.step = some n) :
    ¬ (BoundedProof src p (.calls plan b) budget spec first left ∧
      Replay .calls (subject .calls spec.selection src) actual) := by
  rintro ⟨h,ok⟩
  obtain ⟨e,ans,_⟩ := Task.sound h.steps ok x valid
  change Scalar.Answers (b.run .frozen (Scalar.Bounded.inputs x) (left x)) e at ans
  rw [Recursion.unchanged enter again] at ans
  exact ans

-- Both reconstructions must be the ones chosen by the consumer's
-- selection algorithm, including the entry layout and helper tables.
structure Selected (src : Image) (p : V31.Module) (a : Side) (budget : Nat) : Prop where
  decoded : V31.decodeModule src.bytes = some p
  selected : Side.select p src.name budget = some a

structure EquivalentRuns (spec : Function) (first second : Nat) (p q : V31.Module)
    (l r : Scalar.Layout) : Prop where
  reference : spec.Adequate first p l
  implementation : spec.Adequate second q r
  substitute : ∀ x, spec.domain x = true → ∃ v,
    Scalar.Bounded.Returns p l x v ∧ Scalar.Bounded.Returns q r x v ∧ v = spec.value x

theorem native_recursive_equiv
    (one : BoundedProof src p l budget spec first left)
    (two : BoundedProof dst q r budget spec second right)
    (selectL : Side.select p src.name budget = some l)
    (selectR : Side.select q dst.name budget = some r)
    (ok : Replay .calls (subject .calls spec.selection src (some dst)) actual) :
    actual = subject .calls spec.selection src (some dst) ∧
    Linked src p l budget ∧ Linked dst q r budget ∧
    EquivalentRuns spec first second p q l.signature r.signature := by
  obtain ⟨x,y⟩ := Task.paired one.steps two.steps ok
  have u := one.of_runs x
  have v := two.of_runs y
  exact ⟨ok.exact,⟨one.decoded,Side.selected selectL⟩,⟨two.decoded,Side.selected selectR⟩,
    u,v,fun n h => ⟨_,u.point n h,v.point n h,rfl⟩⟩

namespace Direct
variable {ref : Reference.Request}

def returns (v : Nat) (answer : Scalar.Answer) := answer = .returned v

-- The consumer need not choose a value function. For each point, prove
-- both local rules with the same result and instantiate them independently.
def task (ref : Reference.Request) (p : V31.Module) (l : Side) (fuel : Nat → Nat) : Task Nat where
  required := fun n => ref.interval.inside n = true
  depth := fuel
  stage := fun n k => ∀ v, Report.Local .frozen (Scalar.Bounded.inputs n) (fuel n) (returns v) l →
    Report.Stage .frozen (Scalar.Bounded.inputs n) (fuel n) (returns v) k l
  result := fun n => ∀ v, Report.Local .frozen (Scalar.Bounded.inputs n) (fuel n) (returns v) l →
    Execution p.image.code (Scalar.start l.signature (Scalar.Bounded.inputs n) .frozen) (.returned (.word v))

theorem fits (top : ref.interval.hi < 2^ref.input.bits) (yes : ref.interval.inside n = true) :
    n < 2^ref.input.bits :=
  Nat.lt_of_le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2) top

theorem steps (link : l.Linked p name budget) (params : l.signature.params.map Prod.snd = [ref.input])
    (top : ref.interval.hi < 2^ref.input.bits) (live : ref.interval.inside ref.witness = true) :
    (task ref p l left).Steps := by
  refine ⟨⟨_,live⟩,fun _ _ _ h => Report.zero h,
    fun _ _ _ ih v h => Report.next (ih v h),?_⟩
  intro n valid ih v h
  have result := Report.finish h (ih v h)
  apply Report.execute (n := left n) link (input_fits params (fits top valid))
  rw [show Report.run .frozen (Scalar.Bounded.inputs n) (left n) l = .returned v from result]
  rfl

end Direct

structure ReferenceProof (src dst : Image) (p q : V31.Module) (l r : Side)
    (budget : Nat) (ref : Reference.Request) (left right : Nat → Nat) : Prop where
  reference : Selected src p l budget
  implementation : Selected dst q r budget
  names : src.name = ref.reference ∧ dst.name = ref.implementation
  signature : Recursion.Direct.shape ref l.signature r.signature
  excludes : Recursion.Prefix.accepts ref.interval ref.input l.prefixOf = true
  live : ref.interval.inside ref.witness = true
  localRule : ∀ n, ref.interval.inside n = true → ∃ v,
    Report.Local .frozen (Scalar.Bounded.inputs n) (left n) (Direct.returns v) l ∧
    Report.Local .frozen (Scalar.Bounded.inputs n) (right n) (Direct.returns v) r

variable {ref : Reference.Request}

theorem native_recursive_reference (h : ReferenceProof src dst p q l r budget ref left right)
    (ok : Replay .calls (subject .calls request src (some dst)) actual) :
    actual = subject .calls request src (some dst) ∧
    V31.decodeModule src.bytes = some p ∧ V31.decodeModule dst.bytes = some q ∧
    l.Linked p ref.reference budget ∧ r.Linked q ref.implementation budget ∧
    Recursion.Direct.Adequate ref p q l.signature r.signature := by
  have a := Side.selected h.reference.selected
  have b := Side.selected h.implementation.selected
  rw [h.names.1] at a
  rw [h.names.2] at b
  obtain ⟨_,_,params,other,_,_,top⟩ := h.signature
  obtain ⟨one,two⟩ := Task.paired
    (Direct.steps (left := left) a params top h.live)
    (Direct.steps (left := right) b other top h.live) ok
  have point (x) (yes : ref.interval.inside x = true) :
      x < 2^ref.input.bits ∧ Recursion.Direct.Agree p q l.signature r.signature x := by
    obtain ⟨v,u,w⟩ := h.localRule x yes
    exact ⟨Direct.fits top yes,v,one x yes v u,two x yes v w⟩
  exact ⟨ok.exact,h.reference.decoded,h.implementation.decoded,a,b,h.signature,point,
    fun _ small out => Side.denies a (input_fits params small)
      (Recursion.Prefix.outside h.excludes small out),h.live,(point _ h.live).2⟩

theorem native_reference_refuse {point : OCV.Point} (inside : ref.interval.inside x = true)
    (reference : OCV.run p.image.code steps
      (Scalar.start l.signature (Scalar.Bounded.inputs x) .frozen) = some (.normal v))
    (seen : OCV.confirm q.image.code steps
      (Scalar.start r.signature (Scalar.Bounded.inputs x) .frozen) [.u64 x] point = true)
    (matchesValue : point.expected.all (fun a => decide (a = v)) = true) :
    ¬ (ReferenceProof src dst p q l r budget ref left right ∧
      Replay .calls (subject .calls request src (some dst)) actual) := by
  rintro ⟨h,ok⟩
  obtain ⟨_,_,_,_,_,runs⟩ := native_recursive_reference h ok
  obtain ⟨n,one,two⟩ := (runs.point x inside).2
  obtain ⟨expected,diff⟩ := OCV.reference_diff seen reference matchesValue
  cases expected.deterministic one
  exact diff two

end OathKernel.LoopsAdequacy
