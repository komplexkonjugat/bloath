import OathKernel.LoopsAdequacy.Ranked

/- The same contract and signed specification can be used with a loop,
   an acyclic helper path or a recursive body. The caller supplies local
   progress for the recovered path. Replay closes the induction. -/
namespace OathKernel.LoopsAdequacy
open Oath.BIR Oath.BIR.Generic
open Scalar (Inputs Contract)
open Recursion (Side)

set_option backward.match.sparseCases false

structure Linked (src : Image) (p : V31.Module) (a : Side) (budget : Nat) : Prop where
  decoded : V31.decodeModule src.bytes = some p
  path : a.Linked p src.name budget

def contractExit (c : Contract) (x : Inputs) (e : Exit) :=
  (c.pre.eval x = some false ∧ e = .denied) ∨
    ∃ n, c.pre.eval x = some true ∧ e = .returned (.word n) ∧ c.post.holds x n

def contractQuery (c : Contract) (depth : Inputs → Nat) : Report.Query Inputs :=
  ⟨.contract,id,Scalar.Represents c.params,depth,contractExit c⟩

structure ContractProof (src : Image) (p : V31.Module) (a : Side) (budget : Nat)
    (c : Contract) (depth : Inputs → Nat) : Prop extends Linked src p a budget where
  name : src.name = c.name
  inScope : c.inScope = true
  signature : c.shape a.signature
  live : c.pre.eval (Scalar.values c.witness) = some true
  localRule : ∀ x, Scalar.Represents c.params x →
    Report.Local .contract x (depth x) ((contractQuery c depth).expects x) a

variable {src : Image} {p : V31.Module} {a : Side} {budget : Nat}
  {request : Selection} {actual : Subject} {c : Contract} {depth : Inputs → Nat}

theorem ContractProof.sound (h : ContractProof src p a budget c depth)
    (ok : Replay f (subject f request src) actual) : c.Adequate p a.signature := by
  have scope := h.inScope
  simp only [Scalar.Contract.inScope,Bool.and_eq_true] at scope
  have witness := Scalar.witness_represents scope.1.2
  let q := contractQuery c depth
  have ready : q.Ready a := by
    intro x req
    refine ⟨?_,h.localRule x req⟩
    rw [h.signature.1]
    exact req.1
  have run := Task.sound (q.steps h.path ⟨_,witness⟩ ready) ok
  have point : ∀ x, Scalar.Represents c.params x → c.Point p a.signature x := by
    intro x valid
    obtain ⟨e,_,execution,post⟩ := run x valid
    have defined : c.pre.defined.eval x = true := by
      cases eq : c.pre.defined.eval x with
      | true => rfl
      | false =>
        rcases post with ⟨bad,_⟩ | ⟨_,bad,_,_⟩ <;> simp [Scalar.Clause.eval,eq] at bad
    rcases post with ⟨pre,rfl⟩ | ⟨n,pre,rfl,result⟩
    · exact ⟨defined,fun yes => by rw [pre] at yes; contradiction,
        fun _ => execution,fun _ => pre⟩
    · refine ⟨defined,fun _ => ⟨n,execution,result⟩,?_,?_⟩
      · intro no; rw [pre] at no; contradiction
      · intro denied; cases execution.deterministic denied
  exact ⟨h.signature,point,witness,h.live,(point _ witness).returns h.live⟩

-- Domain and result are consumer data. The signed representation bound
-- is required for every included point, even when the result is constant.
structure Function where
  selection : Selection
  domain : Nat → Bool
  value : Nat → Nat

namespace Function
variable (c : Function)

def query (depth : Nat → Nat) : Report.Query Nat :=
  ⟨.frozen,Scalar.Bounded.inputs,fun n => c.domain n = true,depth,
    fun n e => e = .returned (.word (c.value n))⟩

structure Adequate (c : Function) (witness : Nat) (p : V31.Module) (l : Scalar.Layout) : Prop where
  signature : Scalar.Bounded.shape l
  point : ∀ n, c.domain n = true → Scalar.Bounded.Returns p l n (c.value n)
  admitted : c.domain witness = true ∧ Scalar.Bounded.Returns p l witness (c.value witness)

end Function

theorem input_fits {l : Scalar.Layout} (params : l.params.map Prod.snd = [ty])
    (fit : x < 2^ty.bits) :
    Scalar.InBounds (l.params.map Prod.snd) (Scalar.Bounded.inputs x) := by
  rw [params]
  intro i t slot
  cases i with
  | zero => cases slot; exact fit
  | succ => contradiction

structure BoundedProof (src : Image) (p : V31.Module) (a : Side) (budget : Nat)
    (spec : Function) (witness : Nat) (depth : Nat → Nat) : Prop extends Linked src p a budget where
  signature : Scalar.Bounded.shape a.signature
  live : spec.domain witness = true
  localRule : ∀ n, spec.domain n = true → n < 2^63 ∧
    Report.Local .frozen (Scalar.Bounded.inputs n) (depth n) ((spec.query depth).expects n) a

variable {spec : Function} {witness : Nat} {visits : Nat → Nat}

theorem BoundedProof.steps (h : BoundedProof src p a budget spec witness visits) :
    ((spec.query visits).task p a).Steps := by
  let q := spec.query visits
  have ready : q.Ready a := by
    intro n valid
    obtain ⟨small,rule⟩ := h.localRule n valid
    exact ⟨input_fits h.signature.1 small,rule⟩
  exact q.steps h.path ⟨_,h.live⟩ ready

theorem BoundedProof.of_runs (h : BoundedProof src p a budget spec witness visits)
    (run : ∀ n, spec.domain n = true → ((spec.query visits).task p a).result n) :
    spec.Adequate witness p a.signature := by
  have point (n : Nat) (valid : spec.domain n = true) :
      Scalar.Bounded.Returns p a.signature n (spec.value n) := by
    obtain ⟨e,_,done,eq⟩ := run n valid
    exact ⟨(h.localRule n valid).1,eq ▸ done⟩
  exact ⟨h.signature,point,h.live,point witness h.live⟩

variable {plan : Loops.Plan} {path : Loops.Path}

theorem native_loop_contract (h : ContractProof src p (.loop plan path) budget c depth)
    (ok : Replay .loop (subject .loop request src) actual) :
    actual = subject .loop request src ∧ V31.decodeModule src.bytes = some p ∧
    Loops.layout p c.name = some plan ∧ c.Adequate p plan.signature :=
  ⟨ok.exact,h.decoded,h.name ▸ h.path.1,h.sound ok⟩

theorem native_loop_bounded (h : BoundedProof src p (.loop plan path) budget spec witness visits)
    (ok : Replay .loop (subject .loop spec.selection src) actual) :
    actual = subject .loop spec.selection src ∧ V31.decodeModule src.bytes = some p ∧
    Loops.layout p src.name = some plan ∧ spec.Adequate witness p plan.signature :=
  ⟨ok.exact,h.decoded,h.path.1,h.of_runs (Task.sound h.steps ok)⟩

-- A selected backedge must both preserve all live cells at the new
-- header and decrease the measure for the very transfer it takes.
theorem native_loop_frame {cut : Loops.Cut} {body : Loops.Resume → Loops.Resume}
    {inv : Oath.BIR.Values → Prop} [DecidablePred inv]
    (frame : Loops.Agrees l x old store state) (snap : cut.snapshot store = some fields)
    (step : Loops.Progress body inv rank post) (valid : inv old)
    (edge : ∀ more, body more old = more (Loops.transfer x old fields)) :
    let new := Loops.transfer x old fields
    Loops.Agrees l x new cut.frame (state.goto cut.header) ∧ inv new ∧ rank new < rank old :=
  ⟨frame.snapshot snap,step.preserves valid edge,step.decreases valid edge⟩

theorem native_loop_termination (h : ContractProof src p (.loop plan path) budget c depth)
    (ok : Replay .loop (subject .loop request src) actual) (valid : Scalar.Represents c.params x) :
    let i := Scalar.start plan.signature x .contract
    ∃ e, Execution p.image.code i e ∧ Scalar.NormalOrDenied e ∧
      (∀ stream, ¬ Infinite p.image.code i stream) ∧
      ∀ z, Execution p.image.code i z → z = e := by
  obtain ⟨e,fin,good⟩ := ((native_loop_contract h ok).2.2.2.point x valid).total
  exact ⟨e,fin,good,fin.terminates,fun _ => fin.deterministic⟩

-- A concrete conflicting execution rules out *every* proposed ranking
-- and traversal budget for the same selected program and contract.
theorem native_loop_refuse_hit (dec : V31.decodeModule src.bytes = some p)
    (layout : Loops.layout p c.name = some plan) (post : c.post = .firstHit size written)
    (valid : Scalar.Represents c.params x) (inside : c.pre.eval x = some true)
    (run : Execution p.image.code (Scalar.start plan.signature x .contract) (.returned (.word i)))
    (wrong : ¬ Loops.FirstHit size x i) :
    ¬ (∃ q other, ContractProof src q (.loop other path) budget c depth ∧
      Replay .loop (subject .loop request src) actual) := by
  rintro ⟨q,other,h,ok⟩
  obtain ⟨_,decoded,selected,good⟩ := native_loop_contract h ok
  cases Option.some.inj (dec.symm.trans decoded)
  cases Option.some.inj (layout.symm.trans selected)
  obtain ⟨n,fin,result⟩ := (good.point _ valid).returns inside
  cases fin.deterministic run
  rw [post] at result
  cases written with
  | none => exact wrong result
  | some => exact wrong result.1

theorem native_loop_refuse_point (yes : spec.domain n = true)
    (stop : Reachable p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen)
      (.stop s e,w)) (wrong : e ≠ .returned (.word (spec.value n))) :
    ¬ (BoundedProof src p (.loop plan path) budget spec witness visits ∧
      Replay .loop (subject .loop spec.selection src) actual) := by
  rintro ⟨h,ok⟩
  exact wrong (((native_loop_bounded h ok).2.2.2.point n yes).2.unique stop)

end OathKernel.LoopsAdequacy
