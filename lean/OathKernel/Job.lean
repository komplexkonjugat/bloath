import OathKernel.GraphCheck.Wire

/-!
The consumer fixes the job, including the representation of starts, before
receiving a proof. Equality here is literal, including the order of the
linked artifacts and edits. The proof producer supplies no interpretation.

This proves composition with GraphCheck. A BIR v33 application must still construct
the adapter from Oath.Source, prove coverage for its entries and nested
calls, and discharge guard safety, simultaneous edits and release behavior.
Wasm and X64 require their respective target adequacy proofs. The concrete
control below uses a separately tagged source fragment.
-/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive JobTarget where
  | sourceFragment
  | bir33 (profile : Bytes)
  | wasm (profile : Bytes)
  | x64 (profile : Bytes)
  deriving DecidableEq

structure EditSite where
  fn : Nat
  block : Nat
  instruction : Nat
  deriving DecidableEq

structure Subject where
  target : JobTarget
  entry : Bytes
  linked : List Bytes
  original : Bytes
  edits : List EditSite
  candidate : Bytes
  released : Bytes
  domain : Bytes
  observation : Bytes
  externalPolicy : Bytes
  deriving DecidableEq

structure Job (Start : Type) where
  expected : Subject
  consumerPin : Bytes
  root : List Row
  η : Relations
  permitted : GraphCheck.Leaf → Prop
  required : Start → Prop
  represents : Start → Env → Prop
  correct : Subject → Start → Prop

namespace Job

variable {S : Type} {j : Job S} {a : Subject} {pin proof : Bytes}
  {budget : Nat} {e : GraphCheck.Evidence}

def premise (j : Job S) (ρ : Env) :=
  (semantics j.root j.η (j.root.getLast?.getD {op := 0}).a ρ).2

def conclusion (j : Job S) (ρ : Env) :=
  (semantics j.root j.η (j.root.getLast?.getD {op := 0}).b ρ).2

/-- Literal equality of the supplied subject, consumer pin and public root.
    This does not derive the pin from a BIR v33 `Subject`. In production the
    consumer must construct the job from the program and supply non-vacuous
    correctness semantics for its required starts and released artifact. -/
structure ExactBinding (j : Job S) (a : Subject) (pin : Bytes) (e : GraphCheck.Evidence) : Prop where
  subject : a = j.expected
  statement : pin = j.consumerPin
  root : e.last.frame.publicRows = j.root

/-- The start type and representation are consumer data, independent of
    the evidence. Exhibit an actual start that satisfies the VC premise. -/
def Admission (j : Job S) :=
  ∃ s ρ, j.required s ∧ j.represents s ρ ∧ j.premise ρ

def Coverage (j : Job S) :=
  ∀ s, j.required s → ∃ ρ, j.represents s ρ ∧ j.premise ρ

def Adequacy (j : Job S) :=
  ∀ s ρ, j.required s → j.represents s ρ → j.premise ρ →
    j.conclusion ρ → j.correct j.expected s

/-- Permission is site-specific. Holds additionally requires a loaded grant
    and truth at every environment in this one consumer-selected world. -/
structure AuthorizedResidual (j : Job S) (e : GraphCheck.Evidence) : Prop where
  allowed : ∀ l ∈ e.residual, j.permitted l
  trueInWorld : GraphCheck.Holds e.reg e.root j.η

theorem noResidual (j : Job S) (empty : e.residual = []) : AuthorizedResidual j e := by
  constructor
  · rw [empty]; intro _ h; contradiction
  unfold GraphCheck.Holds
  unfold GraphCheck.Evidence.residual at empty
  rw [empty]; intro _ h; contradiction

/-- Proof obligations for a consumer verdict. Only the graph replay is
    decided by the graph checker. Missing semantic obligations block use. -/
structure Accepted (j : Job S) (a : Subject) (budget : Nat) (pin proof : Bytes)
    (e : GraphCheck.Evidence) : Prop where
  checked : GraphCheck.checkGraph budget pin proof = some e
  bound : ExactBinding j a pin e
  admitted : Admission j
  covers : Coverage j
  adequate : Adequacy j
  external : AuthorizedResidual j e

theorem consumer_sound (h : Accepted j a budget pin proof e) :
    a = j.expected ∧ e.inputs = (j.consumerPin,proof) ∧
    e.residual.Nodup ∧ (∀ l, l ∈ e.residual ↔ GraphCheck.Exposed e.reg.net e.root l) ∧
    (∀ l ∈ e.residual, j.permitted l) ∧
    (∃ s, j.required s) ∧ ∀ s, j.required s → j.correct a s := by
  obtain ⟨d,_,_,_,unique,paths,claim⟩ := GraphCheck.graph_sound h.checked
  have vc := claim j.η h.external.trueInWorld
  rw [h.bound.root] at vc
  obtain ⟨start,_,needed,_,_⟩ := h.admitted
  refine ⟨h.bound.subject,by rw [d.exactInputs,h.bound.statement],unique,paths,
    h.external.allowed,⟨_,needed⟩,?_⟩
  intro s req
  obtain ⟨ρ,rep,dom⟩ := h.covers s req
  rw [h.bound.subject]
  exact h.adequate s ρ req rep dom (vc ρ dom)

-- One module, one frame, no grants, all descriptors fresh. The public
-- rows include the final request. The detached log includes the answer.
def singlePin (ps : List Row) : Bytes :=
  let u := ps.length - 1
  [71,3,1,0,0,0,1,0,low ps.length,high ps.length,low u,high u,0,0] ++
    statement ps ++ List.replicate (GraphCheck.mapBytes u) 0

def singleProof (qs : List Row) : Bytes := low qs.length :: high qs.length :: body qs

def readResult (e : GraphCheck.Evidence) := (e.last.frame.publicRows,e.residual)

namespace Advance

/- Sample #107, mcncl/bloodlings at 07a080a, solutions/49_model_checking.blood:30.
   The edit adds an early return on the locked phase-zero path. Both total
   functions below are direct source models. No compiler lowering is assumed. -/
abbrev Input := UInt8 × Bool
abbrev Output := Option (UInt8 × Bool)

def original (s : Input) : Output :=
  if s.1 = 0 then (if s.2 then none else some (2,true))
  else if s.1 = 1 then some (2,true) else some (0,false)

def candidate (s : Input) : Output :=
  if s.1 = 0 ∧ s.2 = true then none else original s

def bytes (s : String) : Bytes := s.toUTF8.data.toList
-- Make indentation and line endings explicit. This also exposes the character
-- constructors used by string reduction to independent replay.
def line (indent : Nat) (text : String) :=
  String.ofList (List.replicate indent ' ') ++ text ++ String.ofList ['\n']
def signature := line 0 "fn advance(phase: u8, locked: bool) -> Option<(u8, bool)> {"
def branches :=
  line 4 "match phase {" ++
  line 8 "0 => if locked { .None } else { .Some((2u8, true)) }," ++
  line 8 "1 => .Some((2u8, true))," ++
  line 8 "_ => .Some((0u8, false))," ++ line 4 "}" ++ line 0 "}"
def early := line 4 "if phase == 0 && locked { return .None }"
def beforeBytes := bytes signature ++ bytes branches
def afterBytes := bytes signature ++ bytes early ++ bytes branches

def subject : Subject :=
  ⟨.sourceFragment,bytes "model_checking.advance",[],beforeBytes,[⟨0,0,0⟩],
    afterBytes,afterBytes,bytes "u8,bool",bytes "Option<(u8,bool)>",[]⟩

-- The two phase tests and the lock are derived from the same typed input.
-- Nil tags the selected phase. The three results are None, enter and leave.
def one : Tree := .fork .nil .nil
def leave : Tree := .fork one .nil

def env (s : Input) : Env := plain fun i =>
  if i = 0 then (if s.1 = 0 then .nil else one)
  else if i = 1 then (if s.2 then one else .nil)
  else if s.1 = 1 then .nil else one

def result (ρ : Env) :=
  (ρ.1 0).select ((ρ.1 1).select one .nil) ((ρ.1 2).select one leave)

def output : Tree → Output
  | .nil => none
  | .fork .nil _ => some (2,true)
  | .fork (.fork ..) _ => some (0,false)

theorem model (s : Input) : original s = output (result (env s)) := by
  obtain ⟨phase,locked⟩ := s
  cases locked <;> by_cases zero : phase = 0 <;> by_cases first : phase = 1 <;>
    simp only [original,result,env,plain,zero,first,ite_true,ite_false] <;> rfl

-- top |- ((phase0 = nil AND lock = one) -> match-result = nil).
def rows : List Row :=
  [{op:=0},{op:=2},{op:=2,a:=1},{op:=1},{op:=1,a:=1},{op:=1,a:=2},
   {op:=5,a:=4,b:=1},{op:=5,a:=5,b:=1,c:=2},{op:=5,a:=3,b:=6,c:=7},
   {op:=9,a:=3},{op:=9,a:=4,b:=1},{op:=10,a:=9,b:=10},{op:=9,a:=8},
   {op:=12,a:=11,b:=12},{op:=7},{op:=17,a:=14,b:=13,c:=1}]

-- Congruence for the two selectors followed by computation and implication
-- introduction. All substitutions are checked by the unchanged local rules.
def log : List Row :=
  [⟨10,14,11,0,0,0,0⟩,⟨5,0,6,7,0,0,0⟩,⟨9,8,16,0,0,0,0⟩,
   ⟨9,16,6,0,0,0,0⟩,⟨9,8,6,0,0,0,0⟩,⟨5,1,1,0,0,0,0⟩,
   ⟨9,6,20,0,0,0,0⟩,⟨9,20,0,0,0,0,0⟩,⟨9,6,0,0,0,0,0⟩,
   ⟨20,3,3,0,3,0,0⟩,⟨20,6,6,0,3,0,0⟩,⟨20,7,7,0,3,0,0⟩,⟨21,8,8,0,1,2,0⟩,
   ⟨20,3,0,0,0,0,0⟩,⟨20,6,6,0,0,0,0⟩,⟨20,7,7,0,0,0,0⟩,⟨21,8,16,4,5,6,0⟩,
   ⟨20,4,4,1,4,0,0⟩,⟨20,1,1,1,4,0,0⟩,⟨20,0,0,1,4,0,0⟩,⟨21,6,6,8,9,10,0⟩,
   ⟨20,4,1,1,1,0,0⟩,⟨20,1,1,1,1,0,0⟩,⟨20,0,0,1,1,0,0⟩,⟨21,6,20,12,13,14,0⟩,
   ⟨39,15,11,0,0,0,0⟩,⟨39,11,9,0,0,0,0⟩,⟨39,11,10,0,0,0,0⟩,
   ⟨64,15,9,0,1,0,0⟩,⟨64,15,10,0,2,0,0⟩,
   ⟨55,15,17,3,0,3,7⟩,⟨38,15,18,0,0,0,0⟩,⟨68,15,19,5,6,0,0⟩,
   ⟨55,15,21,4,0,11,15⟩,⟨38,15,22,0,0,0,0⟩,⟨68,15,23,8,9,0,0⟩,
   ⟨68,15,12,7,10,0,0⟩,⟨52,14,13,11,0,11,0⟩,⟨31,12,0,0,0,0,0⟩]

def job : Job Input where
  expected := subject
  consumerPin := singlePin rows
  root := rows
  η := fun _ _ => False
  permitted := fun _ => False
  required := fun _ => True
  represents := fun s ρ => ρ = env s
  correct := fun a s => a.original = beforeBytes ∧ a.candidate = afterBytes ∧
    a.released = afterBytes ∧ original s = candidate s

theorem admitted : Admission job := ⟨(0,true),env (0,true),True.intro,rfl,True.intro⟩

theorem covered : Coverage job := fun s _ => ⟨env s,rfl,True.intro⟩

theorem adequate : Adequacy job := by
  intro s ρ _ rep _ claim
  change ρ = env s at rep
  change (ρ.1 0 = .nil ∧ ρ.1 1 = one) → result ρ = .nil at claim
  subst ρ
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold candidate
  split
  next h =>
    have guard : (env s).1 0 = .nil ∧ (env s).1 1 = one := by
      change (if s.1 = 0 then Tree.nil else one) = .nil ∧
        (if s.2 then one else Tree.nil) = one
      exact ⟨ite_eq_left h.1,ite_eq_left h.2⟩
    rw [model,claim guard]; rfl
  rfl

theorem replay :
    (GraphCheck.checkGraph 72 (singlePin rows) (singleProof log)).map readResult = some (rows,[]) := by
  decide +kernel

theorem positive : ∃ e, Accepted job subject 72 (singlePin rows) (singleProof log) e := by
  obtain ⟨e,check,eq⟩ := Option.map_eq_some_iff.mp replay
  have pair := Prod.mk.inj eq
  exact ⟨e,check,⟨rfl,rfl,pair.1⟩,admitted,covered,adequate,noResidual _ pair.2⟩

theorem replacement (s : Input) : original s = candidate s := by
  obtain ⟨_,h⟩ := positive
  obtain ⟨_,_,_,_,_,_,correct⟩ := consumer_sound h
  exact (correct s True.intro).2.2.2

end Advance

namespace Residual

/- Same sampled edit as Advance. The external contract is precisely the
   result on the early-return branch. The consumer interprets provider 0
   at the closed subject `one` and checks the contract by source reduction. -/
def world (k : Nat) (x : Tree) :=
  k = 0 ∧ x = Advance.one ∧ Advance.original (0,true) = none

def rows : List Row :=
  [{op:=0},{op:=2},{op:=15,a:=1},{op:=7},{op:=16,a:=2,b:=1},{op:=17,a:=3,b:=2,c:=1}]
def externalPin : Bytes :=
  [71,3,1,0,0,0,1,0,6,0,4,0,1,0] ++ statement rows ++ [0,0,0]
def payload := singleProof [{op:=32,a:=3,b:=2},{op:=31}]
def site : GraphCheck.Leaf := ⟨0,0,1,2⟩
def subject := {Advance.subject with externalPolicy := Advance.bytes "advance: locked phase zero"}
def job : Job Advance.Input :=
  {Advance.job with
    expected := subject, consumerPin := externalPin, root := rows
    η := world, permitted := fun l => l = site}

theorem adequate : Adequacy job := by
  intro s _ _ _ _ claim
  change world 0 Advance.one at claim
  refine ⟨rfl,rfl,rfl,?_⟩
  unfold Advance.candidate
  split
  next guard =>
    have eq : s = ((0,true) : Advance.Input) := Prod.ext guard.1 guard.2
    rw [eq]
    exact claim.2.2
  rfl

theorem authorized :
    ∃ e, Accepted job subject 50 externalPin payload e ∧ e.residual = [site] ∧
      e.residual ≠ [] := by
  have replay : (GraphCheck.checkGraph 50 externalPin payload).map (fun v =>
      (v.last.frame.publicRows,v.residual,v.root,v.last.req.grants[0]?,v.last.source 0,
       v.last.identity ⟨2,1⟩,v.last.form ⟨2,1⟩)) =
      some (rows,[site],0,some ⟨2,1⟩,0,1,2) := by rfl
  obtain ⟨v,checked,obs⟩ := Option.map_eq_some_iff.mp replay
  simp only [Prod.mk.injEq] at obs
  obtain ⟨publicRows,leaves,root,grant,source,identity,form⟩ := obs
  have d := GraphCheck.graph_decode checked
  have cert := (GraphCheck.checkPlan_sound d.accepted).valid.good.replay.2 _ _ d.last
  have last := d.last
  rw [root] at last
  refine ⟨v,⟨checked,⟨rfl,rfl,publicRows⟩,⟨(0,true),Advance.env (0,true),trivial,rfl,trivial⟩,
    fun s _ => ⟨Advance.env s,rfl,trivial⟩,adequate,⟨?_,?_⟩⟩,leaves,by rw [leaves]; decide⟩
  · rw [leaves]
    exact fun _ h => List.mem_singleton.mp h
  intro l mem
  change l ∈ v.residual at mem
  rw [leaves,List.mem_singleton] at mem
  subst l
  refine ⟨v.last,⟨2,1⟩,last,cert.good.loaded,grant,source,identity,form,?_⟩
  rw [publicRows]
  exact fun _ => ⟨rfl,rfl,rfl⟩

-- Change only the permitted slot. The same bytes still replay and the
-- same provider contract remains true in the same world.
def denied := {job with permitted := fun l => l = {site with slot := 1}}

theorem unauthorized :
    (∃ e, GraphCheck.checkGraph 50 externalPin payload = some e ∧
      ExactBinding denied subject externalPin e ∧ GraphCheck.Holds e.reg e.root denied.η ∧
      site ∈ e.residual ∧ ¬denied.permitted site) ∧
    ¬∃ e, Accepted denied subject 50 externalPin payload e := by
  obtain ⟨v,ok,leaves,_⟩ := authorized
  have member : site ∈ v.residual := by rw [leaves]; exact List.mem_singleton_self _
  have refused : ¬denied.permitted site := by
    intro eq
    exact Nat.zero_ne_one (congrArg GraphCheck.Leaf.slot eq)
  refine ⟨⟨v,ok.checked,⟨rfl,rfl,ok.bound.root⟩,ok.external.trueInWorld,member,refused⟩,?_⟩
  rintro ⟨w,acc⟩
  have eq := Option.some.inj (acc.checked.symm.trans ok.checked)
  subst w
  exact refused (acc.external.allowed site member)

end Residual

namespace Degenerate

-- Degenerate case: the local sequent closes even with an unrelated bottom in the
-- public table. An empty required domain discharges every pointwise test.
def rows : List Row := [{op:=0},{op:=7},{op:=8},{op:=17,a:=1,b:=1}]
def log : List Row := [{op:=33,a:=1,b:=1},{op:=31}]
def job : Job Unit :=
  ⟨Advance.subject,singlePin rows,rows,fun _ _ => False,fun _ => False,
    fun _ => False,fun _ _ => False,fun _ _ => False⟩

theorem refusal :
    (∃ e, GraphCheck.checkGraph 11 (singlePin rows) (singleProof log) = some e ∧
      ExactBinding job Advance.subject (singlePin rows) e ∧ AuthorizedResidual job e) ∧
    Coverage job ∧ Adequacy job ∧ ¬Admission job ∧
    ¬∃ e, Accepted job Advance.subject 11 (singlePin rows) (singleProof log) e := by
  have localOK :
      (GraphCheck.checkGraph 11 (singlePin rows) (singleProof log)).map readResult = some (rows,[]) := by
    decide +kernel
  obtain ⟨e,h,eq⟩ := Option.map_eq_some_iff.mp localOK
  have pair := Prod.mk.inj eq
  have bad : ¬Admission job := fun ⟨_,_,p,_,_⟩ => p
  exact ⟨⟨e,h,⟨rfl,rfl,pair.1⟩,noResidual _ pair.2⟩,fun _ p => False.elim p,
    fun _ _ p => False.elim p,bad,fun ⟨_,acc⟩ => bad acc.admitted⟩

end Degenerate
end Job
end OathKernel
