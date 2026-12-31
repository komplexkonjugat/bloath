import Checks.Certificates
import Oath.BIR.Generic.CallRefusal

/- The consumer chooses clauses, the mathematical bodies, and a witness.
   The observations below independently follow the original linked code.
   A failed projection or a missing activation cannot be a return. -/
namespace Checks.CallCertificates
open Oath.BIR.Generic Oath.BIR.Generic.Scalar Certificates
set_option backward.match.sparseCases false

def recede : Contract :=
  {scalarMove with name := nameBytes "oath_input:demo.recede", wide := true
                   post := .predicate {value := .eq (.input 0) (.lit 1)}}
def recedeMove := {recede with name := nameBytes "oath_input:demo.recede_move"}
def recedeChain := {recede with name := nameBytes "oath_input:demo.recede_chain"}
def relay := {scalarMove with name := nameBytes "oath_input:demo.relay"}
def moveBool : Contract :=
  {scalarMove with name := nameBytes "oath_input:demo.call_move_bool", witness := [0]
                   pre := {value := .lit true}, post := .predicate {value := .le (.input 0) (.input 1)}}
def idHelper := nameBytes "oath_input:demo.id_helper"
def idBool := nameBytes "oath_input:demo.id_bool2"
def restricted :=
  {remaining with name := nameBytes "oath_input:restricted.remaining", witness := [5,0]
                  pre := Clause.join false {value := .le (.lit 5) (.input 0)} remaining.pre}
def bisect := {double with name := nameBytes "oath_input:demo.bisect"}
def split := {double with name := nameBytes "oath_input:demo.split"}
def comparison : Recursion.Comparison := ⟨bisect,split.name,split.witness⟩

def moveCases (wire : List Nat) := Certificates.moveCases wire 353 365

-- Confirm the two orders on the decoded frame, including after an edit.
def callRows (wire : List Nat) (id : Nat) (calls rows : List Nat) :=
  (V31.decodeModule wire).any fun m => (V31.nth m.frames id).any fun f =>
    f.fn.id == id && Recursion.targets f.fn == calls && f.fn.tail.clean && f.fn.tail.muts.map Prod.fst == rows

-- In split's second frame each empty row takes two bytes. Update both
-- the frame length (802 bytes without rows) and the vector count.
def splitRows (wire ids : List Nat) (expected : Bool) :=
  let head := (wire.take 1154).set 473 (162 + 2 * ids.length)
  let edited := head ++ [ids.length] ++ ids.flatMap (fun i => [i,0]) ++ wire.drop 1159
  callRows edited 1 [1,2] ids && (Recursion.recover edited split.name 128).isSome == expected

-- A mistyped argument leaves a well-framed request at the original call.
def openAt (wire : List Nat) (site : Site) :=
  (V31.decodeModule wire).any fun m => (fetch m.image.code site).any (·.action matches .effect _)

def wrongArguments (read move : List Nat) :=
  [read.set 518 10,read.set 521 9].all (fun b =>
    openAt b ⟨0,4,3⟩ && (Recursion.recover b idBool 128).isNone) &&
  [move.set 409 3,move.set 412 2,move.set 410 0,move.set 410 1].all (fun b =>
    openAt b ⟨0,0,4⟩ && (Scalar.recover b moveBool.name 128).isNone)

def observed (bytes name : List Nat) (x steps : Nat) (mode : Oath.BIR.Mode) : Option Scalars.Answer := do
  let p ← V31.decodeModule bytes
  let plan ← Recursion.layout p name
  Scalars.run p.image.code (start plan.signature (Bounded.inputs x) mode) steps

def Stopped (bytes name : List Nat) (x : Nat) (mode : Oath.BIR.Mode) (a : Scalars.Answer) :=
  ∃ p plan, V31.decodeModule bytes = some p ∧ Recursion.layout p name = some plan ∧
    ∃ s w, Reachable p.image.code (start plan.signature (Bounded.inputs x) mode) (.stop s a.exit,w)

theorem observed_stop (ok : observed bytes name x steps mode = some a) : Stopped bytes name x mode a := by
  obtain ⟨p,dec,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨plan,sig,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,plan,dec,sig,Scalars.reached ok⟩

def result (bytes name : List Nat) (n budget k : Nat) (mode : Oath.BIR.Mode) : Option Answer := do
  let a ← Recursion.recover bytes name budget
  guard (witnessOk (a.plan.signature.params.map Prod.snd) [n])
  return a.body.run mode (values [n]) k

def Executes (bytes name : List Nat) (x v : Nat) (mode : Oath.BIR.Mode) :=
  ∃ p plan, V31.decodeModule bytes = some p ∧ Recursion.layout p name = some plan ∧
    Execution p.image.code (start plan.signature (values [x]) mode) (.returned (.word v))

theorem runs (ok : result bytes name x budget k mode = some (.returned v)) :
    Executes bytes name x v mode := by
  obtain ⟨a,link,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,plan,b,dec,sig,walk,_⟩ := Recursion.linked (test := fun _ => true) (by rw [link]; rfl)
  have same : Recursion.recover bytes name budget = some ⟨p,plan,b⟩ := by
    simp [Recursion.recover,dec,sig,walk]
  rw [link] at same
  cases same
  simp only [guard,Option.pure_def] at ok
  split at ok
  · next valid =>
    refine ⟨p,plan,dec,sig,Recursion.reconstruct_sound (k := k) walk (witness_represents valid).1 ?_⟩
    have got : b.run mode (values [x]) k = .returned v := Option.some.inj ok
    rw [got]; rfl
  · contradiction

theorem recede_point (h : recede.Adequate p l) (n : Nat) (small : n < 256) :
    (0 < n → Execution p.image.code (start l (values [n]) .contract) (.returned (.word 1))) ∧
    (n = 0 ↔ Execution p.image.code (start l (values [n]) .contract) .denied) := by
  have valid : witnessOk recede.params [n] = true := by
    change (decide (n < 256) && true) = true
    rw [decide_eq_true small]; rfl
  have point := h.point _ (witness_represents valid)
  have denied := point.denied
  rw [Clause.eval,ite_eq_left point.defined] at denied
  change (some (decide (0 < n)) = some false ↔ _) at denied
  refine ⟨fun pos => ?_,by simpa using denied⟩
  obtain ⟨v,run,post⟩ := point.returns (by
    rw [Clause.eval,ite_eq_left point.defined]
    exact congrArg some (decide_eq_true pos))
  have eq : some (decide (v = 1)) = some true := post
  rw [of_decide_eq_true (Option.some.inj eq)] at run
  exact run

-- A zero decrement is a real self call and still reconstructs. The
-- failure below is independent of every depth or rank offered for it.
def stationary (bytes : List Nat) (budget : Nat) :=
  (Recursion.recover bytes recede.name budget).any fun a =>
    decide (Recursion.first (values [2]) a.body.entry = some 2 ∧
      Recursion.first (fun _ => 2) a.body.step = some 2)

theorem stationary_refused (ok : stationary bytes budget = true) (h : Checked m D) :
    Recursion.Contract.validate recede bytes budget m = false ∧
    ∃ a, Recursion.recover bytes recede.name budget = some a ∧
      ∀ rank post, ¬ Recursion.Progress .contract a.body (fun n => 0 < n) rank post := by
  obtain ⟨a,link,yes⟩ := (Option.any_eq_true ..).mp ok
  have yes := of_decide_eq_true yes
  exact ⟨Recursion.Contract.refuse_depth h link (witness_represents (ns := [2]) rfl) rfl
    (Recursion.unchanged yes.1 yes.2),a,link,
    fun _ _ => Recursion.nondecreasing (by decide) yes.2 (Nat.le_refl _)⟩

open Oath Oath.Term in
def rise : Bounded :=
  ⟨nameBytes "oath_input:demo.rise",lam BIR.N (glob 194 ⋆ ♯0),
    lam BIR.N (BIR.plus (BIR.numeral 1) ♯0),5⟩

open Oath Oath.Term in
def field : Bounded :=
  ⟨nameBytes "oath_input:demo.field",rise.domain,lam BIR.N (BIR.numeral 1),5⟩

theorem rise_spec : rise.Interprets (fun n => decide (n < 2^63)) (fun n => 1+n) := by
  intro D l n
  exact ⟨(Oath.Conv.root .beta).trans ((Oath.BIR.one l.bound _).conv.trans
    (fits l.base (n := n) (.refl _) (k := 63) (.refl _))),
    (Oath.Conv.root .beta).trans (l.base.add (.refl _) (.refl _))⟩

theorem field_spec : field.Interprets (fun n => decide (n < 2^63)) (fun _ => 1) := by
  intro D l n
  exact ⟨(rise_spec l n).1,.root .beta⟩

theorem refuse {c : Bounded} (spec : c.Interprets d f) (inside : d x = true)
    (actual : Stopped bytes c.name x .frozen a) (wrong : a.exit ≠ .returned (.word (f x)))
    (h : Checked m D) :
    Recursion.Bounded.validate c bytes budget g m = false := by
  obtain ⟨_,_,dec,sig,_,_,stop⟩ := actual
  exact Recursion.Bounded.refuse h spec dec sig inside stop wrong

-- Match the intended continuation before changing just the guard or
-- projection. Coordinates of both calls are from the actual envelope.
def inject (b : Recursion.Body) : Option Recursion.Body := do
  if b.pair then
    let .enter k e (.returned j (.num (.input 1,.lit 0))) := b.entry | none
    return {b with entry := .enter k e (.returned j (.num (.input 0,.lit 0)))}
  else
    let .branch k c t (.enter j e (.guard _ (.fits .i64 (.add (.input 0) (.input 2))) u)) := b.step
      | none
    return {b with step := .branch k c t (.enter j e u)}

def matchesFault (bytes : List Nat) (c : Bounded) (g : Oath.Graph) (m : Oath.Module)
    (x wrong : Nat) (actual : Answer) :=
  (Recursion.recover bytes c.name 128).any fun a =>
    (inject a.body).any fun bad =>
      Recursion.libraries g && Recursion.extensions m &&
      Recursion.Bounded.rootsAt c g m (g.length-1) a.plan.signature bad &&
      a.body.run .frozen (Bounded.inputs x) 2 == actual &&
      bad.run .frozen (Bounded.inputs x) 2 == .returned wrong

end Checks.CallCertificates
