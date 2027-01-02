import Checks.Certificates
import Oath.BIR.Generic.LoopRanking

/- Exercise the same cut reconstruction as the two consumers. The
   independent observer starts with the parameter slots of the decoded
   frame and follows machine steps without reading the certificate. -/
namespace Checks.LoopCertificates
open Oath.BIR.Generic Oath.BIR.Generic.Scalar Certificates
set_option backward.match.sparseCases false

def countdown : Contract :=
  {name := nameBytes "oath_input:demo.countdown", params := [.u8], result := .u8
   pre := positive, post := .predicate zero, witness := [1], wide := true}

def flagContract : Contract :=
  {name := nameBytes "example:example.first", params := List.replicate 8 .bool, result := .u64
   pre := {value := .lit true}, post := .firstHit 8 (some {value := .le (.input 0) (.lit 8)})
   witness := List.replicate 8 0, wide := true}

-- Only the header literal changes; the array extent and the written
-- result bound are still eight. The altered program returns normally.
def shortExit (bytes : List Nat) := bytes.set 907 7

def mutMoveParam := {countdown with name := nameBytes "oath_input:demo.mut_move_param"}
def loopMoveCases (bytes : List Nat) := moveCases bytes 358 370

def repeated := nameBytes "oath_input:demo.repeated"

def resultFor (bytes name xs : List Nat) (budget fuel : Nat) (mode : Oath.BIR.Mode) : Option Answer := do
  let a ← Loops.recover bytes name budget
  guard (witnessOk (a.plan.signature.params.map Prod.snd) xs)
  return Loops.run mode (values xs) a.path fuel

def result (bytes name : List Nat) (x : Nat) := resultFor bytes name [x]

def Executes (bytes name xs : List Nat) (n : Nat) (mode : Oath.BIR.Mode) :=
  ∃ p plan, V31.decodeModule bytes = some p ∧ Loops.layout p name = some plan ∧
    Execution p.image.code (start plan.signature (values xs) mode) (.returned (.word n))

theorem runs (ok : resultFor bytes name xs budget fuel mode = some (.returned n)) :
    Executes bytes name xs n mode := by
  obtain ⟨a,link,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,plan,t,dec,sig,walk,_⟩ := Loops.linked (test := fun _ => true) (by rw [link]; rfl)
  have same : Loops.recover bytes name budget = some ⟨p,plan,t⟩ := by
    simp [Loops.recover,dec,sig,walk]
  rw [link] at same
  cases same
  simp only [guard,Option.pure_def] at ok
  split at ok
  · next valid =>
    refine ⟨p,plan,dec,sig,Loops.reconstruct_sound (fuel := fuel) walk (witness_represents valid).1 ?_⟩
    have got : Loops.run mode (values xs) t fuel = .returned n := Option.some.inj ok
    rw [got]; rfl
  · contradiction

def observed (bytes name : List Nat) (x steps : Nat) (mode : Oath.BIR.Mode) : Option Scalars.Answer := do
  let p ← V31.decodeModule bytes
  let plan ← Loops.layout p name
  Scalars.run p.image.code (start plan.signature (Bounded.inputs x) mode) steps

-- Supply a failing continuation at all states that fail either progress
-- condition. A fault at the first header suffices to refute the proposed
-- invariant or rank for the actual body, independently of any proof term.
def probe (e : Loops.Edge) (body : Loops.Path) (x : Inputs) (fuel : Nat)
    (inv : Oath.BIR.Values → Bool) (rank : Oath.BIR.Values → Nat) :=
  let s := Loops.transfer x Oath.BIR.emptyValues e.state
  let more := fun t => if inv t && decide (rank t < rank s) then Answer.returned 0 else .fault
  inv s && !(Loops.observe .frozen x fuel s (Loops.install (fun _ _ => .fault) e.key more) body).normal

def first (bytes : List Nat) (budget : Nat) : Option (Loops.Edge × Loops.Path) := do
  let a ← Loops.recover bytes repeated budget
  let .enter _ e body := a.path | none
  return (e,body)

theorem probe_refuses (bad : (first bytes budget).any (fun (e,t) =>
    probe e t x fuel inv rank) = true) :
    ∃ e t, first bytes budget = some (e,t) ∧
      ¬ Loops.Progress (fun more s => Loops.observe .frozen x fuel s
        (Loops.install (fun _ _ => .fault) e.key more) t)
          (fun s => inv s = true) rank (fun _ => True) := by
  cases found : first bytes budget with
  | none => rw [found] at bad; contradiction
  | some a =>
    obtain ⟨e,t⟩ := a
    rw [found,Option.any_some] at bad
    obtain ⟨valid,fail⟩ := Bool.and_eq_true_iff.mp bad
    refine ⟨e,t,rfl,?_⟩
    intro progress
    let s := Loops.transfer x Oath.BIR.emptyValues e.state
    let more := fun v => if inv v && decide (rank v < rank s) then Answer.returned 0 else .fault
    have good := progress s more valid (fun v kept less => by
      simp only [more,kept,decide_eq_true less,Bool.true_and,ite_true]; trivial)
    have normal : ∀ a, Loops.Meets (fun _ => True) a → a.normal = true := by
      intro a ok; cases a <;> first | rfl | contradiction
    rw [normal _ good] at fail
    contradiction

end Checks.LoopCertificates
