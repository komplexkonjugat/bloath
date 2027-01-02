import OathKernel.LoopsAdequacy.Induction
import Oath.BIR.Generic.LoopRanking
import Oath.BIR.Generic.CallRanking
import Oath.BIR.Generic.CallSide
import Oath.BIR.Generic.ScalarContract

/- A local rule for a visit or call may use replies only below its own
   rank. At the entry it has the proposed depth instead. Neither rule
   assumes that iterating the body ever reaches an exit. -/
namespace OathKernel.LoopsAdequacy
open Oath.BIR Oath.BIR.Generic
open Scalar (Answer Inputs)

set_option backward.match.sparseCases false

namespace Rank
variable {S R : Type}

def Replies (inv : S → Prop) (rank : S → Nat) (post : S → R → Prop) (k : Nat) (more : S → R) :=
  ∀ s, inv s → rank s < k → post s (more s)

def Progress (body : (S → R) → S → R) (inv : S → Prop) (rank : S → Nat) (post : S → R → Prop) :=
  ∀ s more, inv s → Replies inv rank post (rank s) more → post s (body more s)

def Stage (body : (S → R) → S → R) (run : Nat → S → R) (k : Nat) :=
  ∀ inv rank post, Progress body inv rank post → Replies inv rank post k (run k)

def Local (body : (S → R) → S → R) (entry : (S → R) → Answer) (depth : Nat)
    (want : Answer → Prop) :=
  ∃ inv rank post, Progress body inv rank post ∧
    ∀ more, Replies inv rank post depth more → want (entry more)

variable {body : (S → R) → S → R} {run : Nat → S → R} {entry : (S → R) → Answer}
  {k : Nat} {want : Answer → Prop}

theorem zero : Stage body run 0 :=
  fun _ _ _ _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)

theorem next (unroll : ∀ s, run (k+1) s = body (run k) s) (ih : Stage body run k) :
    Stage body run (k+1) := by
  intro inv rank post step s valid fits
  rw [unroll]
  apply step s _ valid
  intro t kept lt
  exact ih inv rank post step t kept (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ fits))

theorem finish (h : Local body entry k want) (stage : Stage body run k) : want (entry (run k)) := by
  obtain ⟨inv,rank,post,step,start⟩ := h
  exact start _ (stage inv rank post step)

end Rank

-- Follow the acyclic entry prefix to its first selected cut. The
-- continuation and the simultaneous transfer belong to this exact path.
-- Inner visits keep the depth chosen for the whole run.
def headerBody (mode : Mode) (x : Inputs) (n : Nat) (e : Loops.Edge) (t : Loops.Path)
    (more : Loops.Resume) (v : Oath.BIR.Values) :=
  Loops.observe mode x n v (Loops.install (fun _ _ => .fault) e.key more) t

inductive Focus (mode : Mode) (x : Inputs) (n : Nat) (want : Answer → Prop)
    (holds : (Loops.Resume → Loops.Resume) → Prop) : Loops.Path → Prop where
  | guard {c : Loops.Cond} (yes : c.eval x emptyValues = true)
      (tail : Focus mode x n want holds t) : Focus mode x n want holds (.guard k c t)
  | left {c : Loops.Cond} (yes : c.eval x emptyValues = true)
      (tail : Focus mode x n want holds t) : Focus mode x n want holds (.branch k c t u)
  | right {c : Loops.Cond} (no : c.eval x emptyValues = false)
      (tail : Focus mode x n want holds u) : Focus mode x n want holds (.branch k c t u)
  | returned (ok : want (.returned (Loops.Output.eval x emptyValues v))) :
      Focus mode x n want holds (.returned k v)
  | trap (ok : want (Loops.run mode x (.trap k i o top) n)) :
      Focus mode x n want holds (.trap k i o top)
  | header (rule : Rank.Local (headerBody mode x n e t)
        (fun more => more (Loops.transfer x emptyValues e.state)) n want)
      (checked : holds (headerBody mode x n e t)) : Focus mode x n want holds (.enter k e t)

namespace Focus

theorem map {before after : (Loops.Resume → Loops.Resume) → Prop}
    (h : Focus mode x n want before t) (step : ∀ body, before body → after body) :
    Focus mode x n want after t := by
  induction h with
  | guard yes _ ih => exact .guard yes ih
  | left yes _ ih => exact .left yes ih
  | right no _ ih => exact .right no ih
  | returned ok => exact .returned ok
  | trap ok => exact .trap ok
  | header rule checked => exact .header rule (step _ checked)

def stage (k : Nat) (body : Loops.Resume → Loops.Resume) :=
  Rank.Stage body (Loops.iterate body) k

theorem finish (h : Focus mode x n want (stage n) t) : want (Loops.run mode x t n) := by
  induction h with
  | guard yes _ ih | left yes _ ih =>
    rw [Loops.run,Loops.observe,ite_eq_left yes]
    exact ih
  | right no _ ih =>
    rw [Loops.run,Loops.observe,no,ite_eq_right Bool.false_ne_true]
    exact ih
  | returned ok | trap ok => exact ok
  | header rule checked => exact Rank.finish rule checked

theorem of_progress {body : Loops.Resume → Loops.Resume} {want : Answer → Prop}
    (step : Loops.Progress body inv rank post) (valid : inv s) (lt : rank s < n)
    (exit : ∀ v, post v → want (Answer.returned v)) :
    Rank.Local body (fun more => more s) n want := by
  refine ⟨inv, rank, fun _ => Loops.Meets post, step, ?_⟩
  intro more replies
  have hit := replies s valid lt
  change want (more s)
  cases h : more s <;> rw [h] at hit
  · exact exit _ hit
  all_goals contradiction

end Focus

namespace Report
open Recursion (Side)

def callBody (mode : Mode) (b : Recursion.Body) (more : Nat → Recursion.Reply) (n : Nat) :=
  Recursion.observe mode b.pair (fun _ => n) more b.step

def callEntry (mode : Mode) (b : Recursion.Body) (x : Inputs) (more : Nat → Recursion.Reply) :=
  (Recursion.observe mode b.pair x more b.entry).observe

def run (mode : Mode) (x : Inputs) (n : Nat) : Side → Answer
  | .scalar _ t => Scalar.observe mode x t
  | .loop _ t => Loops.run mode x t n
  | .calls _ b => b.run mode x n

def Stage (mode : Mode) (x : Inputs) (n : Nat) (want : Answer → Prop) (k : Nat) : Side → Prop
  | .scalar _ t => want (Scalar.observe mode x t)
  | .loop _ t => Focus mode x n want (Focus.stage k) t
  | .calls _ b => Rank.Stage (callBody mode b) (Recursion.recur mode b.pair b.step) k

def Local (mode : Mode) (x : Inputs) (n : Nat) (want : Answer → Prop) : Side → Prop
  | .scalar _ t => want (Scalar.observe mode x t)
  | .loop _ t => Focus mode x n want (fun _ => True) t
  | .calls _ b => Rank.Local (callBody mode b) (callEntry mode b x) n want

variable {a : Side} {mode : Mode} {x : Inputs} {n k : Nat} {want : Answer → Prop}

theorem zero (h : Local mode x n want a) : Stage mode x n want 0 a := by
  cases a with
  | scalar => exact h
  | calls => exact Rank.zero
  | loop => exact Focus.map h (fun _ _ => Rank.zero)

theorem next (ih : Stage mode x n want k a) : Stage mode x n want (k+1) a := by
  cases a with
  | scalar => exact ih
  | calls => exact Rank.next (fun _ => rfl) ih
  | loop => exact Focus.map ih (fun body stage => Rank.next (run := Loops.iterate body)
      (body := body) (k := k) (fun _ => rfl) stage)

theorem finish (h : Local mode x n want a) (stage : Stage mode x n want n a) :
    want (run mode x n a) := by
  cases a with
  | scalar => exact stage
  | calls => exact Rank.finish h stage
  | loop => exact Focus.finish stage

theorem execute (link : a.Linked p name budget)
    (fits : Scalar.InBounds (a.signature.params.map Prod.snd) x)
    (ok : Scalar.Answers (run mode x n a) e) :
    Execution p.image.code (Scalar.start a.signature x mode) e := by
  cases a with
  | scalar => exact Scalar.reconstruct_sound link.2 fits ok
  | loop => exact Loops.reconstruct_sound (fuel := n) link.2 fits ok
  | calls => exact Recursion.reconstruct_sound (k := n) link.2 fits ok

-- Even an exit at a smaller depth must match the selected execution.
theorem agreement (link : a.Linked p name budget)
    (fits : Scalar.InBounds (a.signature.params.map Prod.snd) x)
    (one : Scalar.Answers (run mode x n a) e) (two : Scalar.Answers (run mode x k a) z) :
    e = z :=
  (execute link fits two).deterministic (execute link fits one)

structure Query (X : Type) where
  mode : Mode
  args : X → Inputs
  required : X → Prop
  depth : X → Nat
  post : X → Exit → Prop

namespace Query
variable {X : Type} (q : Query X)

def expects (x : X) (answer : Answer) := ∃ e, Scalar.Answers answer e ∧ q.post x e

def task (p : V31.Module) (a : Side) : Task X where
  required := q.required
  depth := q.depth
  stage := fun x k => Stage q.mode (q.args x) (q.depth x) (q.expects x) k a
  result := fun x => ∃ e, Scalar.Answers (run q.mode (q.args x) (q.depth x) a) e ∧
    Execution p.image.code (Scalar.start a.signature (q.args x) q.mode) e ∧ q.post x e

def Ready (a : Side) := ∀ x, q.required x →
  Scalar.InBounds (a.signature.params.map Prod.snd) (q.args x) ∧
  Local q.mode (q.args x) (q.depth x) (q.expects x) a

theorem steps (link : a.Linked p name budget) (live : ∃ x, q.required x) (ready : q.Ready a) :
    (q.task p a).Steps := by
  refine ⟨live,fun x req => zero (ready x req).2,fun _ _ _ => next,?_⟩
  intro x req stage
  obtain ⟨fits,h⟩ := ready x req
  obtain ⟨e,reply,post⟩ := finish h stage
  exact ⟨e,reply,execute link fits reply,post⟩

end Query
end Report
end OathKernel.LoopsAdequacy
