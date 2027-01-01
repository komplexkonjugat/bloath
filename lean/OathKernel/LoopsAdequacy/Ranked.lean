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
inductive Focus where
  | exit (a : Answer)
  | header (body : Loops.Resume → Loops.Resume) (initial : Oath.BIR.Values)

namespace Focus

def atEntry (mode : Mode) (x : Inputs) (fuel : Nat) : Loops.Path → Focus
  | .guard _ c t =>
    if c.eval x emptyValues then atEntry mode x fuel t else .exit .fault
  | .branch _ c t u =>
    if c.eval x emptyValues then atEntry mode x fuel t else atEntry mode x fuel u
  | .enter _ e t =>
    .header (fun more v => Loops.observe mode x fuel v
      (Loops.install (fun _ _ => .fault) e.key more) t) (Loops.transfer x emptyValues e.state)
  | t => .exit (Loops.run mode x t fuel)

def run (n : Nat) : Focus → Answer
  | .exit a => a
  | .header body s => Loops.iterate body n s

theorem atEntry_run (mode : Mode) (x : Inputs) (n : Nat) (t : Loops.Path) :
    run n (atEntry mode x n t) = Loops.run mode x t n := by
  induction t with
  | guard _ _ _ ih =>
    unfold Loops.run at *
    rw [atEntry,Loops.observe]
    split <;> first | exact ih | rfl
  | branch _ _ _ _ ih jh =>
    unfold Loops.run at *
    rw [atEntry,Loops.observe]
    split <;> assumption
  | _ => rfl

def Stage (want : Answer → Prop) (k : Nat) : Focus → Prop
  | .exit a => want a
  | .header body _ => Rank.Stage body (Loops.iterate body) k

def Local (want : Answer → Prop) (depth : Nat) : Focus → Prop
  | .exit a => want a
  | .header body s => Rank.Local body (fun more => more s) depth want

theorem of_progress {body : Loops.Resume → Loops.Resume} {want : Answer → Prop}
    (step : Loops.Progress body inv rank post) (valid : inv s) (lt : rank s < n)
    (exit : ∀ v, post v → want (Answer.returned v)) :
    Local want n (.header body s) := by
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
  | .loop _ t => Focus.Stage want k (Focus.atEntry mode x n t)
  | .calls _ b => Rank.Stage (callBody mode b) (Recursion.recur mode b.pair b.step) k

def Local (mode : Mode) (x : Inputs) (n : Nat) (want : Answer → Prop) : Side → Prop
  | .scalar _ t => want (Scalar.observe mode x t)
  | .loop _ t => Focus.Local want n (Focus.atEntry mode x n t)
  | .calls _ b => Rank.Local (callBody mode b) (callEntry mode b x) n want

variable {a : Side} {mode : Mode} {x : Inputs} {n k : Nat} {want : Answer → Prop}

theorem zero (h : Local mode x n want a) : Stage mode x n want 0 a := by
  cases a with
  | scalar => exact h
  | calls => exact Rank.zero
  | loop _ t =>
    rw [Local] at h
    rw [Stage]
    cases e : Focus.atEntry mode x n t with
    | exit => rw [e] at h; exact h
    | header => exact Rank.zero

theorem next (ih : Stage mode x n want k a) : Stage mode x n want (k+1) a := by
  cases a with
  | scalar => exact ih
  | calls => exact Rank.next (fun _ => rfl) ih
  | loop _ t =>
    rw [Stage] at ih ⊢
    cases e : Focus.atEntry mode x n t <;> rw [e] at ih
    · exact ih
    · exact Rank.next (fun _ => rfl) ih

theorem finish (h : Local mode x n want a) (stage : Stage mode x n want n a) :
    want (run mode x n a) := by
  cases a with
  | scalar => exact stage
  | calls => exact Rank.finish h stage
  | loop _ t =>
    rw [run,← Focus.atEntry_run]
    rw [Local] at h
    rw [Stage] at stage
    cases e : Focus.atEntry mode x n t <;> rw [e] at h stage
    · exact stage
    · exact Rank.finish h stage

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
