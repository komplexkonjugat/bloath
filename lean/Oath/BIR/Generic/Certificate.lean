import Oath.BIR.Generic.Decode
import Oath.BIR.Generic.Scalar

/- A certificate retains coordinates on the original code. A continuation
   can carry a loop state, a call interface or a memory transfer. The
   scalar instance closes every path and has no continuation constructors. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

-- Keep the predicate until quotation. A Boolean result is converted to
-- a one-bit word only at the return boundary, never at a branch.
inductive Return (Test Value : Type) where
  | num (value : Value)
  | bit (condition : Test)

inductive Certificate (Test Value Next : Type) where
  | guard (site : Site) (condition : Test) (body : Certificate Test Value Next)
  | branch (site : Site) (condition : Test) (yes no : Certificate Test Value Next)
  | returned (site : Site) (value : Return Test Value)
  | trap (site : Site) (kind : Nat) (origin : Origin) (entry : Bool)
  | enter (site : Site) (next : Next) (body : Certificate Test Value Next)
  | resume (site : Site) (next : Next)

-- A closed path contains only ticks. In particular a producer cannot
-- supply a convenient reply to an open request, assign or interruption.
inductive Execution (p : Code) : Config → Exit → Prop where
  | done : Execution p (.stop s e,w) e
  | tick : dispatch p (.run s,w) = Packets.Op.tick c m →
      Execution p (c,{w with memory := m}) e → Execution p (.run s,w) e

namespace Execution

theorem prepend (hit : fetch p (point s) = some i) (w : World)
    (run : execute p w.mode s w.memory i = .tick c m)
    (tail : Execution p (c,{w with memory := m}) e) :
    Execution p (.run s,w) e := by
  exact .tick (by simp only [dispatch,hit,run]; rfl) tail

theorem next (h : Execution p i e) (step : Step (dispatch p) i j) :
    Execution p j e := by
  cases h with
  | done => obtain ⟨r,_⟩ := step; exact nomatch r
  | tick tick tail =>
    unfold Step at step
    rw [tick] at step
    obtain ⟨_,rfl⟩ := step
    exact tail

theorem suffix (h : Execution p i e) (visit : Reachable p i j) :
    Execution p j e := by
  induction visit with
  | start => exact h
  | step _ move ih => exact ih.next move

theorem terminates (h : Execution p i e) (run : Nat → Config) :
    ¬ Infinite p i run := by
  intro stream
  induction h generalizing run with
  | done =>
    have step := stream.2 0
    rw [stream.1] at step
    obtain ⟨r,_⟩ := step
    exact nomatch r
  | tick tick _ ih =>
    have step := stream.2 0
    rw [stream.1] at step
    unfold Step at step
    rw [tick] at step
    obtain ⟨_,eq⟩ := step
    exact ih (fun n => run (n+1)) ⟨eq.symm,fun n => stream.2 (n+1)⟩

theorem finish (h : Execution p i e) (visit : Reachable p entry i) :
    ∃ s w, Reachable p entry (.stop s e,w) := by
  induction h with
  | done => exact ⟨_,_,visit⟩
  | tick tick _ ih =>
    apply ih
    refine .step visit ?_
    unfold Step
    rw [tick]
    exact ⟨(),rfl⟩

theorem unique (h : Execution p i e) (stop : Reachable p i (.stop s f,w)) : f = e := by
  cases h.suffix stop
  rfl

theorem deterministic (h : Execution p i e) (other : Execution p i f) : f = e := by
  obtain ⟨_,_,stop⟩ := other.finish .start
  exact h.unique stop

theorem closed (h : Execution p i e) (visit : Reachable p i (.run s,w)) :
    ∃ c m, dispatch p (.run s,w) = Packets.Op.tick c m := by
  cases h.suffix visit with
  | tick tick _ => exact ⟨_,_,tick⟩

theorem no_request (h : Execution p i e) (visit : Reachable p i (.run s,w)) :
    dispatch p (.run s,w) ≠ Packets.Op.request payload := by
  obtain ⟨_,_,tick⟩ := h.closed visit
  rw [tick]
  intro eq; cases eq

-- If a reachable instruction stops the machine it fixes the answer,
-- even when an apparently safe return occurs later in the same block.
theorem first_fault (h : Execution p i e) (visit : Reachable p i (.run s,w))
    (hit : fetch p (point s) = some inst)
    (stop : execute p w.mode s w.memory inst = Generic.finish s w.memory fault) :
    fault = e :=
  h.unique (.step visit ((tick_iff hit w stop).mpr rfl))

theorem selected {b : Bool} (h : Execution p i e) (visit : Reachable p i (.run s,w))
    (hit : fetch p (point s) = some inst) (branch : inst.action = .branch r y n)
    (read : word s r = some b.toNat) :
    Execution p (.run (s.goto (if b then y else n)),w) e := by
  apply (h.suffix visit).next
  apply (tick_iff hit w (m := w.memory) (c := .run (s.goto (if b then y else n))) ?_).mpr rfl
  cases b <;> simp [execute,branch,read]

end Execution
end Oath.BIR.Generic
