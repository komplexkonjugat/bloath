import Oath.BIR.Generic.LoopAdequacy

/- The Progress rule of the visit library, for an arbitrary predicate on
   the complete product. The proof of a body must work even when its
   continuation fails everywhere except at smaller invariant states.
   The invariant and measure are private to the proof of the bound. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

def Meets (post : Nat → Prop) : Answer → Prop
  | .returned n => post n
  | .denied | .fault => False

def Progress (body : Resume → Resume) (inv : BIR.Values → Prop) (rank : BIR.Values → Nat)
    (post : Nat → Prop) :=
  ∀ s more, inv s → (∀ t, inv t → rank t < rank s → Meets post (more t)) →
    Meets post (body more s)

namespace Progress
variable {body : Resume → Resume} {inv : BIR.Values → Prop} {rank : BIR.Values → Nat}
variable {post : Nat → Prop} (progress : Progress body inv rank post)
include progress

theorem bound (fuel : Nat) (valid : inv s) (small : rank s < fuel) :
    Meets post (iterate body fuel s) := by
  induction fuel generalizing s with
  | zero => exact False.elim (Nat.not_lt_zero _ small)
  | succ k ih =>
    apply progress s _ valid
    exact fun _ kept less => ih kept (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ small))

theorem finite (valid : inv s) :
    ∃ n, iterate body (rank s + 1) s = .returned n ∧ post n := by
  have ok := progress.bound _ valid (Nat.lt_succ_self _)
  cases eq : iterate body (rank s+1) s <;> rw [eq] at ok
  · exact ⟨_,rfl,ok⟩
  all_goals contradiction

-- This equation describes a selected backedge, including one selected
-- after a guarded update or the exit from an inner visit.
theorem decreases (valid : inv s) (edge : ∀ more, body more s = more t) :
    rank t < rank s := by
  let probe : Resume := fun u =>
    if rank u < rank s then iterate body (rank s) u else .fault
  have ok := progress s probe valid (fun u kept less => by
    unfold probe; rw [ite_eq_left less]; exact progress.bound _ kept less)
  rw [edge] at ok
  unfold probe at ok
  split at ok
  · assumption
  · contradiction

theorem preserves [DecidablePred inv] (valid : inv s) (edge : ∀ more, body more s = more t) :
    inv t := by
  let probe : Resume := fun u =>
    if inv u then iterate body (rank s) u else .fault
  have ok := progress s probe valid (fun u kept less => by
    unfold probe; rw [ite_eq_left kept]; exact progress.bound _ kept less)
  rw [edge] at ok
  unfold probe at ok
  split at ok
  · assumption
  · contradiction

end Progress

-- Bind the proof to the actual body starting at the cut. In particular,
-- a rank for an unrelated transition cannot authorize the next visit.
theorem ranked_execution {w : World} {key : Key}
    (ok : walk p l cuts depth budget key.1.frame = some (t,left))
    (outer : Resumes p l x w env) (frame : Agrees l x s key.1.frame u)
    (progress : Progress (fun more v => observe w.mode x fuel v (install env key more) t)
      inv rank post)
    (valid : inv s) (small : rank s < fuel) :
    ∃ n, Execution p (.run u,w) (.returned (.word n)) ∧ post n := by
  let body := fun more v => observe w.mode x fuel v (install env key more) t
  have good : Meets post (iterate body fuel s) := progress.bound _ valid small
  cases eq : iterate body fuel s with
  | denied | fault => rw [eq] at good; contradiction
  | returned n =>
    rw [eq] at good
    refine ⟨n,outer.iterate_sound key body ?_ fuel _ _ _ frame ?_,good⟩
    · exact fun _ cont _ _ _ a answer => walk_sound ok a cont answer
    · rw [eq]; rfl

theorem nondecreasing (valid : inv s) (edge : ∀ more, body more s = more t)
    (bad : rank s ≤ rank t) : ¬ Progress body inv rank post :=
  fun proof => Nat.not_lt_of_ge bad (proof.decreases valid edge)

theorem altered_invariant [DecidablePred inv] (valid : inv s) (edge : ∀ more, body more s = more t)
    (bad : ¬ inv t) : ¬ Progress body inv rank post :=
  fun proof => bad (proof.preserves valid edge)

end Oath.BIR.Generic.Loops
