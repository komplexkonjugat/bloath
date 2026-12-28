import Oath.BIR.Generic.ImmutableAdequacy
import Oath.BIR.Counter

/- A point proof supplies the domain and, for a mismatch, the reference
   value. Only a closed trace of the decoded packet machine can supply
   the observation. Requests, proof gaps and exhaustion cannot refute. -/
namespace Oath.BIR.Generic.Immutable
open Term Model
set_option backward.match.sparseCases false

def outcome : Exit → Option Outcome
  | .returned (.word v) => some (.normal v)
  | .trap 0 o _ => some (.trap .overflow o)
  | .trap 1 o _ => some (.trap .divisionByZero o)
  | .trap 2 o _ => some (.trap .shiftOutOfBounds o)
  | .trap 3 o _ => some (.trap .bounds o)
  | .trap 4 o _ => some (.trap .requiresClause o)
  | .trap 5 o _ => some (.trap .ensuresClause o)
  | .denied => some .denied
  | .proofGap o => some (.proofGap o)
  | _ => none

theorem normal_outcome (ok : outcome e = some (.normal n)) : e = .returned (.word n) := by
  unfold outcome at ok
  split at ok <;> cases ok
  rfl

def runSteps (p : Code) : Nat → Config → Option Outcome
  | _,(.stop _ e,_) => outcome e
  | 0,(.run _,_) => none
  | k+1,(.run s,w) =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick c m => runSteps p k (c,{w with memory := m})
    | _ => none

theorem observe_sound (ok : runSteps p k entry = some o) :
    ∃ e, Execution p entry e ∧ outcome e = some o := by
  induction k generalizing entry with
  | zero =>
    obtain ⟨ctl,w⟩ := entry
    cases ctl with
    | stop => exact ⟨_,.done,ok⟩
    | run => contradiction
  | succ k ih =>
    obtain ⟨ctl,w⟩ := entry
    cases ctl with
    | stop => exact ⟨_,.done,ok⟩
    | run s =>
      rw [runSteps] at ok
      cases step : (dispatch p (.run s,w) : Packets.Op (.run s)) <;> rw [step] at ok
      · obtain ⟨_,fin,eq⟩ := ih ok
        exact ⟨_,.tick step fin,eq⟩
      all_goals contradiction

namespace Spec
variable (c : Spec)

def counterRoots (xs : Inputs) (m : Module) : Failure → Bool
  | .trap .. => decide (rootAt m (m.length-1) = some (holdsT (c.safe (actual xs))))
  | .mismatch want got =>
    decide (want ≠ got ∧ want < 2^c.result.width ∧ got < 2^c.result.width ∧
      rootAt m (m.length-2) = some (holdsT (c.exactAt (actual xs))) ∧
      rootAt m (m.length-1) = some (ident N (applyAll (glob c.reference) (actual xs)) (compact want)))

def counterWith (point : Request) (failure : Failure) (bytes : List Nat) (m : Module)
    (steps : Nat) :=
  let xs := point.witness
  (decode bytes).any fun p =>
    Immutable.pinned m && c.pinned m && c.counterRoots xs m failure &&
      decide (p.main.name = point.name ∧ p.leaves.map (·.2.name) = point.leaf.toList ∧
        p.main.params = c.params ∧ p.main.result = c.result ∧ xs.map Arg.ty = c.params ∧
        runSteps p.code steps (start xs) = some failure.outcome)

def validateCounter (point : Request) (failure : Failure) (bytes : List Nat) (g : Graph)
    (steps : Nat) := c.counterWith point failure bytes (Graph.statements g) steps

theorem counter_sound {failure : Failure} (h : Checked m D) (l : Pins D)
    (eq : c.Equations D) (spec : c.Interprets s)
    (ty : xs.map Arg.ty = c.params) (ok : c.counterRoots xs m failure = true) :
    s.safe xs = true ∧ ∀ n, s.post xs n → failure.outcome ≠ .normal n := by
  have dom := c.safe_denotes l eq spec ty
  cases failure with
  | trap k i =>
    exact ⟨h.holds l.base (h.root (of_decide_eq_true ok)) dom,by intro n _; nofun⟩
  | mismatch want got =>
    obtain ⟨diff,_,_,guard,expected⟩ := of_decide_eq_true ok
    obtain ⟨_,_,test,ref⟩ := spec.read l eq xs ty
    have inside := h.holds l.base (h.root guard) (l.base.both dom test)
    obtain ⟨safe,exactAt⟩ := Bool.and_eq_true_iff.mp inside
    have answer := h.nat (h.root expected) ref (l.number want)
    refine ⟨safe,?_⟩
    intro n post same
    exact diff (answer.symm.trans ((post.2 exactAt).symm.trans (Outcome.normal.inj same).symm))

theorem refutes {point : Request} {failure : Failure} (spec : c.Interprets s)
    (h : Checked m D) (valid : c.counterWith point failure bytes m steps = true) :
    (∃ p e, decode bytes = some p ∧ s.safe point.witness = true ∧
      Execution p.code (start point.witness) e ∧ outcome e = some failure.outcome ∧
      ∀ n, s.post point.witness n → failure.outcome ≠ .normal n) ∧
    ∀ r g m' D', Checked m' D' → c.validateWith r bytes g m' = false := by
  obtain ⟨p,dec,a⟩ := (Option.any_eq_true ..).mp valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨lib,pins⟩,roots⟩,_,_,_,_,ty,run⟩ := a
  obtain ⟨safe,wrong⟩ := c.counter_sound h (pins_of_checked h lib) (c.equations h pins) spec ty roots
  obtain ⟨e,fin,value⟩ := observe_sound run
  obtain ⟨_,_,stop⟩ := fin.finish .start
  refine ⟨⟨p,e,dec,safe,fin,value,wrong⟩,?_⟩
  intro r g m' D' checked
  apply c.refuse checked spec dec ty safe stop
  rintro n post rfl
  exact wrong n post (Option.some.inj value.symm)

end Spec
end Oath.BIR.Generic.Immutable
