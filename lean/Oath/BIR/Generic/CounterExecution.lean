import Oath.BIR.Generic.ScalarContract
import Oath.BIR.Generic.CallSide
import Oath.BIR.Generic.Reference

/- A counterexample fixes a point and a typed observation. Reuse the
   packet interpreter for every fragment. A proof gap, an open request,
   an excluded input and an unfinished run cannot establish a failure. -/
namespace Oath.BIR.Generic.Immutable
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

end Oath.BIR.Generic.Immutable

namespace Oath.BIR.Generic.Counter
open Scalar Recursion
set_option backward.match.sparseCases false

def observe (p : V31.Module) (l : Scalar.Layout) (xs : Scalar.Inputs) (mode : Mode) (steps : Nat) :=
  Immutable.runSteps p.image.code steps (Scalar.start l xs mode)

def Observed (p : V31.Module) (l : Scalar.Layout) (xs : Scalar.Inputs) (mode : Mode) (o : Outcome) :=
  ∃ e, Execution p.image.code (Scalar.start l xs mode) e ∧ Immutable.outcome e = some o

theorem observed (ok : observe p l xs mode steps = some o) : Observed p l xs mode o :=
  Immutable.observe_sound ok

theorem disagrees (run : Observed p l xs mode o) (diff : o ≠ .normal n) :
    ¬ Execution p.image.code (Scalar.start l xs mode) (.returned (.word n)) := by
  obtain ⟨_,fin,eq⟩ := run
  intro good
  rw [← fin.deterministic good] at eq
  exact diff (Option.some.inj eq.symm)

def atEntry (wire name : List Nat) (budget : Nat) (test : V31.Module → Side → Bool) :=
  (V31.decodeModule wire).any fun p => (Side.select p name budget).any (test p)

theorem linked (ok : atEntry wire name budget test = true) :
    ∃ p a, V31.decodeModule wire = some p ∧ Side.Linked p name budget a ∧ test p a = true := by
  obtain ⟨p,d,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨a,sel,good⟩ := (Option.any_eq_true ..).mp rest
  exact ⟨p,a,d,Side.selected sel,good⟩

-- A source contract needs no mathematical point proof: the selected
-- entry itself executes its clause checks. A denial is not a trap.
def contract (c : Scalar.Contract) (xs : List Nat) (k : Trap) (site : Origin)
    (wire : List Nat) (budget steps : Nat) :=
  atEntry wire c.name budget fun p a =>
    witnessOk c.params xs && decide (c.shape a.signature ∧
      observe p a.signature (values xs) .contract steps = some (.trap k site))

theorem contract_trap {c : Scalar.Contract} {site : Origin} (ok : contract c xs k site wire budget steps = true) :
    ∃ p a, V31.decodeModule wire = some p ∧ Side.Linked p c.name budget a ∧
      c.shape a.signature ∧ Represents c.params (values xs) ∧
      Observed p a.signature (values xs) .contract (.trap k site) ∧ ¬ c.Adequate p a.signature := by
  obtain ⟨p,a,d,l,ok⟩ := linked ok
  obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sig,run⟩ := of_decide_eq_true ok
  have repr := witness_represents valid
  refine ⟨p,a,d,l,sig,repr,observed run,?_⟩
  intro good
  obtain ⟨e,fin,out⟩ := observed run
  obtain ⟨_,yes,allowed⟩ := (good.point _ repr).total
  rw [fin.deterministic yes] at allowed
  cases e with
  | returned v => cases v <;> cases out
  | denied => cases out
  | _ => contradiction

def self (c : Reference.Request) := {c with implementation := c.reference}

def difference (width expected : Nat) : Failure → Bool
  | .mismatch want got => decide (want = expected ∧ got < 2^width ∧ want ≠ got)
  | .trap .. => true

end Oath.BIR.Generic.Counter
