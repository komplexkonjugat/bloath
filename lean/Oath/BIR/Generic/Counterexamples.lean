import Oath.BIR.Generic.CallReference
import Oath.BIR.Generic.ImmutableCounter

/- Connect the consumer's mathematical or reference roots to the
   observation of the decoded entry. -/
namespace Oath.BIR.Generic.Counter
open Scalar Recursion Term Model
set_option backward.match.sparseCases false

def pointRoots (x : Nat) (m : Module) : Failure → Bool
  | .trap .. => decide (rootAt m (m.length-1) = some (holdsT (glob 202 ⋆ compact x)))
  | .mismatch want got =>
    decide (want ≠ got ∧ want < 2^63 ∧ got < 2^63 ∧
      rootAt m (m.length-2) = some (holdsT (glob 202 ⋆ compact x)) ∧
      rootAt m (m.length-1) = some (ident N (glob 203 ⋆ compact x) (compact want)))

def mathematical (c : Scalar.Bounded) (x : Nat) (bad : Failure) (wire : List Nat)
    (budget steps : Nat) (g : Graph) (m : Module) :=
  atEntry wire c.name budget fun p a =>
    publicLibraries g && signedLibrary m && pointRoots x m bad &&
    decide (x < 2^63 ∧ Scalar.Bounded.shape a.signature ∧ bodyAt m 202 = some c.domain ∧
      bodyAt m 203 = some c.function ∧
      observe p a.signature (Scalar.Bounded.inputs x) .frozen steps = some bad.outcome)

theorem point_sound {bad : Failure} {c : Scalar.Bounded} {value : Nat → Nat}
    (h : Checked m D) (lib : Signed D) (spec : c.Interprets dom value)
    (d : bodyAt m 202 = some c.domain) (f : bodyAt m 203 = some c.function)
    (ok : pointRoots x m bad = true) : dom x = true ∧ bad.outcome ≠ .normal (value x) := by
  have literal := compact_denotes lib.base lib.bit0 lib.bit1
  have inside : Truth D (glob 202 ⋆ compact x) (dom x) :=
    ((h.body d).conv.app (literal x)).trans (spec lib x).1
  cases bad with
  | trap => exact ⟨h.holds lib.base (h.root (of_decide_eq_true ok)) inside,by nofun⟩
  | mismatch want got =>
    obtain ⟨diff,_,_,guard,expected⟩ := of_decide_eq_true ok
    have ref : Denotes D (glob 203 ⋆ compact x) (value x) :=
      ((h.body f).conv.app (literal x)).trans (spec lib x).2
    have answer := h.nat (h.root expected) ref (literal want)
    exact ⟨h.holds lib.base (h.root guard) inside,
      fun e => diff (answer.symm.trans (Outcome.normal.inj e).symm)⟩

theorem mathematical_failure {bad : Failure} {c : Scalar.Bounded} {value : Nat → Nat}
    (h : Checked m D) (spec : c.Interprets dom value)
    (ok : mathematical c x bad wire budget steps g m = true) :
    ∃ p a, V31.decodeModule wire = some p ∧ Side.Linked p c.name budget a ∧
      dom x = true ∧ Observed p a.signature (Scalar.Bounded.inputs x) .frozen bad.outcome ∧
      bad.outcome ≠ .normal (value x) ∧ ¬ c.Adequate dom value p a.signature := by
  obtain ⟨p,a,d,l,ok⟩ := linked ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,lib⟩,roots⟩,_,_,domain,fn,run⟩ := ok
  obtain ⟨yes,diff⟩ := point_sound h (signed_checked h lib) spec domain fn roots
  exact ⟨p,a,d,l,yes,observed run,diff,fun good => disagrees (observed run) diff (good.point x yes).2⟩

def reference (c : Reference.Request) (x expected : Nat) (bad : Failure)
    (first second : List Nat) (budget steps : Nat) (g : Graph) (m : Module) :=
  atEntry first c.reference budget fun p a =>
    atEntry second c.implementation budget fun q b =>
      Direct.accepts (self c) a a g m && c.interval.inside x &&
      difference c.result.bits expected bad &&
      decide (Direct.shape c a.signature b.signature ∧ expected < 2^c.result.bits ∧
        observe p a.signature (Scalar.Bounded.inputs x) .frozen steps = some (.normal expected) ∧
        observe q b.signature (Scalar.Bounded.inputs x) .frozen steps = some bad.outcome)

theorem reference_failure {bad : Failure} {c : Reference.Request} (h : Checked m D)
    (ok : reference c x expected bad first second budget steps g m = true) :
    ∃ p q a b, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Side.Linked p c.reference budget a ∧ Side.Linked q c.implementation budget b ∧
      Direct.Adequate (self c) p p a.signature a.signature ∧ c.interval.inside x = true ∧
      Observed p a.signature (Scalar.Bounded.inputs x) .frozen (.normal expected) ∧
      Observed q b.signature (Scalar.Bounded.inputs x) .frozen bad.outcome ∧
      bad.outcome ≠ .normal expected ∧ ¬ Direct.Adequate c p q a.signature b.signature := by
  obtain ⟨p,a,da,la,more⟩ := linked ok
  obtain ⟨q,b,db,lb,ok⟩ := linked more
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨proof,yes⟩,ne⟩,_,_,left,right⟩ := ok
  have wrong : bad.outcome ≠ .normal expected := by
    cases bad with
    | trap => nofun
    | mismatch want got =>
      obtain ⟨rfl,_,diff⟩ := of_decide_eq_true ne
      exact fun e => diff (Outcome.normal.inj e.symm)
  refine ⟨p,q,a,b,da,db,la,lb,Direct.accepted (self c) h la la proof,yes,
    observed left,observed right,wrong,?_⟩
  intro good
  obtain ⟨_,one,two⟩ := (good.point x yes).2
  obtain ⟨_,fin,out⟩ := observed left
  rw [← fin.deterministic one] at out
  cases Outcome.normal.inj (Option.some.inj out)
  exact disagrees (observed right) wrong two

end Oath.BIR.Generic.Counter
