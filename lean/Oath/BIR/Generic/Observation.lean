import Oath.BIR.Generic.Counterexamples
import Oath.BIR.Generic.ObservationRun

namespace Oath.BIR.Generic.OCV
set_option backward.match.sparseCases false
open Immutable Term

-- A point may use any admitted word telescope. Specialize the consumer's
-- two selected slots in argument order, independently of the witness.
def applied (f : Term) (quoteWord : Nat → Term) (xs : Inputs) :=
  xs.foldl (fun g a => g ⋆ quoteWord a.value) f

private theorem applied_compact (lib : Signed D) (xs : Inputs) (h : Conv D f g) :
    Conv D (applied f compact xs) (applied g numeral xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons a xs ih =>
    exact ih (h.app (Scalar.compact_denotes lib.base lib.bit0 lib.bit1 a.value))

structure Words where
  domain : Nat
  function : Nat

structure Words.Reads (c : Words) (D : Defs) (xs : Inputs) (inside : Bool) (value : Nat) : Prop where
  domain : Truth D (applied (glob c.domain) numeral xs) inside
  answer : Denotes D (applied (glob c.function) numeral xs) value

def scalarRoots (c : Words) (x : Point) (m : Module) :=
  let d := holdsT (applied (glob c.domain) compact x.inputs)
  Recursion.signedLibrary m && match x.expected with
  | none => decide (rootAt m (m.length-1) = some d)
  | some a => decide (rootAt m (m.length-2) = some d ∧
      rootAt m (m.length-1) =
        some (ident N (applied (glob c.function) compact x.inputs) (compact a)))

theorem scalar_sound {c : Words} {x : Point} (h : Checked m D)
    (spec : c.Reads D x.inputs inside value) (ok : scalarRoots c x m = true) (valid : x.valid = true) :
    inside = true ∧ x.observed ≠ .normal value := by
  obtain ⟨lib,roots⟩ := Bool.and_eq_true_iff.mp ok
  have l := Recursion.signed_checked h lib
  have dom := (applied_compact l _ (.refl _)).trans spec.domain
  cases a : x.expected with
  | none =>
    rw [a] at roots
    refine ⟨h.holds l.base (h.root (of_decide_eq_true roots)) dom,?_⟩
    intro eq
    rw [Point.valid,eq,a] at valid
    contradiction
  | some want =>
    rw [a] at roots
    obtain ⟨guard,answer⟩ := of_decide_eq_true roots
    have ref := (applied_compact l _ (.refl _)).trans spec.answer
    have same := h.nat (h.root answer) ref (Scalar.compact_denotes l.base l.bit0 l.bit1 want)
    refine ⟨h.holds l.base (h.root guard) dom,?_⟩
    intro eq
    rw [Point.valid,eq,a] at valid
    exact of_decide_eq_true (show decide (want ≠ value) = true from valid) same.symm

def viewRoots (c : Spec) (x : Point) (m : Module) :=
  Immutable.pinned m && c.pinned m && c.counterRoots x.inputs m x.obligation &&
    decide (x.inputs.map Arg.ty = c.params)

theorem view_sound {c : Spec} (h : Checked m D) (spec : c.Interprets s)
    (ok : viewRoots c x m = true) (valid : x.valid = true) :
    s.safe x.inputs = true ∧ ∀ n, s.post x.inputs n → x.observed ≠ .normal n := by
  simp only [viewRoots,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lib,pins⟩,roots⟩,ty⟩ := ok
  obtain ⟨safe,diff⟩ := c.counter_sound h (pins_of_checked h lib) (c.equations h pins) spec ty roots
  refine ⟨safe,?_⟩
  obtain ⟨xs,_|want,got⟩ := x <;> cases got
  · contradiction
  · intro _ _; nofun
  · intro n post eq
    cases eq
    exact diff _ post rfl
  contradiction

theorem scalar_refutes {c : Words} (h : Checked m D)
    (spec : c.Reads D xs inside value) (roots : scalarRoots c x m = true)
    (ok : confirm p steps i xs x = true) :
    inside = true ∧ ¬ Execution p i (.returned (.word value)) := by
  rw [← (confirmed ok).1] at spec
  obtain ⟨yes,diff⟩ := scalar_sound h spec roots (confirmed ok).2.1
  exact ⟨yes,excludes ok diff⟩

theorem view_refutes {c : Spec} (h : Checked m D) (spec : c.Interprets s)
    (roots : viewRoots c x m = true) (ok : confirm p steps (start xs) xs x = true) :
    s.safe xs = true ∧ ∀ n, s.post xs n → ¬ Execution p (start xs) (.returned (.word n)) := by
  obtain ⟨inside,diff⟩ := view_sound h spec roots (confirmed ok).2.1
  rw [(confirmed ok).1] at inside diff
  exact ⟨inside,fun n post => excludes ok (diff n post)⟩

end Oath.BIR.Generic.OCV
