import Oath.BIR.Generic.Entry
import Oath.BIR.Generic.Counterexamples
import Oath.BIR.Generic.CallEquiv
import Oath.BIR.Generic.ImmutableEquiv
import Oath.BIR.Generic.ImmutableTotal

/- A consumer selects the proposition, including both sides of any
   comparison. Recover each path from its linked image. Only the form of
   the execution proof depends on whether the path needs a fuel family. -/
namespace Oath.BIR.Generic
open Recursion
set_option backward.match.sparseCases false

namespace Recursion.Side

def contract (c : Scalar.Contract) (m : Module) (p : V31.Module) : Side → Bool
  | .scalar l t => c.accepts ⟨p,l,t⟩ m
  | .loop l t => Loops.Contract.accepts c ⟨p,l,t⟩ m
  | .calls l b => Recursion.Contract.accepts c ⟨p,l,b⟩ m

theorem contract_sound {c : Scalar.Contract} {a : Side} (h : Checked m D)
    (dec : V31.decodeModule wire = some p) (link : Linked p c.name budget a)
    (ok : a.contract c m p = true) : c.Adequate p a.signature := by
  cases a with
  | scalar l t =>
    have proof : c.validate wire budget m = true := by
      simp only [Scalar.Contract.validate,Scalar.recover,dec,Option.bind_eq_bind,Option.bind_some,link.1,link.2]
      exact ok
    obtain ⟨_,_,da,sig,good⟩ := c.adequate h proof
    cases Option.some.inj (da.symm.trans dec)
    cases Option.some.inj (sig.symm.trans link.1)
    exact good
  | loop l t =>
    have proof : Loops.Contract.validate c wire budget m = true := by
      simp only [Loops.Contract.validate,Loops.recover,dec,Option.bind_eq_bind,Option.bind_some,link.1,link.2]
      exact ok
    obtain ⟨_,_,da,sig,good⟩ := Loops.Contract.adequate c h proof
    cases Option.some.inj (da.symm.trans dec)
    cases Option.some.inj (sig.symm.trans link.1)
    exact good
  | calls l b =>
    have proof : Recursion.Contract.validate c wire budget m = true := by
      simp only [Recursion.Contract.validate,Recursion.recover,dec,Option.bind_eq_bind,Option.bind_some,link.1,link.2]
      exact ok
    obtain ⟨_,_,da,sig,good⟩ := Recursion.Contract.adequate c h proof
    cases Option.some.inj (da.symm.trans dec)
    cases Option.some.inj (sig.symm.trans link.1)
    exact good

def support (g : Graph) (m : Module) (a : Side) :=
  match a with
  | .scalar .. => publicLibraries g && signedLibrary m
  | .loop .. | .calls .. => libraries g a.recursive && extensions m 204 a.recursive

def mathematical (c : Scalar.Bounded) (g : Graph) (m : Module) (a : Side) :=
  a.support g m && a.rootsAt c g m (g.length-1)

theorem mathematical_sound {c : Scalar.Bounded} {a : Side} {value : Nat → Nat} (h : Checked m D)
    (link : Linked p c.name budget a) (ok : a.mathematical c g m = true)
    (spec : c.ReadsAt D dom value) : c.Adequate dom value p a.signature := by
  obtain ⟨lib,roles⟩ := Bool.and_eq_true_iff.mp ok
  cases a with
  | scalar l t =>
    obtain ⟨_,sig,d,fn,entry,live⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp roles).2
    exact c.sound h (signed_checked h (Bool.and_eq_true_iff.mp lib).2) spec (h.body d) (h.body fn)
      sig link.2 (h.root entry) (h.root live)
  | loop l t | calls l t =>
    obtain ⟨signed,loops,pins⟩ := pair_extensions h (Bool.and_eq_true_iff.mp lib).2
    exact (sound h spec signed loops pins link roles).2

theorem mathematical_pins {c : Scalar.Bounded} {a : Side} (h : Checked m D)
    (ok : a.mathematical c g m = true) :
    Signed D ∧ bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function := by
  obtain ⟨lib,roles⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,d,fn,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp roles).2
  refine ⟨?_,d,fn⟩
  cases a with
  | scalar => exact signed_checked h (Bool.and_eq_true_iff.mp lib).2
  | loop | calls => exact (pair_extensions h (Bool.and_eq_true_iff.mp lib).2).1

end Recursion.Side

inductive CounterSpec where
  | contract (c : Scalar.Contract) (xs : List Nat) (k : Trap) (atSite : Origin)
  | mathematical (c : Scalar.Bounded) (x : Nat) (bad : Failure)
  | immutable (c : Immutable.Spec) (point : Immutable.Request) (bad : Failure)
  | reference (c : Reference.Request) (baseline : List Nat) (x expected : Nat) (bad : Failure)

inductive Specification where
  | contract (c : Scalar.Contract)
  | total (r : Immutable.Request)
  | mathematical (c : Scalar.Bounded)
  | immutable (c : Immutable.Spec) (r : Immutable.Request)
  | reference (c : Reference.Request) (baseline : List Nat)
  | equiv (c : Comparison)
  | swap (c : Immutable.Spec) (left right : Immutable.Request)
  | counterexample (point : CounterSpec)

structure Application where
  wire : List Nat
  other : List Nat := []
  budget : Nat
  steps : Nat := 0

namespace Specification

-- The graph adapter always supplies its own relocation. The separate
-- module argument also admits a standalone checked contract module.
def validateWith (a : Application) (g : Graph) (m : Module) : Specification → Bool
  | .contract c => Counter.atEntry a.wire c.name a.budget (Side.contract c m)
  | .total r => Immutable.Total.validateWith r a.wire g m
  | .mathematical c => (Side.recover a.wire c.name a.budget).any (Side.mathematical c g m)
  | .immutable c r => c.validateWith r a.wire g m
  | .reference c ref => decide (a.other = ref) && Direct.validate c ref a.wire a.budget g m
  | .equiv c => c.validate a.other a.wire a.budget g m
  | .swap c l r => c.swapWith l r a.other a.wire g m
  | .counterexample (.contract c xs k i) => Counter.contract c xs k i a.wire a.budget a.steps
  | .counterexample (.mathematical c x bad) => Counter.mathematical c x bad a.wire a.budget a.steps g m
  | .counterexample (.immutable c r bad) => c.counterWith r bad a.wire m a.steps
  | .counterexample (.reference c ref x n bad) =>
    decide (a.other = ref) && Counter.reference c x n bad ref a.wire a.budget a.steps g m

def Linked (a : Application) (name : List Nat) (post : V31.Module → Scalar.Layout → Prop) :=
  ∃ p l, V31.decodeModule a.wire = some p ∧ Side.Linked p name a.budget l ∧ post p l.signature

def Pair (a : Application) (left right : List Nat)
    (post : V31.Module → V31.Module → Scalar.Layout → Scalar.Layout → Prop) :=
  ∃ p q l r, V31.decodeModule a.other = some p ∧ V31.decodeModule a.wire = some q ∧
    Side.Linked p left a.budget l ∧ Side.Linked q right a.budget r ∧ post p q l.signature r.signature

def Refuted (a : Application) : CounterSpec → Prop
  | .contract c xs k i => Linked a c.name fun p l =>
      c.shape l ∧ Scalar.Represents c.params (Scalar.values xs) ∧
      Counter.Observed p l (Scalar.values xs) .contract (.trap k i) ∧ ¬ c.Adequate p l
  | .mathematical c x bad => ∀ dom value, c.Interprets dom value → Linked a c.name fun p l =>
      dom x = true ∧ Counter.Observed p l (Scalar.Bounded.inputs x) .frozen bad.outcome ∧
      bad.outcome ≠ .normal (value x) ∧ ¬ c.Adequate dom value p l
  | .immutable c r bad => ∀ s, c.Interprets s → ∃ p e, Immutable.decode a.wire = some p ∧
      s.safe r.witness = true ∧ Execution p.code (Immutable.start r.witness) e ∧
      Immutable.outcome e = some bad.outcome ∧ ∀ n, s.post r.witness n → bad.outcome ≠ .normal n
  | .reference c ref x n bad => a.other = ref ∧ Pair a c.reference c.implementation fun p q l r =>
      Direct.Adequate (Counter.self c) p p l l ∧ c.interval.inside x = true ∧
      Counter.Observed p l (Scalar.Bounded.inputs x) .frozen (.normal n) ∧
      Counter.Observed q r (Scalar.Bounded.inputs x) .frozen bad.outcome ∧
      bad.outcome ≠ .normal n ∧ ¬ Direct.Adequate c p q l r

def Adequate (a : Application) : Specification → Prop
  | .contract c => Linked a c.name c.Adequate
  | .total r => ∃ p, Immutable.decode a.wire = some p ∧ Immutable.Total.Adequate r p
  | .mathematical c => ∀ dom value, c.Interprets dom value → Linked a c.name (c.Adequate dom value)
  | .immutable c r => ∀ s, c.Interprets s → ∃ p, Immutable.decode a.wire = some p ∧ c.Adequate r s p
  | .reference c ref => a.other = ref ∧ Pair a c.reference c.implementation (Direct.Adequate c)
  | .equiv c => ∀ dom value, c.left.Interprets dom value →
      Pair a c.left.name c.right.name fun p q l r => c.Adequate p q l r dom value
  | .swap c l r => ∀ s, c.Interprets s → ∃ p q, Immutable.decode a.other = some p ∧
      Immutable.decode a.wire = some q ∧ c.Swap l r s p q
  | .counterexample x => Refuted a x

theorem adequate {s : Specification} {a : Application} (h : Checked m D)
    (ok : s.validateWith a g m = true) : s.Adequate a := by
  cases s with
  | contract c =>
    obtain ⟨p,l,dec,link,good⟩ := Counter.linked ok
    exact ⟨p,l,dec,link,Side.contract_sound h dec link good⟩
  | total r => exact Immutable.Total.adequate h ok
  | mathematical c =>
    intro dom value spec
    obtain ⟨p,l,dec,link,good⟩ := Side.linked ok
    exact ⟨p,l,dec,link,Side.mathematical_sound h link good (spec (Side.mathematical_pins h good).1)⟩
  | immutable c r => exact fun _ spec => c.adequate h spec ok
  | reference c ref =>
    obtain ⟨same,good⟩ := Bool.and_eq_true_iff.mp ok
    have eq := of_decide_eq_true same
    subst ref
    exact ⟨rfl,Direct.adequate c h good⟩
  | equiv c => exact fun _ _ spec => c.adequate h spec ok
  | swap c l r => exact fun _ spec => c.substitution h spec ok
  | counterexample x =>
    cases x with
    | contract => exact Counter.contract_trap ok
    | mathematical => exact fun _ _ spec => Counter.mathematical_failure h spec ok
    | immutable c r bad => exact fun _ spec => (c.refutes spec h ok).1
    | reference c ref x n bad =>
      obtain ⟨same,good⟩ := Bool.and_eq_true_iff.mp ok
      have eq := of_decide_eq_true same
      subst ref
      exact ⟨rfl,Counter.reference_failure h good⟩

theorem changed_reference {a : Application} (changed : a.other ≠ ref) :
    (reference c ref).validateWith a g m = false ∧
    (counterexample (.reference c ref x n bad)).validateWith a g m = false := by
  simp only [validateWith,decide_eq_false changed,Bool.false_and, and_self]

end Specification
end Oath.BIR.Generic
