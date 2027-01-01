import Oath.BIR.Generic.ScalarExecution

/- A comparison uses the consumer's literal interval and signatures.
   Agreement is a pair of executions on the two decoded images. -/
namespace Oath.BIR.Reference

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.inside (d : Interval) (x : Nat) := decide (d.lo ≤ x) && decide (x ≤ d.hi)

structure Request where
  reference : List Nat
  implementation : List Nat
  input : Ty
  result : Ty
  interval : Interval
  witness : Nat

end Oath.BIR.Reference

namespace Oath.BIR.Generic.Recursion.Direct
open Scalar Reference
set_option backward.match.sparseCases false
variable (c : Request)

def shape (l r : Layout) :=
  8 ≤ c.input.width ∧ (8 ≤ c.result.width ∨ c.result = .bool) ∧
    l.params.map Prod.snd = [c.input] ∧ r.params.map Prod.snd = [c.input] ∧
    l.result = c.result ∧ r.result = c.result ∧ c.interval.hi < 2^c.input.bits

instance (l r : Layout) : Decidable (shape c l r) := by unfold shape; infer_instance

def Agree (p q : V31.Module) (l r : Layout) (x : Nat) :=
  ∃ v, Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) (.returned (.word v)) ∧
    Execution q.image.code (Scalar.start r (Scalar.Bounded.inputs x) .frozen) (.returned (.word v))

structure Adequate (c : Request) (p q : V31.Module) (l r : Layout) : Prop where
  signature : shape c l r
  point : ∀ x, c.interval.inside x = true → x < 2^c.input.bits ∧ Agree p q l r x
  outside : ∀ x, x < 2^c.input.bits → c.interval.inside x = false →
    Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .contract) .denied
  admitted : c.interval.inside c.witness = true ∧ Agree p q l r c.witness

end Oath.BIR.Generic.Recursion.Direct
