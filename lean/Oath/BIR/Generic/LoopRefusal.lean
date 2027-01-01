import Oath.BIR.Generic.LoopRanking
import Oath.BIR.Generic.LoopAdequacy
import Oath.BIR.Generic.Refuse

/- Fail closed at three different boundaries: the recovered frame,
   the exact quotation of each role, and the behavior of the original
   linked code. No package of untrusted loop annotations is accepted. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

theorem Contract.refuse_root {c : Scalar.Contract} (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (Contract.roots c (Contract.path c a))) : Contract.validate c wire budget m = false := by
  rw [Contract.validate,link,Option.any_some,Contract.accepts,reject_root bad,Bool.and_false]

theorem Bounded.refuse_root {c : Scalar.Bounded} (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (Bounded.roots c (Bounded.path a))) : Bounded.validate c wire budget m = false := by
  rw [Bounded.validate,link,Option.any_some,Bounded.accepts,reject_root bad,Bool.and_false]

theorem Contract.at_link {c : Scalar.Contract} (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (ok : Contract.validate c wire budget m = true) :
    c.Adequate p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := Contract.adequate c h ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem Contract.refuse_infinite {c : Scalar.Contract} (h : Checked m D)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (valid : Represents c.params x)
    (stream : Infinite p.image.code (Scalar.start plan.signature x .contract) seq) :
    Contract.validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := ((Contract.at_link h dec sig ok).point x valid).total
  exact fin.terminates _ stream

theorem Bounded.at_link {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (ok : Bounded.validate c wire budget m = true) : c.Adequate dom value p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := Bounded.adequate c h spec ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem Bounded.refuse {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stop : Reachable p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) (.stop s e,w))
    (bad : e ≠ .returned (.word (value n))) : Bounded.validate c wire budget m = false :=
  Bool.eq_false_iff.mpr fun ok => bad (((Bounded.at_link h spec dec sig ok).point n yes).2.unique stop)

theorem Bounded.refuse_infinite {c : Scalar.Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stream : Infinite p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) seq) :
    Bounded.validate c wire budget m = false :=
  Bool.eq_false_iff.mpr fun ok => ((Bounded.at_link h spec dec sig ok).point n yes).2.terminates _ stream

end Oath.BIR.Generic.Loops
