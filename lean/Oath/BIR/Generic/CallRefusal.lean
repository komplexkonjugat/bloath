import Oath.BIR.Generic.CallEquiv
import Oath.BIR.Generic.CallRanking
import Oath.BIR.Generic.Refuse

namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

namespace Contract
variable {c : Scalar.Contract}

theorem refuse_root (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (roots c a.body)) : validate c wire budget m = false := by
  rw [validate,link,Option.any_some,accepts,reject_root bad,Bool.and_false]

theorem at_link (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (ok : validate c wire budget m = true) :
    c.Adequate p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := adequate c h ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem refuse_infinite (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (valid : Represents c.params x)
    (stream : Infinite p.image.code (Scalar.start plan.signature x .contract) seq) :
    validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := ((at_link h dec sig ok).point x valid).total
  exact fin.terminates _ stream

theorem refuse_fault (h : Checked m D)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (valid : Represents c.params x)
    (stop : Reachable p.image.code (Scalar.start plan.signature x .contract) (.stop s e,w))
    (bad : ¬ NormalOrDenied e) : validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((at_link h dec sig ok).point x valid).total.refuse bad stop

theorem refuse_depth (h : Checked m D) (link : recover wire c.name budget = some a)
    (valid : Represents c.params x) (yes : c.pre.value.eval x = true)
    (bad : ∀ k, a.body.run .contract x k = .fault) : validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validate,link,Option.any_some]
  intro ok
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,wide⟩,_⟩,_⟩,compact⟩,loops⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,_⟩ := h.roots checked
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  have e : Support D c.enc := by
    rw [Scalar.Contract.enc,ite_eq_left wide]
    exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
  let f := a.body.quotePath .contract 219 c.enc c.pre.defined
  obtain ⟨_,proof⟩ := instantiate h L (f.goal_sub c) entry valid
  have input (j) : Denotes D (numeral (x j)) (x j) := .refl _
  obtain ⟨_,normal,_⟩ := (Loops.exactRun h L (Loops.pins_of_checked h loops) proof
    (c.pre.value.denotes L e input) (a.body.denotes L (pins_of_checked h pins) e input)).1 yes
  simp only [Body.guarded,bad,ite_self] at normal
  contradiction

end Contract

namespace Bounded
variable {c : Scalar.Bounded} {v : Nat → Nat}

theorem refuse_root (link : recover wire c.name budget = some a)
    (bad : let j := Graph.start g (g.length-1)
           let r := a.body.frozen.bounded c
           rootAt m j ≠ some r.entry ∨ rootAt m (j+1) ≠ some r.live) :
    validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validate,link,Option.any_some]
  intro ok
  obtain ⟨_,_,_,_,entry,live⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  exact bad.elim (fun h => h entry) (fun h => h live)

theorem at_link (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (ok : validate c wire budget g m = true) : c.Adequate dom v p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := adequate c h spec ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem refuse (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stop : Reachable p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) (.stop s e,w))
    (bad : e ≠ .returned (.word (v n))) : validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact bad (((at_link h spec dec sig ok).point n yes).2.unique stop)

theorem refuse_infinite (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stream : Infinite p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) seq) :
    validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((at_link h spec dec sig ok).point n yes).2.terminates _ stream

end Bounded
end Oath.BIR.Generic.Recursion
