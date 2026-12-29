import Oath.BIR.CheckedRoots

/- A failed observation is independent of the reconstruction budget.
   The choice of signature depends only on the linked image and name.
   Share that choice between a point observation and a proposed proof. -/
namespace Oath.BIR.Generic.Recursion.Side
open Scalar
set_option backward.match.sparseCases false

def signatureAt (p : V31.Module) (name : List Nat) : Option Layout :=
  if p.frames.any (fun f => selfEdge f.fn) then (layout p name).map (·.signature)
  else if let some plan := Loops.layout p name then some plan.signature
  else Scalar.layout p name

theorem selected_signature (sel : select p name budget = some a) :
    signatureAt p name = some a.signature := by
  unfold select at sel
  unfold signatureAt
  split at sel
  · rename_i h
    obtain ⟨_,sig,sel⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
    cases eq
    simp only [h,ite_true,sig,Option.map_some,signature]
  · rename_i h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases sig : Loops.layout p name with
    | some plan =>
      rw [sig] at sel
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq
      rfl
    | none =>
      rw [sig] at sel
      obtain ⟨_,hit,sel⟩ := Option.bind_eq_some_iff.mp sel
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp sel
      cases eq
      exact hit

end Oath.BIR.Generic.Recursion.Side

namespace Oath.BIR.Generic.Scalar.Bounded
open Recursion
variable (c : Bounded) {value : Nat → Nat}

theorem checked (spec : c.Interprets dom value) (h : Checked m D)
    (valid : c.verifyWith wire g m budget = true) :
    ∃ p l, V31.decodeModule wire = some p ∧ Side.signatureAt p c.name = some l ∧
      c.Adequate dom value p l := by
  obtain ⟨a,sel,roots⟩ := (Option.any_eq_true ..).mp valid
  obtain ⟨p,dec,sel⟩ := Option.bind_eq_some_iff.mp sel
  exact ⟨p,a.signature,dec,Side.selected_signature sel,
    Side.mathematical_sound h (Side.selected sel) roots (spec (Side.mathematical_pins h roots).1)⟩

theorem refuse_observation (spec : c.Interprets dom value) (inside : dom x = true)
    (dec : V31.decodeModule wire = some p) (sig : Side.signatureAt p c.name = some l)
    (seen : Counter.Observed p l (inputs x) .frozen o) (diff : o ≠ .normal (value x))
    (ok : Checked m D) : c.verifyWith wire g m budget = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,dp,dl,good⟩ := c.checked spec ok valid
  cases Option.some.inj (dp.symm.trans dec)
  cases Option.some.inj (dl.symm.trans sig)
  exact Counter.disagrees seen diff (good.point x inside).2

theorem refuted (spec : c.Interprets dom value) (h : Checked m D)
    (valid : Counter.mathematical c x bad wire budget steps g m = true) :
    (∃ p l, V31.decodeModule wire = some p ∧ Side.signatureAt p c.name = some l ∧
      dom x = true ∧ Counter.Observed p l (inputs x) .frozen bad.outcome ∧
      bad.outcome ≠ .normal (value x) ∧ ¬ c.Adequate dom value p l) ∧
    ∀ E n candidate b, Checked n E → c.verifyWith wire candidate n b = false := by
  obtain ⟨p,dec,pass⟩ := (Option.any_eq_true ..).mp valid
  obtain ⟨a,sel,pass⟩ := (Option.any_eq_true ..).mp pass
  have sig := Side.selected_signature sel
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨_,lib⟩,roots⟩,_,_,domain,fn,run⟩ := pass
  obtain ⟨yes,diff⟩ := Counter.point_sound h (signed_checked h lib) spec domain fn roots
  have seen := Counter.observed run
  exact ⟨⟨p,_,dec,sig,yes,seen,diff,fun good => Counter.disagrees seen diff (good.point x yes).2⟩,
    fun _ _ _ _ => c.refuse_observation spec yes dec sig seen diff⟩

end Oath.BIR.Generic.Scalar.Bounded

namespace Oath.BIR.Generic.Recursion.Direct
open Scalar
set_option backward.match.sparseCases false

theorem interval_truth (l : Signed D) (d : Reference.Interval) (x : Nat) :
    Truth D (d.code (numeral x)) (d.inside x) := by
  have lit := compact_denotes l.base l.bit0 l.bit1
  exact l.base.both (l.base.le (lit _) (.refl _)) (l.base.le (.refl _) (lit _))

theorem mismatch (left : Counter.Observed p l (Scalar.Bounded.inputs x) .frozen a)
    (right : Counter.Observed q r (Scalar.Bounded.inputs x) .frozen b) (diff : a ≠ b) :
    ¬ Agree p q l r x := by
  obtain ⟨_,one,oa⟩ := left
  obtain ⟨_,two,ob⟩ := right
  rintro ⟨_,u,v⟩
  rw [← one.deterministic u] at oa
  rw [← two.deterministic v] at ob
  exact diff (Option.some.inj (oa.symm.trans ob))

theorem fault (left : Counter.Observed p l (Scalar.Bounded.inputs x) .frozen a)
    (bad : ∀ n, a ≠ .normal n) : ¬ Agree p q l r x := by
  rintro ⟨n,u,_⟩
  exact Counter.disagrees left (bad n) u

theorem diverges (run : Infinite p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) path)
    : ¬ Agree p q l r x := by
  rintro ⟨_,u,_⟩
  exact u.terminates _ run

theorem refuse {c : Reference.Request} (h : Checked m D)
    (dp : V31.decodeModule src = some p) (dq : V31.decodeModule dst = some q)
    (sl : Side.signatureAt p c.reference = some l) (sr : Side.signatureAt q c.implementation = some r)
    (inside : c.interval.inside x = true) (bad : ¬ Agree p q l r x) :
    validate c src dst budget g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨a,la,more⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨b,lb,good⟩ := (Option.any_eq_true ..).mp more
  rw [Side.recover,dp,Option.bind_some] at la
  rw [Side.recover,dq,Option.bind_some] at lb
  cases Option.some.inj (sl.symm.trans (Side.selected_signature la))
  cases Option.some.inj (sr.symm.trans (Side.selected_signature lb))
  exact bad ((accepted c h (Side.selected la) (Side.selected lb) good).point x inside).2

theorem refuted {c : Reference.Request} {bad : Failure} (checked : Checked m D)
    (ok : Counter.reference c x expected bad src dst budget steps g m = true) :
    (∃ p q l r, V31.decodeModule src = some p ∧ V31.decodeModule dst = some q ∧
      Side.signatureAt p c.reference = some l ∧ Side.signatureAt q c.implementation = some r ∧
      Adequate (Counter.self c) p p l l ∧ shape c l r ∧ c.interval.inside x = true ∧
      Counter.Observed p l (Scalar.Bounded.inputs x) .frozen (.normal expected) ∧
      Counter.Observed q r (Scalar.Bounded.inputs x) .frozen bad.outcome ∧
      Outcome.normal expected ≠ bad.outcome ∧ ¬ Agree p q l r x) ∧
    ∀ E n other b, Checked n E → validate c src dst b other n = false := by
  obtain ⟨p,dp,more⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨a,la,more⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨q,dq,more⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨b,lb,good⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨⟨⟨base,yes⟩,ne⟩,traces⟩ := (by simpa only [Bool.and_eq_true] using good)
  obtain ⟨sig,_,left,right⟩ := of_decide_eq_true traces
  have wrong : Outcome.normal expected ≠ bad.outcome := by
    cases bad with
    | trap => nofun
    | mismatch want got =>
      obtain ⟨rfl,_,diff⟩ := of_decide_eq_true ne
      exact fun e => diff (Outcome.normal.inj e)
  have first := Side.selected_signature la
  have second := Side.selected_signature lb
  have disagree := mismatch (Counter.observed left) (Counter.observed right) wrong
  exact ⟨⟨p,q,_,_,dp,dq,first,second,
    accepted (Counter.self c) checked (Side.selected la) (Side.selected la) base,
    sig,yes,Counter.observed left,Counter.observed right,wrong,disagree⟩,
    fun _ _ _ _ valid => refuse valid dp dq first second yes disagree⟩

end Oath.BIR.Generic.Recursion.Direct

namespace Oath.BIR
open Generic

theorem checked_claim {c : Scalar.Bounded} {value : Nat → Nat} (spec : c.Interprets dom value)
    (ok : checkGraph fuel g = true) (valid : c.verify wire g budget = true) :
    ∃ p l, V31.decodeModule wire = some p ∧ Recursion.Side.signatureAt p c.name = some l ∧
      c.Adequate dom value p l := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  exact c.checked spec (g := g) (budget := budget) (checked_interface d) valid

end Oath.BIR
