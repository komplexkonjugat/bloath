import Oath.BIR.Generic.ImmutableEquiv
import Oath.BIR.Generic.ImmutableTotal

namespace Oath.BIR.Generic.Immutable
set_option backward.match.sparseCases false

theorem Callee.refuse_leaf (bad : bodyAt m i ≠ some (leafCode t)) :
    Callee.validate m (.linked callee q t i) = false := by simp [validate,bad]

-- These checks apply even before the proofs in the supplied graph have
-- been checked. The selected statements must concern this physical link.
theorem Spec.at_link {c : Spec} (accepted : c.validateWith req bytes g m = true) :
    ∃ l, linkRun bytes g (g.length-1) = some l ∧
      c.matchesRequest req l.image l.callee ∧ l.callee.validate m = true ∧
      rootAt m (Graph.start g (g.length-1)) = some (c.entry l.body l.callee.code) ∧
      rootAt m (Graph.start g (g.length-1)+1) = some (c.live l.body l.callee.code req.witness) := by
  obtain ⟨l,link,valid⟩ := (Option.any_eq_true ..).mp accepted
  obtain ⟨_,roots⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨leaf,proofs⟩ := Bool.and_eq_true_iff.mp roots
  obtain ⟨sig,entry,live⟩ := of_decide_eq_true proofs
  exact ⟨_,link,sig,(Bool.and_eq_true_iff.mp leaf).2,entry,live⟩

theorem Spec.refuse_root {c : Spec} (link : linkRun bytes g (g.length-1) = some l)
    (bad : ¬ c.matchesRequest req l.image l.callee ∨ l.callee.validate m = false ∨
      rootAt m (Graph.start g (g.length-1)) ≠ some (c.entry l.body l.callee.code) ∨
      rootAt m (Graph.start g (g.length-1)+1) ≠ some (c.live l.body l.callee.code req.witness)) :
    c.validateWith req bytes g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,same,sig,leaf,entry,live⟩ := at_link ok
  cases Option.some.inj (same.symm.trans link)
  rcases bad with bad | bad | bad | bad
  · exact bad sig
  · rw [bad] at leaf; contradiction
  · exact bad entry
  · exact bad live

theorem Spec.refuse_signature {c : Spec} (dec : decode bytes = some p)
    (bad : p.main.params ≠ c.params ∨ p.main.result ≠ c.result) :
    c.validateWith req bytes g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨l,link,sig,_⟩ := at_link ok
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  cases Option.some.inj (dec.symm.trans same)
  exact bad.elim (· sig.2.2.1) (· sig.2.2.2.1)

theorem Total.refuse_root (link : linkRun bytes g (g.length-1) = some l)
    (bad : rootAt m (Graph.start g (g.length-1)) ≠
      some (entry l.image.main.params l.body l.callee.code)) :
    validateWith req bytes g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,same,valid⟩ := (Option.any_eq_true ..).mp ok
  cases Option.some.inj (same.symm.trans link)
  exact bad (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2).2.2.2

theorem Spec.refuse_caller {c : Spec} (first : decode left = some p) (second : decode right = some q)
    (different : context p ≠ context q) : c.swapWith a b left right g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨⟨_,_⟩,_,both⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨_,_,_,x,_,_,one⟩ := linked both
  obtain ⟨_,_,_,y,_,_,two⟩ := linked one
  cases Option.some.inj (first.symm.trans x)
  cases Option.some.inj (second.symm.trans y)
  exact different (of_decide_eq_true (Bool.and_eq_true_iff.mp two).2).2.2.1

end Oath.BIR.Generic.Immutable
