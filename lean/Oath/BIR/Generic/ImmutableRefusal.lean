import Oath.BIR.Generic.ImmutableEquiv
import Oath.BIR.Generic.ImmutableTotal

/- Keep the operand checks separate from the root checks. Two reads can
   produce equal words at the admission witness, or even discard both
   words. Neither fact permits changing the borrowed slot or its index. -/
namespace Oath.BIR.Generic.Immutable
set_option backward.match.sparseCases false

theorem Borrowed.swapped (live : Borrowed p xs u) (slot : V31.nth p.params i = some (.view e))
    (different : xs i ≠ xs j) : u.frame.get (.slot i) ≠ some (.slice 32 (xs j)) := by
  rw [(live i e slot).1]
  exact fun eq => different (Datum.slice.inj (Option.some.inj eq)).2

theorem wrong_extent (slot : V31.nth p.params i = some (.view expected)) (bad : extent ≠ expected) :
    effect p target f (.read d i r extent b) = none := by
  rw [effect,slot,ite_eq_right]
  exact fun eq => bad (Ty.view.inj (Option.some.inj eq.symm))

theorem wrong_width {f : Loops.Store} (reg : f.get (.reg r) = some (.num ty a)) (bad : ty ≠ .u64) :
    effect p target f (.read d i r extent b) = none := by
  have missing : Loops.num f .u64 r = none := by
    unfold Loops.num
    rw [reg]
    change (if ty = .u64 then some a else none) = none
    exact ite_eq_right bad
  simp [effect,missing]

theorem wrong_callee (other : target ≠ some callee) :
    effect p target f (.call d callee x y bytes) = none := by rw [effect,ite_eq_right other]

theorem read_operands
    (ok : effect p target f (.read d i r e b) = some (d',.read j a b')) :
    d = d' ∧ i = j ∧ V31.nth p.params i = some (.view e) ∧
      Loops.num f .u64 r = some a ∧ b = b' := by
  rw [effect] at ok
  split at ok
  · next slot =>
    obtain ⟨_,idx,h⟩ := Option.bind_eq_some_iff.mp ok
    cases h
    exact ⟨rfl,rfl,slot,idx,rfl⟩
  · contradiction

theorem stale_read
    (bad : i ≠ j ∨ Loops.num f .u64 r ≠ some a ∨ b ≠ b') :
    effect p target f (.read d i r e b) ≠ some (d',.read j a b') := by
  intro ok
  obtain ⟨_,slot,_,index,bounds⟩ := read_operands ok
  exact bad.elim (· slot) (fun h => h.elim (· index) (· bounds))

theorem above_maximum (bad : limit < a.eval x s) :
    Effect.eval xs call x s (.read j a (.indexMax limit)) = none := by
  simp [Effect.eval,permits,Nat.not_le.mpr bad]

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
