import Oath.BIR.Preservation
import Oath.BIR.Readout
import Oath.BIR.ImmutableReadout

/- The command supplies the same bytes to both validators. Apply batch
   preservation to the executions obtained from the checked graph. -/
namespace Oath.BIR
open Generic
set_option backward.match.sparseCases false

namespace Public
open Generic.Batch

theorem scalarEdit {c : Generic.Scalar.Bounded} (ok : GraphDerivable g)
    (selected : scalarReady g roles = true) (accepted : c.verify src g budget = true)
    (change : Batch.validate rows src dst = true) :
    ∃ p l d f, V31.decodeModule src = some p ∧ Recursion.Side.signatureAt p c.name = some l ∧
      Scalar (definitionAt (Graph.statements g)) d f ∧ c.Adequate d f p l ∧
      Batch.Edit p.image.code rows src dst ∧ ∀ x, d x = true →
        Preserves p.image.code rows (Generic.Scalar.start l (Generic.Scalar.Bounded.inputs x) .frozen) (.word (f x)) := by
  obtain ⟨p,l,d,f,read,sig,pub,good⟩ := scalar ok selected accepted
  have bytes := edit read change
  exact ⟨p,l,d,f,read,sig,pub,good,bytes,fun x yes => bytes.preserve (good.point x yes).2⟩

theorem viewEdit {c : Immutable.Spec} (ok : GraphDerivable g)
    (selected : viewReady g roles c = true) (accepted : c.validate req src g = true)
    (change : Batch.validate rows src dst = true) (same : Validate.viewInterface src dst = true) :
    ∃ p q s, View (definitionAt (Graph.statements g)) c s ∧
      c.Adequate req s p ∧ Batch.ViewChange p q rows src dst ∧
      ∀ xs, xs.map Immutable.Arg.ty = c.params → s.safe xs = true →
        ∃ n, Preserves p.code rows (Immutable.start xs) (.word n) ∧ s.post xs n := by
  obtain ⟨p,s,read,pub,good⟩ := view ok selected accepted
  obtain ⟨q,edit⟩ := Batch.viewEdit read change same
  refine ⟨p,q,s,pub,good,edit,?_⟩
  intro xs ty yes
  obtain ⟨n,run,post⟩ := good.point xs ty yes
  exact ⟨n,edit.bytes.preserve run,post⟩

theorem totalEdit (ok : GraphDerivable g) (accepted : Immutable.Total.validate req src g = true)
    (change : Batch.validate rows src dst = true) (same : Validate.viewInterface src dst = true) :
    ∃ p q, Immutable.Total.Adequate req p ∧
      Batch.ViewChange p q rows src dst ∧ ∀ xs, Immutable.Total.eligible p xs →
        ∃ n, Preserves p.code rows (Immutable.start xs) (.word n) := by
  obtain ⟨p,read,good⟩ := checked_immutable_total ok accepted
  obtain ⟨q,edit⟩ := Batch.viewEdit read change same
  refine ⟨p,q,good,edit,?_⟩
  intro xs valid
  obtain ⟨n,run⟩ := good.all xs valid
  exact ⟨n,edit.bytes.preserve run⟩

end Public

namespace Validate
open Generic.Recursion

theorem directEdit {c : Reference.Request} (ok : GraphDerivable g)
    (accepted : validateRecursiveReference c ref src budget g = true)
    (change : Batch.validate rows src dst = true) :
    ∃ p q l r, V31.decodeModule ref = some p ∧ V31.decodeModule src = some q ∧
      Side.signatureAt p c.reference = some l ∧ Side.signatureAt q c.implementation = some r ∧
      Direct.Adequate c p q l r ∧ Batch.Edit q.image.code rows src dst ∧
      (∀ x, c.interval.inside x = true → ∃ n,
        Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) (.returned (.word n)) ∧
        Batch.Preserves q.image.code rows (Scalar.start r (Scalar.Bounded.inputs x) .frozen) (.word n)) ∧
      (coversExport c q budget = true → ∀ x, x < 2^c.input.width → c.interval.inside x = false →
        Batch.SameDenial q.image.code rows (Scalar.start r (Scalar.Bounded.inputs x) .frozen)) := by
  obtain ⟨_,_,E,_,d⟩ := ok
  obtain ⟨a,first,more⟩ := (Option.any_eq_true ..).mp accepted
  obtain ⟨b,second,pass⟩ := (Option.any_eq_true ..).mp more
  obtain ⟨p,hp,left⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨q,hq,right⟩ := Option.bind_eq_some_iff.mp second
  have good := Direct.accepted c (checked_interface d) (Side.selected left) (Side.selected right) pass
  have bytes := Batch.edit hq change
  have sig := Side.selected_signature right
  refine ⟨p,q,_,_,hp,hq,Side.selected_signature left,sig,good,bytes,?_,?_⟩
  · intro x inside
    obtain ⟨n,run,original⟩ := (good.point x inside).2
    exact ⟨n,run,bytes.preserve original⟩
  · exact fun full _ => covers full sig good.signature.2.2.2.1 bytes

end Validate

namespace Opt.Release
variable {r : Roster} {rows : List Batch.Request} {a b : V31.Module}

theorem Bound.scalar (link : Bound r host arch rows src dst before after a b)
    {c : Scalar.Bounded} {f : Nat → Nat} (good : c.Adequate d f a l) :
    c.Adequate d f b l := by
  have point (x) (yes : d x = true) : Scalar.Bounded.Returns b l x (f x) :=
    ⟨(good.point x yes).1,relative_execution link.linked.relative (good.point x yes).2⟩
  exact ⟨good.signature,point,good.admitted.1,point _ good.admitted.1⟩

end Opt.Release
end Oath.BIR
