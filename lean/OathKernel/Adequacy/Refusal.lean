import OathKernel.Adequacy.Specification
import Oath.BIR.Generic.CounterExecution
import Oath.BIR.Preservation

namespace OathKernel.Adequacy
open Oath.BIR Oath.BIR.Generic Scalar
set_option backward.match.sparseCases false

variable {p q : Program} {r : Replay} {c : Contract} {m : V31.Module} {l : Layout}
  {source : Option Bytes} {x : Inputs}

theorem native_refuse_root {j : Job S} {s : Native.NativeStatement}
    (read : Native.decodeNativeOKS1 r.statement = some s)
    (built : s.job = some b) (bad : b.root ≠ body j.root) : r.check j = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,bound,_⟩ := Replay.checked ok
  cases Option.some.inj (read.symm.trans bound.decoded)
  exact bad (congrArg JobAdapter.ByteJob.root (Option.some.inj (built.symm.trans bound.built)))

private theorem at_entry (dec : V31.decodeModule (octets p.wire) = some m)
    (sig : layout m c.name = some l) (ok : checkContract c p source r = true) :
    c.Adequate m l := by
  obtain ⟨_,good⟩ := native_checked_contract ok
  cases Option.some.inj (dec.symm.trans good.linked.1)
  cases Option.some.inj (sig.symm.trans good.linked.2.1)
  exact good.adequate

theorem native_refuse_denied (dec : V31.decodeModule (octets p.wire) = some m)
    (sig : layout m c.name = some l)
    (stop : Reachable m.image.code (start l (values c.witness) .contract) (.stop z .denied,w)) :
    checkContract c p source r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := (at_entry dec sig ok).admitted.2.2
  have wrong := fin.unique stop
  contradiction

theorem native_refuse_fault (dec : V31.decodeModule (octets p.wire) = some m)
    (sig : layout m c.name = some l) (valid : Represents c.params x)
    (stop : Reachable m.image.code (start l x .contract) (.stop z e,w))
    (bad : ¬ NormalOrDenied e) : checkContract c p source r = false :=
  Bool.eq_false_iff.mpr fun ok => ((at_entry dec sig ok).point x valid).total.refuse bad stop

theorem native_refuse_request (dec : V31.decodeModule (octets p.wire) = some m)
    (sig : layout m c.name = some l) (valid : Represents c.params x)
    (visit : Reachable m.image.code (start l x .contract) (.run z,w))
    (openRequest : dispatch m.image.code (.run z,w) = Packets.Op.request payload) :
    checkContract c p source r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := ((at_entry dec sig ok).point x valid).total
  exact fin.no_request visit openRequest

theorem native_refuse_promise (bad : ∀ n, ¬ c.post.holds (values c.witness) n) :
    checkContract c p source r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,good⟩ := native_checked_contract ok
  obtain ⟨n,_,post⟩ := good.adequate.admitted.2.2
  exact bad n post

theorem native_refuse_undefined (valid : Represents c.params x) (bad : c.pre.eval x = none) :
    checkContract c p source r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,good⟩ := native_checked_contract ok
  rw [Clause.eval,ite_eq_left (good.adequate.point x valid).defined] at bad
  contradiction

theorem native_refuse_observation {b : BoundedClaim}
    (dec : V31.decodeModule (octets p.wire) = some m)
    (sig : layout m (octets b.name) = some l) (inside : n ∈ b.domain)
    (seen : Counter.Observed m l (Bounded.inputs n) .frozen o)
    (wrong : o ≠ .normal (b.value n)) : b.check p r = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,good⟩ := native_checked_bounded ok
  cases Option.some.inj (dec.symm.trans good.linked.1)
  cases Option.some.inj (sig.symm.trans good.linked.2.1)
  exact Counter.disagrees seen wrong (good.point n inside).2.2

-- A scalar verdict only applies to the recovered original. Validate
-- every edit on those same bytes before transporting a run.
private theorem proposed {reader : Validate.Reader}
    (read : V31.decodeModule src = some reader.image)
    (h : Validate.proposal reader src sites dst = .ok (some plan)) :
    Batch.Edit reader.image.image.code plan.rows src plan.bytes := by
  apply Batch.edit read
  unfold Validate.proposal at h
  split at h
  · split at h <;> cases h
  cases rows : sites.mapM (Validate.request reader.image) <;> rw [rows] at h
  · contradiction
  dsimp only at h
  split at h
  · split at h
    · cases h; assumption
    contradiction
  contradiction

theorem ContractResult.preserve {a : Link} (h : ContractResult c p source r a)
    (edit : Validate.proposal ⟨a.image,flag⟩ (octets p.wire) sites dst = .ok (some plan))
    (valid : Represents c.params x) (yes : c.pre.eval x = some true) :
    ∃ n, Batch.Preserves a.image.image.code plan.rows (start a.signature x .contract) (.word n) ∧
      c.post.holds x n := by
  obtain ⟨n,run,post⟩ := (h.adequate.point x valid).returns yes
  exact ⟨n,(proposed h.linked.1 edit).preserve run,post⟩

theorem BoundedClaim.Adequate.preserve {b : BoundedClaim} {a : Link} (h : b.Adequate p r a)
    (edit : Validate.proposal ⟨a.image,flag⟩ (octets p.wire) sites dst = .ok (some plan))
    (yes : n ∈ b.domain) :
    Batch.Preserves a.image.image.code plan.rows (start a.signature (Bounded.inputs n) .frozen)
      (.word (b.value n)) :=
  (proposed h.linked.1 edit).preserve (h.point n yes).2.2

namespace Comparison
variable {request : Reference.Request} {a b : Link}

theorem Result.preserve (h : Result request p q r a b)
    (edit : Validate.proposal ⟨b.image,flag⟩ (octets q.wire) sites dst = .ok (some plan))
    (yes : request.interval.inside n = true) :
    ∃ v, Execution a.image.image.code (start a.signature (Bounded.inputs n) .frozen)
      (.returned (.word v)) ∧ Batch.Preserves b.image.image.code plan.rows
      (start b.signature (Bounded.inputs n) .frozen) (.word v) := by
  obtain ⟨_,v,ref,impl⟩ := h.adequate.point n yes
  exact ⟨v,ref,(proposed h.implementation.1 edit).preserve impl⟩

theorem Result.reference_denial (h : Result request p q r a b)
    (edit : Validate.proposal ⟨a.image,flag⟩ (octets p.wire) sites dst = .ok (some plan))
    (one : a.image.frames.length = 1) (small : n < 2^request.input.bits)
    (no : request.interval.inside n = false) :
    Batch.SameDenial a.image.image.code plan.rows (start a.signature (Bounded.inputs n) .frozen) := by
  have change := proposed (reader := ⟨a.image,flag⟩) h.reference.1 edit
  exact change.denial ((h.entry n small no).2 one)

-- Reference denial alone grants no permission on the implementation.
-- Recheck the exported prefix against its own decoded entry.
theorem Result.export_denial (h : Result request p q r a b)
    (edit : Validate.proposal ⟨b.image,flag⟩ (octets q.wire) sites dst = .ok (some plan))
    (full : Validate.coversExport request b.image q.fuel = true)
    (sig : Recursion.Side.signatureAt b.image request.implementation = some b.signature)
    (small : n < 2^request.input.width) (no : request.interval.inside n = false) :
    Batch.SameDenial b.image.image.code plan.rows (start b.signature (Bounded.inputs n) .frozen) := by
  have change := proposed (reader := ⟨b.image,flag⟩) h.implementation.1 edit
  have shape : b.signature.params.map Prod.snd = [request.input] := h.adequate.signature.2.2.2.1
  exact Validate.covers full sig shape change small no

theorem Result.release {measure : Opt.Release.Measure} (h : Result request p q r a b)
    (bound : Validate.bound measure link plan (octets q.wire) = some receipt) :
    ∃ m, V31.decodeModule link.original = some m ∧
      Recursion.Direct.Adequate request a.image m a.signature b.signature ∧
      ∀ n, request.interval.inside n = true →
        ∃ v, Batch.Preserves b.image.image.code plan.rows
            (start b.signature (Bounded.inputs n) .frozen) (.word v) ∧
          Batch.Preserves m.image.code (plan.rows.map (Opt.Release.relocate m.image))
            (start b.signature (Bounded.inputs n) .frozen) (.word v) := by
  obtain ⟨_,_,_,_,_,_,check,_⟩ := Validate.bound_checked bound
  obtain ⟨_,m,ok⟩ := Opt.Release.verified (Opt.Release.checked check).2.2
  cases Option.some.inj (ok.source.symm.trans h.implementation.1)
  refine ⟨m,ok.release,ok.direct h.adequate,fun n yes => ?_⟩
  obtain ⟨_,v,_,run⟩ := h.adequate.point n yes
  exact ⟨v,(ok.preserve run).2⟩

end Comparison
end OathKernel.Adequacy
