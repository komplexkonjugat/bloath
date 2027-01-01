import OathKernel.Native.Budget

namespace OathKernel

/-- The consumer's correctness obligation at each required start. -/
def Job.goal (j : Job S) (s : S) := j.required s → j.correct j.expected s

namespace Native
open GraphCheck

set_option backward.match.sparseCases false

variable {S : Type} {j : Job S} {s : NativeStatement} {actual : Subject}
  {budget other : Nat} {raw : Bytes} {e : Evidence} {r : Cert.Report}
  {c : Cert.Certificate} {x : Codec.Streams}

/-- The consumer supplies the job and all three semantic premises. The
    byte comparison binds its subject, pin and bounded root. Native replay
    uses an empty permission book even if the caller permits other sites. -/
theorem ExactBinding.accepted (bound : ExactBinding s actual budget e)
    (built : s.job = some (JobAdapter.describe j)) (fit : Small j.root)
    (admitStart : j.Admission) (cover : j.Coverage) (adequate : j.Adequacy) :
    j.Accepted actual budget e.inputs.1 e.inputs.2 e := by
  let closed := {j with permitted := fun _ => False}
  have sites : ∀ l, Cert.permit [] l = true ↔ closed.permitted l :=
    fun _ => ⟨fun h => Bool.false_ne_true h,fun h => False.elim h⟩
  obtain ⟨checked,link,_⟩ := (JobAdapter.check_job_correspondence (j := closed) fit sites).mp
    (bound.replay _ built)
  exact ⟨checked,⟨link.subject,link.statement,link.root⟩,admitStart,cover,adequate,
    Job.noResidual j bound.closed⟩

private theorem consumer (h : j.Accepted actual budget x.1 x.2 e) : ∀ start, j.goal start := by
  obtain ⟨same,_,_,_,_,_,sound⟩ := Job.consumer_sound h
  rw [same] at sound
  exact sound

theorem native_okp1_consumer_sound (built : s.job = some (JobAdapter.describe j))
    (fit : Small j.root) (admitStart : j.Admission) (cover : j.Coverage) (adequate : j.Adequacy)
    (ok : replayNativeOKP1 s actual budget raw = some e) : ∀ start, j.goal start :=
  consumer (x := e.inputs)
    ((replayNativeOKP1_exact_binding ok).2.accepted built fit admitStart cover adequate)

theorem native_okc1_consumer_sound (built : s.job = some (JobAdapter.describe j))
    (fit : Small j.root) (admitStart : j.Admission) (cover : j.Coverage) (adequate : j.Adequacy)
    (ok : replayNativeOKC1 s actual budget raw = some r) : ∀ start, j.goal start := by
  obtain ⟨_,v,_,_,_,bound,_⟩ := replayNativeOKC1_exact_binding ok
  exact consumer (x := v.inputs) (bound.accepted built fit admitStart cover adequate)

theorem native_okp1_wrong_subject (wrong : actual ≠ s.expected) :
    replayNativeOKP1 s actual budget raw = none :=
  refuse fun _ h => wrong (replayNativeOKP1_exact_binding h).2.subject

theorem native_okc1_wrong_subject (wrong : actual ≠ s.expected) :
    replayNativeOKC1 s actual budget raw = none := by
  apply refuse
  intro _ h
  obtain ⟨_,_,_,_,_,bound,_⟩ := replayNativeOKC1_exact_binding h
  exact wrong bound.subject

-- Fix the streams before considering a second replay. This includes
-- compact evidence, whose expansion itself tests the supplied budget.
private theorem okp1_fixed (read : decodeNativeOKP1 raw budget = some x)
    (ok : replayNativeOKP1 s actual other raw = some e) :
    checkGraph other x.1 x.2 = some e ∧ e.residual = [] := by
  obtain ⟨read',bound⟩ := replayNativeOKP1_exact_binding ok
  rw [decodeNativeOKP1_unique read read']
  exact ⟨bound.checked,bound.closed⟩

private theorem okc1_fixed (read : Cert.decode_cert raw = some c)
    (expand : Codec.expand .D budget c.compact = some x)
    (ok : replayNativeOKC1 s actual other raw = some r) :
    ∃ v, checkGraph other x.1 x.2 = some v ∧ v.residual = [] := by
  obtain ⟨d,v,read',_,expand',bound,_⟩ := replayNativeOKC1_exact_binding ok
  rw [← Option.some.inj (read.symm.trans read')] at expand'
  rw [expand_unique expand expand']
  exact ⟨v,bound.checked,bound.closed⟩

theorem native_okp1_residual_refused (read : decodeNativeOKP1 raw budget = some x)
    (checked : checkGraph budget x.1 x.2 = some e) (openLeaf : e.residual ≠ []) :
    replayNativeOKP1 s actual budget raw = none := by
  apply refuse
  intro _ ok
  obtain ⟨same,closed⟩ := okp1_fixed read ok
  exact openLeaf (Option.some.inj (same.symm.trans checked) ▸ closed)

theorem native_okc1_residual_refused (read : Cert.decode_cert raw = some c)
    (expand : Codec.expand .D budget c.compact = some x)
    (checked : checkGraph budget x.1 x.2 = some e) (openLeaf : e.residual ≠ []) :
    replayNativeOKC1 s actual budget raw = none := by
  apply refuse
  intro _ ok
  obtain ⟨_,same,closed⟩ := okc1_fixed read expand ok
  exact openLeaf (Option.some.inj (same.symm.trans checked) ▸ closed)

theorem native_okp1_short_budget_refused (read : decodeNativeOKP1 raw budget = some x)
    (checked : checkGraph budget x.1 x.2 = some e) :
    replayNativeOKP1 s actual (e.state.batch.ticks - 1) raw = none := by
  apply refuse
  intro _ ok
  have low := (okp1_fixed read ok).1
  rw [short_graph_refused checked] at low
  contradiction

theorem native_okc1_short_budget_refused (read : Cert.decode_cert raw = some c)
    (expand : Codec.expand .D budget c.compact = some x)
    (checked : checkGraph budget x.1 x.2 = some e) :
    replayNativeOKC1 s actual (e.state.batch.ticks - 1) raw = none := by
  apply refuse
  intro _ ok
  obtain ⟨_,low,_⟩ := okc1_fixed read expand ok
  rw [short_graph_refused checked] at low
  contradiction

theorem non_native_header_refused (wrong : raw.take 6 ≠ nativeHeader) :
    decodeNativeOKS1 raw = none :=
  refuse fun _ h => wrong (decodeNativeOKS1_canonical h).1

theorem legacy_oms1_refused (tail : Bytes) :
    decodeNativeOKS1 ([79,77,83,1] ++ tail) = none := by
  apply non_native_header_refused
  intro h
  have eq := congrArg (fun bs => (bs.drop 1).head?) h
  exact (by decide : (some (77 : UInt8)) ≠ some 75) eq

-- Surface OKS1 has a canonical single-octet module count (at most 32)
-- where the native envelope requires the N discriminator.
theorem legacy_oks1_refused (count : UInt8) (tail : Bytes) (small : count.toNat ≤ moduleCap) :
    decodeNativeOKS1 ([79,75,83,1,count] ++ tail) = none := by
  apply non_native_header_refused
  intro h
  have eq : some count = some 78 := congrArg (fun bs => (bs.drop 4).head?) h
  rw [Option.some.inj eq] at small
  exact (by decide : ¬(78 : UInt8).toNat ≤ moduleCap) small

end Native
end OathKernel
