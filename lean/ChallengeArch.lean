import OathKernel.Architecture

open OathKernel
namespace Paper

theorem zero_refused : ∀ pin proof : Bytes, GraphCheck.checkGraph 0 pin proof = none :=
  @OathKernel.GraphCheck.zero_refused

theorem pin_plan : ∀ {pin proof ds : Bytes} {budget more : Nat} {e f : GraphCheck.Evidence},
    GraphCheck.checkGraph budget pin proof = some e → GraphCheck.checkGraph more pin ds = some f →
    e.plan = f.plan := @OathKernel.GraphCheck.pin_plan

theorem literal_binding : ∀ {pin proof other ds : Bytes} {budget more : Nat} {e f : GraphCheck.Evidence},
    GraphCheck.checkGraph budget pin proof = some e → GraphCheck.checkGraph more other ds = some f →
    (e = f ↔ pin = other ∧ proof = ds) := @OathKernel.GraphCheck.literal_binding

theorem graph_sound : ∀ {pin proof : Bytes} {budget : Nat} {e : GraphCheck.Evidence},
    GraphCheck.checkGraph budget pin proof = some e →
    GraphCheck.Decoded budget pin proof e ∧ GraphCheck.Verified budget e.plan.parts e.proofs e.state ∧
    e.state.batch.ticks ≤ budget ∧ budget ≤ GraphCheck.workCap ∧ e.residual.Nodup ∧
    (∀ a, a ∈ e.residual ↔ GraphCheck.Exposed e.reg.net e.root a) ∧
    (∀ η, GraphCheck.Holds e.reg e.root η → Claim e.last.frame.publicRows η) :=
  @OathKernel.GraphCheck.graph_sound

theorem graph_closed : ∀ {pin proof : Bytes} {budget : Nat} {e : GraphCheck.Evidence},
    GraphCheck.checkGraph budget pin proof = some e → e.residual = [] →
    ∀ η, Claim e.last.frame.publicRows η := @OathKernel.GraphCheck.graph_closed

theorem consumer_sound : ∀ {S : Type} {j : Job S} {a : Subject} {pin proof : Bytes}
    {budget : Nat} {e : GraphCheck.Evidence}, Job.Accepted j a budget pin proof e →
    a = j.expected ∧ e.inputs = (j.consumerPin,proof) ∧
    e.residual.Nodup ∧ (∀ l, l ∈ e.residual ↔ GraphCheck.Exposed e.reg.net e.root l) ∧
    (∀ l ∈ e.residual, j.permitted l) ∧
    (∃ s, j.required s) ∧ ∀ s, j.required s → j.correct a s :=
  @OathKernel.Job.consumer_sound

open OathKernel.Job.Advance in
theorem positive : ∃ e, Job.Accepted job subject 72 (Job.singlePin rows) (Job.singleProof log) e :=
  @OathKernel.Job.Advance.positive

theorem replacement : ∀ s : Job.Advance.Input, Job.Advance.original s = Job.Advance.candidate s :=
  @OathKernel.Job.Advance.replacement

open OathKernel.Job.Degenerate in
theorem refusal :
    (∃ e, GraphCheck.checkGraph 11 (Job.singlePin rows) (Job.singleProof log) = some e ∧
      Job.ExactBinding job Job.Advance.subject (Job.singlePin rows) e ∧ Job.AuthorizedResidual job e) ∧
    Job.Coverage job ∧ Job.Adequacy job ∧ ¬Job.Admission job ∧
    ¬∃ e, Job.Accepted job Job.Advance.subject 11 (Job.singlePin rows) (Job.singleProof log) e :=
  @OathKernel.Job.Degenerate.refusal

open OathKernel.Job.Residual in
theorem authorized :
    ∃ e, Job.Accepted job subject 50 externalPin payload e ∧ e.residual = [site] ∧
      e.residual ≠ [] := @OathKernel.Job.Residual.authorized

open OathKernel.Job.Residual in
theorem unauthorized :
    (∃ e, GraphCheck.checkGraph 50 externalPin payload = some e ∧
      Job.ExactBinding denied subject externalPin e ∧ GraphCheck.Holds e.reg e.root denied.η ∧
      site ∈ e.residual ∧ ¬denied.permitted site) ∧
    ¬∃ e, Job.Accepted denied subject 50 externalPin payload e :=
  @OathKernel.Job.Residual.unauthorized

open OathKernel.LineFramer

theorem hidden_iff : ∀ {O : Type} {pack : Pack} {view : State → O},
    Hidden pack view ↔ Explicit pack view (Reach pack) := @OathKernel.LineFramer.hidden_iff

theorem malformed :
    let f : State := ⟨[],1,0⟩
    ¬I f ∧ waiting f = none ∧ take_rest f = none ∧ compact f = none :=
  @OathKernel.LineFramer.malformed

theorem skipped_line :
    next_line (append new [97,10,98,10]) = some (some [97],twoLines) ∧
    History twoLines ∧ ¬I twoLines ∧
    next_line twoLines = some (some [98],⟨[97,10,98,10],4,4⟩) ∧
    compact twoLines = some ⟨[98,10],0,2⟩ ∧
    next_line ⟨[98,10],0,2⟩ = some (none,⟨[98,10],0,2⟩) :=
  @OathKernel.LineFramer.skipped_line

theorem append_needs_boundary :
    let f : State := ⟨[10],1,1⟩
    I f ∧ AppendOnly f.pending (append f [97]).pending ∧ ¬I (append f [97]) :=
  @OathKernel.LineFramer.append_needs_boundary

theorem destructive_read :
    next_line (append new [97]) = some (none,partialLine) ∧ I partialLine ∧
    ¬AppendOnly partialLine.pending [] ∧ ¬I (callout partialLine []) ∧
    ¬AppendOnly partialLine.pending [LF] ∧ ¬I (callout partialLine [LF]) :=
  @OathKernel.LineFramer.destructive_read

theorem witness_swap :
    Explicit compact Abs Stable ∧ Explicit compact Abs History ∧
    (∃ f, Entry Stable f ∧ ¬Entry History f) ∧ Hidden compact Abs ∧
    Explicit compact Abs (Reach compact) := @OathKernel.LineFramer.witness_swap

theorem implementation_swap :
    Hidden compact unread ∧ Hidden rescan unread ∧ Hidden compact Abs ∧ ¬Hidden rescan Abs :=
  @OathKernel.LineFramer.implementation_swap

end Paper
