import Oath.BIR.Generic.CallAdequacy
import Oath.BIR.Generic.Batch

/- A normal closed execution discharges each visited check, including
   repeated visits with a different caller. Validate the candidate on the
   same linked bytes that supplied the execution certificate. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Execution.safe (h : Execution p entry (.returned v)) (sites : List Site) :
    Safe p sites entry := by
  intro k _ s w visit i c hit op
  obtain ⟨visit,rfl⟩ := visit
  cases eval : c.eval s w.memory with
  | some result =>
    cases result with
    | ok r => exact ⟨r,eval⟩
    | error n =>
      have bad := h.first_fault (fault := .trap n i.origin) visit hit
        (by simp only [execute,op,checked,checked.resolve,eval]; rfl)
      contradiction
  | none =>
    cases c with
    | arithmetic =>
      exact False.elim (h.no_request (payload := []) visit (by
        simp only [dispatch,hit,execute,op,checked,checked.resolve,eval]; rfl))
    | _ =>
      have bad := h.first_fault (fault := .unsupported) visit hit
        (by simp only [execute,op,checked,checked.resolve,eval])
      contradiction

theorem Execution.edited {p : V31.Module} (dec : V31.decodeModule src = some p)
    (h : Execution p.image.code entry (.returned v)) (edit : Batch.validate rs src dst = true) :
    V31.decode dst = some (Batch.candidate p.image rs) ∧ Batch.Exact p.image rs src dst ∧
      Equivalent p.image.code (Batch.candidate p.image rs).code entry := by
  obtain ⟨a,old,new,exact⟩ := Batch.validated edit
  rw [V31.decode,dec,Option.map_some] at old
  cases old
  exact ⟨new,exact,simultaneous (h.safe _)⟩

end Oath.BIR.Generic
