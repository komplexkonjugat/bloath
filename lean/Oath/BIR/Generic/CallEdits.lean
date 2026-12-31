import Oath.BIR.Generic.CallAdequacy
import Oath.BIR.Generic.WideEdits

/- A normal closed execution discharges each visited check, including
   repeated visits with a different caller. Validate the candidate on the
   same linked bytes that supplied the execution certificate. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Execution.prefix_safe (h : Execution p entry e)
    (normal : (∃ v, e = .returned v) ∨ e = .denied) (sites : List Site) :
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
      rcases normal with ⟨_,rfl⟩|rfl <;> contradiction
  | none =>
    cases c with
    | arithmetic =>
      exact False.elim (h.no_request (payload := []) visit (by
        simp only [dispatch,hit,execute,op,checked,checked.resolve,eval]; rfl))
    | _ =>
      have bad := h.first_fault (fault := .unsupported) visit hit
        (by simp only [execute,op,checked,checked.resolve,eval])
      rcases normal with ⟨_,rfl⟩|rfl <;> contradiction

theorem Execution.safe (h : Execution p entry (.returned v)) (sites : List Site) :
    Safe p sites entry :=
  h.prefix_safe (.inl ⟨_,rfl⟩) sites

theorem Batch.Exact.authorized (bytes : Exact p rs src dst) (safe : Safe p.code (sites rs) e) :
    Authorized p.code rs e := by
  intro r mem s w seen
  obtain ⟨_,i,_,hit,coords,_⟩ := bytes.located r mem
  exact safe _ (List.mem_map_of_mem mem) s w seen i _ hit coords.2.2.2.2.2.2.1

theorem Execution.edited {p : V31.Module} (dec : V31.decodeModule src = some p)
    (h : Execution p.image.code entry (.returned v)) (edit : Batch.validate rs src dst = true) :
    V31.decode dst = some (Batch.candidate p.image rs) ∧ Batch.Exact p.image rs src dst ∧
      Equivalent p.image.code (Batch.candidate p.image rs).code entry := by
  have old : V31.decode src = some p.image := by rw [V31.decode,dec]; rfl
  obtain ⟨a,da,_,bytes⟩ := Batch.validated edit
  cases Option.some.inj (da.symm.trans old)
  have auth : ∀ a, V31.decode src = some a → Batch.Authorized a.code rs entry := by
    intro a eq
    cases Option.some.inj (eq.symm.trans old)
    exact bytes.authorized (h.safe _)
  obtain ⟨a,_,da,new,_,rfl,eq⟩ := Batch.canonical_sound edit auth
  cases Option.some.inj (da.symm.trans old)
  exact ⟨new,bytes,eq⟩

end Oath.BIR.Generic
