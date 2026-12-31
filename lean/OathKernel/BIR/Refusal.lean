import OathKernel.BIR.Inspect

namespace OathKernel.BIR
open GraphCheck
set_option backward.match.sparseCases false

variable {r : Review} {c : Capture} {ds : Bytes}

theorem refuse (reject : ∀ t, Inspected r c ds t → False) : inspect r c ds = none := by
  cases h : inspect r c ds with
  | none => rfl
  | some t => exact (reject t (inspect_exact h)).elim

theorem swapped_links (different : c.subject.linked ≠ r.subject.linked) :
    inspect r c ds = none :=
  refuse fun _ h => different (congrArg Subject.linked h.derived.literal)

theorem exchanged_roles (different : c.roles ≠ bindings r) : inspect r c ds = none :=
  refuse fun _ h => different h.roles

theorem changed_constant (changed : c.subject.original ≠ r.key.original.bytes) :
    inspect r c ds = none :=
  refuse fun _ h => changed (congrArg Subject.original h.derived.literal)

-- A scalar read of a named definition is deterministic on the selected
-- wire. Equal ID numbers do not allow replacing the initializer.
theorem conflicting_initializer {m n : Oath.BIR.Generic.V31.Module}
    (original : Oath.BIR.Generic.V31.decodeModule (raw r.key.original.bytes) = some m)
    (actual : Oath.BIR.Generic.V31.decodeModule (raw c.subject.original) = some n)
    (left : (Oath.BIR.Generic.V31.nth m.consts i).bind (named m) = some a)
    (right : (Oath.BIR.Generic.V31.nth n.consts i).bind (named n) = some b)
    (different : a ≠ b) : inspect r c ds = none := by
  apply changed_constant
  intro same
  rw [same,original] at actual
  cases actual
  exact different (Option.some.inj (left.symm.trans right))

theorem narrowed_domain (changed : c.subject.domain ≠ r.subject.domain) :
    inspect r c ds = none :=
  refuse fun _ h => changed (congrArg Subject.domain h.derived.literal)

theorem incomplete_domain (short : r.key.domain.lo ≠ 0 ∨
    r.key.domain.hi + 1 ≠ r.key.input.bound) : inspect r c ds = none :=
  refuse fun _ h => short.elim (· h.derived.lo) (· h.derived.hi)

theorem unpermitted {l : Leaf} {e : Evidence}
    (checked : checkGraph workCap c.pin ds = some e)
    (live : l ∈ e.residual) (denied : permit r.key l = false) :
    inspect r c ds = none := by
  apply refuse
  intro t h
  rw [h.pinned,h.replay] at checked
  cases checked
  rw [h.allowed l live] at denied
  contradiction

theorem tampered_pin (read : derive r c.subject = some p)
    (changed : c.pin ≠ (quote r p).pin) : inspect r c ds = none := by
  apply refuse
  intro t h
  exact changed (by rw [h.pinned,h.quoted,Option.some.inj (read.symm.trans h.read)])

theorem tampered_body {j : Job S} {actual : Subject} {budget : Nat} {pin : Bytes}
    {permit : Leaf → Bool} {e : Evidence}
    (checked : checkGraph budget pin ds = some e)
    (different : bytes ≠ body e.last.frame.publicRows) :
    JobAdapter.checkJob {JobAdapter.describe j with root := bytes} actual budget pin ds permit =
      none := by
  unfold JobAdapter.checkJob
  split
  · rfl
  rw [checked]
  exact ite_eq_right (fun h => different h.1.symm)

end OathKernel.BIR
