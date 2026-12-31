import OathKernel.BIR.VisitJob

namespace OathKernel.BIR.Visits
open Oath.BIR.Generic
set_option backward.match.sparseCases false

variable {r : Request} {s : Subject} {pin proof : Bytes} {p : Programs}

theorem refuse (bad : ∀ t, Inspected r s pin proof t → False) :
    inspect r s pin proof = none := by
  cases h : inspect r s pin proof with
  | none => rfl
  | some t => exact (bad t (inspect_sound h)).elim

theorem missing_bound (missing : r.fuel = none) : inspect r s pin proof = none := by
  apply refuse
  intro _ h
  rw [(prepare_exact h.read).bound] at missing
  contradiction

theorem wrong_witness (wrong : r.witness ∉ r.required) : inspect r s pin proof = none :=
  refuse fun _ h => wrong (prepare_exact h.read).live

theorem wrong_answer (read : prepare r = some p)
    (wrong : evaluate p.left r.witness p.fuel ≠ .returned r.answer) :
    inspect r s pin proof = none := by
  apply refuse
  intro _ h
  rw [Option.some.inj (read.symm.trans h.read)] at wrong
  exact wrong h.witness.2.1

theorem unequal (read : prepare r = some p) (mem : x ∈ r.required)
    (bad : ∀ n, evaluate p.left x p.fuel = .returned n →
      evaluate p.right x p.fuel ≠ .returned n) : inspect r s pin proof = none := by
  apply refuse
  intro _ h
  obtain ⟨_,_,a,b,_⟩ := h.all mem
  rw [Option.some.inj (read.symm.trans h.read)] at bad
  exact bad _ a b

theorem off_by_one (read : prepare r = some p) (mem : x ∈ r.required)
    (left : evaluate p.left x p.fuel = .returned n)
    (right : evaluate p.right x p.fuel = .returned (n+1)) :
    inspect r s pin proof = none := by
  apply unequal read mem
  intro _ a b
  rw [left] at a
  cases a
  rw [right] at b
  exact Nat.succ_ne_self _ (Scalar.Answer.returned.inj b)

-- This covers a late bounds fault or exhausted visit even when the
-- admission point succeeded and the other image faults in exactly the same way.
theorem fault (read : prepare r = some p) (mem : x ∈ r.required)
    (bad : evaluate p.left x p.fuel = .fault ∨ evaluate p.right x p.fuel = .fault) :
    inspect r s pin proof = none := by
  apply unequal read mem
  intro _ a b
  rw [a,b] at bad
  rcases bad with bad|bad <;> contradiction

theorem out_of_bounds {xs : Immutable.Views} {i : Loops.Word} {site : Site}
    (bad : (xs j).length ≤ i.eval x state) :
    Immutable.observe xs call x state more (.enter site (.inl (.read j i mode)) tail) = .fault := by
  have miss : V31.nth (xs j) (i.eval x state) = none := by
    cases eq : V31.nth (xs j) (i.eval x state) with
    | none => rfl
    | some => exact (Nat.not_lt.mpr bad (Immutable.nth_mem eq).1).elim
  simp only [Immutable.observe,Immutable.Effect.eval,miss,ite_self]

end OathKernel.BIR.Visits
