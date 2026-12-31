import OathKernel.Dependent.Graph
import Oath.BIR.CheckedRoots

/- Connect OathKernel.Dependent.replay (verified solely by OathKernel's
   proof-graph checker) to the surface .proof typing and model semantics.
   No legacy kernel checker is invoked. -/
namespace OathKernel.Dependent

open Oath

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

theorem nth_eq_itemAt {α : Type} (xs : List α) (i : Nat) :
    nth xs i = Oath.BIR.Wire.itemAt xs i := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem equations_eq (E : Oath.Env) : equations E = Oath.defs E := by
  funext i
  simp only [equations,Oath.defs,nth_eq_itemAt]

private theorem lookup_of_nth {Γ : Ctx} {i : Nat} {A : Term}
    (e : nth Γ i = some A) : Oath.Lookup Γ i (Term.shift (i+1) A) := by
  rw [nth_eq_itemAt] at e
  exact Oath.Lookup.get e

theorem Ty.toSurface {E : Oath.Env} {Γ : Ctx} {t A : Term}
    (h : Ty E Γ t A) : Oath.Ty E Γ t A := by
  induction h with
  | var e => exact .var (lookup_of_nth e)
  | con => exact .con
  | glob e cl => exact .glob (by rwa [← nth_eq_itemAt]) cl
  | univ => exact .univ
  | pi _ _ a b => exact .pi a b
  | lam _ _ a b => exact .lam a b
  | app _ _ f x => exact .app f x
  | conv _ eq t => exact .conv t (by rwa [← equations_eq])

theorem Checks.toSurface {E : Oath.Env} {t A : Term}
    (h : Checks E t A) : Oath.Checks E t A :=
  ⟨h.1.imp fun _ a => a.toSurface,h.2.toSurface⟩

theorem PrefixOK.toValid {E : Oath.Env} (h : PrefixOK E) : Oath.Valid E := by
  induction h with
  | start => exact .start
  | extend _ c ih => exact .extend ih c.toSurface

/-- Soundness of OathKernel.Dependent.replay into the surface .proof
    derivation, strictly backed by OathKernel.GraphCheck.checkGraph with zero
    residual obligations. -/
theorem replay_derives {g : Graph} {pin proof : Bytes} {budget : Nat}
    (h : (replay g budget pin proof).isSome = true) :
    ∃ e, GraphCheck.checkGraph budget pin proof = some e ∧ e.residual = [] ∧
      GraphDerivable g ∧ e.state.batch.ticks ≤ budget := by
  obtain ⟨⟨e,eq,closed,d⟩,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨e,eq,closed,d,(GraphCheck.graph_sound eq).2.2.1⟩

end OathKernel.Dependent
