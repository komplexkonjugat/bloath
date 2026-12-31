import OathKernel.Service

namespace OathKernel

set_option backward.match.sparseCases false

inductive Synchronized (ω : Relations) : Tree → Tree → Prop where
  | start (x : Tree) : Synchronized ω x (history x)
  | step {x t r} : Synchronized ω x t → allowed ω x r →
      Synchronized ω (ripple r) (save r t)

theorem agreeOnRuns {ω : Relations} {P : Predicate} {x t : Tree}
    (ok : ServiceCoupling ω P) (h : Synchronized ω x t) :
    x = t.left ∧ (P (.fork x t) ↔ x = t.left) := by
  induction h with
  | start x => exact ⟨rfl,fun _ => rfl,fun _ => (ok .nil x .nil).1⟩
  | @step x t r _ permit ih =>
    have next := ((ok r x t).2 (ih.2.mpr ih.1)).2.2 permit
    exact ⟨ripple_shift _,fun _ => ripple_shift _,fun _ => next.2⟩

theorem sameOnRuns {ω : Relations} {P Q : Predicate} {x t : Tree}
    (p : ServiceCoupling ω P) (q : ServiceCoupling ω Q) (h : Synchronized ω x t) :
    P (.fork x t) ↔ Q (.fork x t) :=
  (agreeOnRuns p h).2.trans (agreeOnRuns q h).2.symm

end OathKernel
