import OathKernel.Hierarchy
import OathKernel.Depth

namespace OathKernel

set_option backward.match.sparseCases false

variable {k : Nat}
theorem no_pinned_link {ps : List Row} {s : Request} {i : Nat} {pin : Bytes}
    (_frame : decode pin = some ps) (ok : load ps = some s)
    (root : formula s.nodes i = true) (rank : depth s.nodes i ≤ k) (p : Predicate) :
    ¬Between false k p (denotes (semantics ps) i p) := by
  have d : Describes k (denotes (semantics ps) i) :=
    (table_covered (fun w => (semantics_model ok w).1) _
      i (formula_lt root) k rank initial).2
  exact no_depth_link d p

end OathKernel
