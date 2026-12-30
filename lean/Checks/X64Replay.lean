import Oath.X64.Replay.Validate

namespace Checks.X64Replay
open Oath.X64.Replay
variable {p q : Pin} {s : SourceStage} {reader : Reader} {digest : Digest} {w : Witness}

-- A regenerated instruction index agrees even if lowering erased the
-- distinction between two different source tests. It cannot resolve it.
theorem hidden (same : q.file = p.file) (entry : q.entry = p.entry)
    (diff : q.source ≠ p.source) :
    q.index = p.index ∧ ∀ hint, check s reader digest p q w hint = false := by
  constructor
  · unfold Pin.index; rw [same,entry]
  · exact fun _ => substituted fun h => diff (congrArg Pin.source h)

theorem cached (failed : sourceGate s reader p w = false) :
    check s reader digest p q w hint = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (delivered (Bool.and_eq_true_iff.mp ok).2).1
  exact Bool.false_ne_true (failed.symm.trans h)

end Checks.X64Replay
