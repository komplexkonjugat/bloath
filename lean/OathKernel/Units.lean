import OathKernel.MarkedHistory

namespace OathKernel

set_option backward.match.sparseCases false

/- A numeral is a spine of empty trees. -/

def units : Nat → Tree
  | 0 => .nil
  | n+1 => .fork .nil (units n)

theorem width_units (n : Nat) : width (units n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

end OathKernel
