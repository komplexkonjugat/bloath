import OathKernel.Substitute

namespace OathKernel

set_option backward.match.sparseCases false

/-- Stages chosen purely from the object syntax, before any complete operator. -/
def Comp : List Nat → Operator → Prop
  | [], F => Describes 0 F
  | i::w, F => ∃ G H, Describes (i+1) G ∧ Comp w H ∧ F = G ∘ H

end OathKernel
