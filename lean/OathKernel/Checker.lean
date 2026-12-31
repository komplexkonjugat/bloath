import OathKernel.Soundness

namespace OathKernel

set_option backward.match.sparseCases false

abbrev Checker := Nat → Bytes → Bytes → Option Nat
def Preserves (edited original : Checker) :=
  ∀ b pin cert z, edited b pin cert = some z → original b pin cert = some z

variable {b z : Nat} {pin cert : Bytes}
theorem self_optimization {edited : Checker} (h : Preserves edited run)
    (ok : edited b pin cert = some z) :
    ∃ s rows, request pin = some s ∧ openProof pin cert = some rows ∧ Scoped s ∧
      (∀ ω, ∃ d, Model ω s.nodes d) ∧ Checked s rows z :=
  sound (h b pin cert z ok)

theorem common_spec_insufficient :
    ∃ a b : Checker, ∃ spec : Nat → Bytes → Bytes → Option Nat → Prop,
      (∀ n p q, spec n p q (a n p q)) ∧ (∀ n p q, spec n p q (b n p q)) ∧ ¬Preserves b a := by
  refine ⟨fun _ _ _ => none, fun _ _ _ => some 0, fun _ _ _ v => v = none ∨ v = some 0,
    fun _ _ _ => .inl rfl, fun _ _ _ => .inr rfl, ?_⟩
  intro h
  have bad : (none : Option Nat) = some 0 := h 0 [] [] 0 rfl
  contradiction

end OathKernel
