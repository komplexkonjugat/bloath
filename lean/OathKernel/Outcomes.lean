import OathKernel.Quiet
import OathKernel.Conditions
import OathKernel.Generic

namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem comprehension_freshness :
    (¬∃ R : Predicate, ∀ x, R x ↔ ¬R x) ∧
    ¬∀ R : Predicate, (∃ Q : Predicate, Q .nil) → R .nil := by
  constructor
  · rintro ⟨R, h⟩
    have bad : ¬R .nil := fun p => (h _).mp p p
    exact bad ((h _).mpr bad)
  · intro h
    exact h (fun _ => False) ⟨fun _ => True, True.intro⟩

/- Spell out GenericReplay's couplingPin so this check only needs its
   public rows. The single existential precedes all replies and states. -/
theorem coupling_pin :
    Encodes (statement (genericHeads.take 57 ++ [{op:=17,a:=0,b:=56,c:=1}]))
      (fun ω => ∃ R : Predicate, ServiceCoupling ω R) := by
  refine ⟨genericHeads.take 57 ++ [{op:=17,a:=0,b:=56,c:=1}],by decide +kernel,?_⟩
  exact fun _ => ⟨fun h => h (plain fun _ => .nil) True.intro,fun h _ _ => h⟩

end OathKernel
