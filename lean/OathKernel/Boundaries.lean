import OathKernel.TwoSilent
import OathKernel.Pending

/- The lower bounds are on machines where every individual observation
   already has a match. Both upper bounds also hold without this premise. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def Listed {X : Type} (S : System X Bool Unit) := ∃ f, ListsTurns S f

def SilentLimit (bound : ∀ {X : Type}, System X Bool Unit → Prop) (list : Bool) :=
  ∀ {X : Type} (S : System X Bool Unit) x, AllObservations S x → bound S →
    (list = true → Listed S) → Answers S x

def AccessibleSilent {X : Type} (S : System X Bool Unit) := WellFounded (SilentOrder S)

variable {v : Bool} {C : TestClass}

theorem SilentLimit.small (u : SilentLimit AccessibleSilent v) : SilentLimit TwoSilent v :=
  fun _ _ h t => u _ _ h t.stops

theorem SilentLimit.select (u : SilentLimit TwoSilent v)
    (regular : v = true → ∀ p, C p → Detachable p) : SelectsPair C := by
  intro f g cf cg left right h
  let P := fun b : Bool => if b then g else f
  have d : v = true → Listed (switchSystem P) := by
    intro t
    apply switch_lists
    intro a
    cases a
    · exact regular t _ cf
    exact regular t _ cg
  have e : FinitePass (switchSystem P) broadcast Eq 1 startsHere () := by
    apply (switch_finite P).mpr
    intro n
    rcases h n with p|q
    · exact ⟨false,fun i l => left _ _ (Nat.le_of_lt l) p⟩
    exact ⟨true,fun i l => right _ _ (Nat.le_of_lt l) q⟩
  have full := u (switchSystem P) startsHere
    ⟨Schedule.binary _,fun _ => True.intro,switch_behavior _,e⟩ (switch_two _) d
  obtain ⟨a,t⟩ := (switch_answer _).mp full
  cases a
  · exact .inl t
  exact .inr t

theorem silent_general :
    (SilentLimit TwoSilent false ↔ CountableCD) ∧
      (SilentLimit AccessibleSilent false ↔ CountableCD) := by
  have lower (h : SilentLimit TwoSilent false) : CountableCD :=
    constant_domain.mp (h.select (fun t => by contradiction))
  have upper (cd : CountableCD) : SilentLimit AccessibleSilent false :=
    fun _ _ h stop _ => accessible_silent cd h.binary h.done stop h.finite
  exact ⟨⟨lower,fun c => SilentLimit.small (upper c)⟩,⟨fun h => lower h.small,upper⟩⟩

theorem silent_decidable :
    (SilentLimit TwoSilent true ↔ LLPO) ∧
      (SilentLimit AccessibleSilent true ↔ LLPO) := by
  have lower (h : SilentLimit TwoSilent true) : LLPO :=
    binary_omniscience.mp (h.select (fun _ _ => id))
  have upper (l : LLPO) : SilentLimit AccessibleSilent true := by
    intro X S x h stop d
    obtain ⟨_,raw⟩ := d rfl
    exact finite_silent l raw h.done stop h.finite
  exact ⟨⟨lower,fun c => SilentLimit.small (upper c)⟩,⟨fun h => lower h.small,upper⟩⟩

end OathKernel
