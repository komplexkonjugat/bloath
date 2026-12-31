import OathKernel.Readout
import OathKernel.Simulation
import OathKernel.Checker

namespace OathKernel

set_option backward.match.sparseCases false

structure Layer (I E O : Type) where
  State : Type
  machine : Relations → System State E O
  start : I → State
  domain : I → Prop

variable {I E O : Type} {S A B T U : Layer I E O} {D : I → Prop} {C : O → O → Prop}
  {k l m n b z : Nat} {ω : Relations} {p q r u : Support} {pin cert : Bytes}

def On (D : I → Prop) (S T : Layer I E O) (C : O → O → Prop) (k : Nat) (ω : Relations) :=
  ∀ i, D i → S.domain i ∧ T.domain i ∧
    Pass (S.machine ω) (T.machine ω) C k (S.start i) (T.start i)

def Under (p : Support) (P : Relations → Prop) := ∀ ω, Realizes ω p → P ω

def Encodes (pin : Bytes) (P : Relations → Prop) :=
  ∃ ps, decode pin = some ps ∧ ∀ ω, Claim ps ω ↔ P ω

theorem consume {P : Relations → Prop} (bind : Encodes pin P)
    (ok : run b pin cert = some z) : Under (selects pin z) P := by
  obtain ⟨_, e, link⟩ := bind
  exact fun ω common => (link ω).mp (read_supported e ok common)

theorem closed_world (pin : Bytes) (ω : Relations) : Realizes ω (selects pin 0) := by
  rintro p i ⟨_, h⟩
  rw [hit_zero] at h
  contradiction

theorem restrict_domain {D' : I → Prop} (h : ∀ i, D' i → D i)
    (e : Under p (On D S T C k)) : Under p (On D' S T C k) :=
  fun ω a i b => e ω a i (h i b)

theorem link {C' F : O → O → Prop} (source : Under p (On D S A C k))
    (target : Under q (On D A B C' l))
    (post : ∀ a b c, C a b → C' b c → F a c) :
    Under (merge p q) (On D S B F (k*l)) := by
  intro ω common i dom
  obtain ⟨u, v⟩ := (realizes_merge ω p q).mp common
  obtain ⟨s, _, a⟩ := source ω u i dom
  obtain ⟨_, t, b⟩ := target ω v i dom
  exact ⟨s, t, a.trans b post⟩

/- The middle relation is allowed to be asymmetric. The two surrounding
   translations and the release edit each preserve the observation. -/
theorem grounding (front : Under p (On D S A Eq k))
    (bound : Encodes pin (On D A B C l)) (ok : run b pin cert = some z)
    (release : Under r (On D B T Eq m)) (back : Under u (On D T U Eq n)) :
    Under (merge (merge (merge p (selects pin z)) r) u) (On D S U C (k*l*m*n)) := by
  have first : Under (merge p (selects pin z)) (On D S B C (k*l)) :=
    link front (consume bound ok) (by rintro _ _ _ rfl h; exact h)
  have second : Under (merge (merge p (selects pin z)) r) (On D S T C (k*l*m)) :=
    link first release (by rintro _ _ _ h rfl; exact h)
  exact link second back (by rintro _ _ _ h rfl; exact h)

end OathKernel
