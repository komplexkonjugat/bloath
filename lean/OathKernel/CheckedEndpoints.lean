import OathKernel.Readout

namespace OathKernel

set_option backward.match.sparseCases false

/- Check both endpoint meanings before using a closed sequent. -/

def ways (P Q : Prop) := (P → Q) ∧ (Q → P)

abbrev Assertion := Relations → Env → Prop

def Ends (ps : List Row) (P Q : Assertion) :=
  let g := ps.getLast?.getD {op := 0}
  ∀ ω ρ, (semantics ps ω g.a ρ).2 = P ω ρ ∧ (semantics ps ω g.b ρ).2 = Q ω ρ

def Proves (ps qs : List Row) (P Q : Assertion) :=
  Ends ps P Q ∧ decode (statement ps) = some ps ∧
    check (ps.length + qs.length) (statement ps) (certificate ps qs) = .closed

theorem Proves.valid {P Q : Assertion} {ps qs : List Row} (h : Proves ps qs P Q) :
    ∀ ω ρ, P ω ρ → Q ω ρ := by
  intro ω ρ
  rw [← (h.1 ω ρ).1,← (h.1 ω ρ).2]
  exact read_closed h.2.1 h.2.2 ω ρ

end OathKernel
