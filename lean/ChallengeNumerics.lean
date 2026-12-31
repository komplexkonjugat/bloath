import OathKernel.Numerics

open OathKernel
namespace Paper

theorem representation : ∀ {a b : Shape} {f : a.Data → b.Data}, Primitive f →
    ∃ rs v i, readNodes #[] rs = some (v, []) ∧ value v i = true ∧
      (∀ r ∈ rs, Simple r) ∧
      (∀ ω (ρ : Env) x, ρ.1 0 = a.encode x → (semantics rs ω i ρ).1 = b.encode (f x)) ∧
      (rs.length ≤ cap → decode (statement rs) = some rs) :=
  @OathKernel.representation

theorem batch_exact : ∀ (t : Tree) (k : Nat) (ws : List Nat),
    (∃ p : Batches k ws, Establishes p t) ↔ width t + 1 ≤ batchCapacity k ws :=
  @OathKernel.batch_exact

theorem adaptive_exact : ∀ (t : Tree) (n : Nat),
    (∃ p : GroundTree, Affordable p n ∧ p.proves t) ↔ width t + 1 ≤ adaptiveCapacity n :=
  @OathKernel.adaptive_exact

theorem drain_gap : ∀ {f : Nat → Nat}, Numeric f →
    ∃ c, ∀ n : Nat, ∃ t, DrainInstance t (n+c) ∧
      ∀ p : GroundTree, Affordable p (f (n+c+36)) → c+36 ≤ n → ¬p.proves t :=
  @OathKernel.drain_gap

end Paper
