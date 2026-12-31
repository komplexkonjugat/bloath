import OathKernel.Soundness

/- A consumer can reduce its own statement to a proposition by definition.
   The proof suffix is absent from the construction of this proposition. -/
namespace OathKernel

set_option backward.match.sparseCases false

def interpret (ω : Relations) : List Row → Nat → Den → Den
  | [], _, d => d
  | r :: rs, i, d =>
    if r.op < 16 ∨ r.op = 18 ∨ r.op = 19 then interpret ω rs (i+1) (extend ω d i r.expr) else d

def semantics (ps : List Row) (ω : Relations) := interpret ω ps 0 emptyDen

def Claim (ps : List Row) (ω : Relations) : Prop :=
  let r := ps.getLast?.getD {op := 0}
  Entails (semantics ps ω) r.a r.b

variable {d : Den} {ω : Relations} {t t' : Table} {rs ps qs : List Row}
  {s : Request} {gs : Grants} {b z : Nat} {pin cert : Bytes}

theorem interpret_model (m : Model ω t d) (e : readNodes t ps = some (t', rs)) :
    Model ω t' (interpret ω ps t.size d) ∧
      ∀ r, rs.getLast? = some r → ps.getLast? = some r := by
  induction ps generalizing t d with
  | nil =>
    cases e
    exact ⟨m, fun _ h => h⟩
  | cons r ps ih =>
    rw [readNodes] at e
    rw [interpret]
    split at e
    next lt =>
      rw [ite_eq_left lt]
      dsimp only at e
      split at e
      next a =>
        obtain ⟨n, last⟩ := ih (m.grow a) e
        rw [add, Array.size_push] at n
        refine ⟨n, fun x h => ?_⟩
        have tail := last x h
        cases ps with
        | nil => contradiction
        | cons => exact tail
      contradiction
    next ge =>
      rw [ite_eq_right ge]
      cases e
      exact ⟨m, fun _ h => h⟩

theorem last_authority (ok : authorize t gs rs = some s) :
    ∃ r, rs.getLast? = some r ∧ r.a = s.domain ∧ r.b = s.observation ∧ r.c = s.subject := by
  induction rs generalizing gs with
  | nil => contradiction
  | cons r rs ih =>
    rw [authorize] at ok
    split at ok
    · split at ok
      · obtain ⟨x, e, p⟩ := ih ok
        cases rs with
        | nil => contradiction
        | cons => exact ⟨x, e, p⟩
      split at ok
      next h =>
        cases ok
        cases rs with
        | nil => exact ⟨r, rfl, rfl, rfl, rfl⟩
        | cons => cases h.2.2.2
      contradiction
    contradiction

theorem semantics_model (ok : load ps = some s) (ω : Relations) :
    Model ω s.nodes (semantics ps ω) ∧
    ∃ r, ps.getLast? = some r ∧ r.a = s.domain ∧ r.b = s.observation ∧ r.c = s.subject := by
  unfold load at ok
  split at ok
  · contradiction
  next t rs e =>
    obtain ⟨_, eq⟩ := authorize_scoped (g := #[]) (by decide) (by simp) ok
    obtain ⟨m, last⟩ := interpret_model (empty_model ω) e
    obtain ⟨r, h, p⟩ := last_authority ok
    rw [eq]
    exact ⟨m, r, last r h, p⟩

theorem readout (ok : load ps = some s) (v : Valid s z)
    (req : Requires (semantics ps ω) s.grants z) : Claim ps ω := by
  obtain ⟨m, r, h, a, b, _⟩ := semantics_model ok ω
  simp only [Claim, h, Option.getD_some, a, b]
  exact v ω _ m req

theorem read_closed (decoded : decode pin = some ps) (ok : check b pin cert = .closed)
    (ω : Relations) : Claim ps ω := by
  obtain ⟨s, e, _, h⟩ := closed_sound ok
  unfold request at e
  rw [decoded] at e
  obtain ⟨m, r, eq, a, b, _⟩ := semantics_model e ω
  simp only [Claim, eq, Option.getD_some, a, b]
  exact (h ω).2 _ m

/- Combining jobs does not identify two warrants just because the two
   requests assigned them the same position in their local dictionaries. -/
abbrev Support := Bytes → Nat → Prop
def selects (pin : Bytes) (z : Nat) : Support := fun p i => p = pin ∧ hit z i = true
def merge (x y : Support) : Support := fun p i => x p i ∨ y p i

def Realizes (ω : Relations) (u : Support) :=
  ∀ p i, u p i → ∀ rows s g, decode p = some rows → load rows = some s →
    s.grants[i]? = some g → ∀ ρ, (semantics rows ω g.statement ρ).2

theorem realizes_merge (ω : Relations) (u v : Support) :
    Realizes ω (merge u v) ↔ Realizes ω u ∧ Realizes ω v := by
  refine ⟨fun h => ⟨fun p i k => h p i (Or.inl k), fun p i k => h p i (Or.inr k)⟩, ?_⟩
  intro h p i k
  exact k.elim (h.1 p i) (h.2 p i)

theorem read_supported (decoded : decode pin = some ps) (ok : run b pin cert = some z)
    (common : Realizes ω (selects pin z)) : Claim ps ω := by
  obtain ⟨s, _, e, _, _, _, x⟩ := sound ok
  unfold request at e
  rw [decoded] at e
  exact readout e x.entails (fun i g h l => common _ _ ⟨rfl, h⟩ ps s g decoded e l)

theorem inconsistent_grants :
    (∃ ω : Relations, ω 0 .nil) ∧ (∃ ω : Relations, ¬ω 0 .nil) ∧
    ¬∃ ω : Relations, ω 0 .nil ∧ ¬ω 0 .nil := by
  exact ⟨⟨fun _ _ => True, True.intro⟩, ⟨fun _ _ => False, id⟩, fun ⟨_, p, q⟩ => q p⟩

end OathKernel
