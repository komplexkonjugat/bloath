import OathKernel.Substitution

/- The checker reads at most a fixed number of heads. In particular it
   never evaluates a fold, even when both sides of an equation are closed. -/
namespace OathKernel

set_option backward.match.sparseCases false

def Entails (d : Den) (a b : Nat) := ∀ ρ, (d a ρ).2 → (d b ρ).2

structure Fact where
  a : Nat
  b : Nat
  used : Nat
  deriving DecidableEq

def Fact.holds (p : Fact) (d : Den) := Entails d p.a p.b

def splitFold (t : Table) (u : Plugs) (n x z s i l r b : Nat) : Bool :=
  match u[n]? with
  | none => false
  | some p =>
    match hd t p.arg with
    | .fork a rest =>
      match hd t rest with
      | .fork L R => decide (p.src = s ∧ p.dst = b ∧ p.v = i ∧ a = x ∧
          hd t L = .fold l z s i ∧ hd t R = .fold r z s i)
      | _ => false
    | _ => false

def compute (t : Table) (u : Plugs) (n b : Nat) : Bool :=
  match hd t b with
  | .eq x y =>
    match hd t x with
    | .left a =>
      match hd t a with
      | .nil => decide (n = 0 ∧ y = a)
      | .fork l _ => decide (n = 0 ∧ y = l)
      | _ => false
    | .right a =>
      match hd t a with
      | .nil => decide (n = 0 ∧ y = a)
      | .fork _ r => decide (n = 0 ∧ y = r)
      | _ => false
    | .sel a z s =>
      match hd t a with
      | .nil => decide (n = 0 ∧ y = z)
      | .fork .. => decide (n = 0 ∧ y = s)
      | _ => false
    | .fold a z s i =>
      match hd t a with
      | .nil => decide (n = 0 ∧ y = z)
      | .fork l r => splitFold t u n a z s i l r y
      | _ => false
    | _ => false
  | _ => false

/- ∃ R. ∀ x. (R(x) → B) ∧ (B → R(x)), with R absent from B.
   The checker never substitutes a predicate for another predicate. -/
def defines (t : Table) (b : Nat) : Bool :=
  match hd t b with
  | .hide c v =>
    match hd t c with
    | .all e i =>
      match hd t e with
      | .conj f g =>
        match hd t f with
        | .imp a p =>
          match hd t a with
          | .probe x k => decide (k = v ∧ hd t x = .var i ∧ hd t g = .imp p a ∧ absent t p v)
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

def nullary (t : Table) (u : Plugs) (r : Row) : Bool :=
  match r.op with
  | 33 => decide (r.a = r.b ∧ r.e = 0)
  | 34 => decide (hd t r.b = .top ∧ r.e = 0)
  | 35 => decide (hd t r.a = .bot ∧ r.e = 0)
  | 36 =>
    match hd t r.b with
    | .eq x y => decide (x = y ∧ r.e = 0)
    | _ => false
  | 37 =>
    match hd t r.a with
    | .eq x y =>
      match hd t y with
      | .fork .. => decide (hd t x = .nil ∧ hd t r.b = .bot ∧ r.e = 0)
      | _ => false
    | _ => false
  | 38 => compute t u r.e r.b
  | 39 =>
    match hd t r.a with
    | .conj x y => decide ((r.b = x ∨ r.b = y) ∧ r.e = 0)
    | _ => false
  | 40 =>
    match hd t r.b with
    | .disj x y => decide ((r.a = x ∨ r.a = y) ∧ r.e = 0)
    | _ => false
  | 41 => defines t r.b && decide (r.e = 0)
  | _ => false

variable {ω : Relations} {t : Table} {d : Den} {r : Row} {u : Plugs}
  {n b x z s i l k : Nat}

theorem splitFold_sound (m : Model ω t d) (c : Correct u d) (h : hd t x = .fork l k)
    (ok : splitFold t u n x z s i l k b = true) (ρ : Env) :
    (meaning ω d (.fold x z s i) ρ).1 = (d b ρ).1 := by
  unfold splitFold at ok
  split at ok
  · contradiction
  next p hp =>
    split at ok
    next a rest ha =>
      split at ok
      next L R hr =>
        obtain ⟨eqs, eqb, eqi, rfl, hL, hR⟩ := of_decide_eq_true ok
        have val := c.get hp ρ
        rw [eqb, eqs, eqi, m.atHead ha] at val
        simp only [meaning, m.atHead hr, m.atHead hL, m.atHead hR, m.atHead h] at val
        rw [val]
        simp only [meaning, m.atHead h, Tree.fold]
      contradiction
    contradiction

theorem compute_sound (m : Model ω t d) (c : Correct u d) (ok : compute t u n b = true)
    (ρ : Env) : (d b ρ).2 := by
  unfold compute at ok
  split at ok
  next x y h =>
    rw [m.atHead h]
    split at ok <;> try contradiction
    all_goals
      rename_i hx
      simp only [meaning, m.atHead hx]
      split at ok <;> try contradiction
    all_goals
      rename_i ha
      first
      | exact splitFold_sound m c ha ok ρ
      | rw [(of_decide_eq_true ok).2, m.atHead ha]; rfl
  contradiction

theorem defines_sound (m : Model ω t d) (ok : defines t b = true) (ρ : Env) : (d b ρ).2 := by
  unfold defines at ok
  split at ok <;> try contradiction
  rename_i c v hc
  split at ok <;> try contradiction
  rename_i e i he
  split at ok <;> try contradiction
  rename_i f g hf
  split at ok <;> try contradiction
  rename_i a p ha
  split at ok <;> try contradiction
  rename_i x k hx
  obtain ⟨rfl, hvar, hg, free⟩ := of_decide_eq_true ok
  rw [m.atHead hc]
  refine Exists.intro (fun z => (d p (set ρ i z)).2) ?_
  rw [m.atHead he]
  intro z
  simp only [m.atHead hf, m.atHead ha, m.atHead hg, m.atHead hx, m.atHead hvar,
    meaning, ← rel_commute, m.stable free]
  simp [bindRel, set, updateVar]

theorem nullary_sound (m : Model ω t d) (c : Correct u d) (ok : nullary t u r = true) :
    Entails d r.a r.b := by
  intro ρ a
  unfold nullary at ok
  split at ok
  · rw [← (of_decide_eq_true ok).1]; exact a
  · rw [m.atHead (of_decide_eq_true ok).1]; exact True.intro
  · rw [m.atHead (of_decide_eq_true ok).1] at a; exact False.elim a
  · split at ok
    next h => rw [m.atHead h, (of_decide_eq_true ok).1]; exact rfl
    contradiction
  · split at ok
    next h =>
      split at ok
      next hy =>
        rw [m.atHead h] at a
        simp only [meaning, m.atHead (of_decide_eq_true ok).1, m.atHead hy] at a
        contradiction
      contradiction
    contradiction
  · exact compute_sound m c ok ρ
  · split at ok
    next h =>
      rw [m.atHead h] at a
      rcases (of_decide_eq_true ok).1 with e | e
      · rw [e]; exact a.1
      · rw [e]; exact a.2
    contradiction
  · split at ok
    next h =>
      rw [m.atHead h]
      rcases (of_decide_eq_true ok).1 with e | e
      · rw [e] at a; exact Or.inl a
      · rw [e] at a; exact Or.inr a
    contradiction
  · exact defines_sound m (Bool.and_eq_true_iff.mp ok).1 ρ
  contradiction

end OathKernel
