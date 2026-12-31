import OathKernel.Pinned

/- A scope certificate for a shared expression. At any subformula
   independent of the newest predicate we can forget its binding. The
   stack is static: no additional instruction is run by the checker. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

def atomic : Head → Bool
  | .conj .. | .disj .. | .imp .. | .all .. | .ex .. | .hide .. => false
  | _ => true

def ignores (t : Table) (i j : Nat) := absent t i j ∨ ∃ a, hd t i = .hide a j

inductive Within (t : Table) : List Nat → Nat → Nat → Prop where
  | atom {vs k i} : atomic (hd t i) → Within t vs k i
  | pair {vs k i a e} :
      (hd t i = .conj a e ∨ hd t i = .disj a e ∨ hd t i = .imp a e) →
      Within t vs k a → Within t vs k e → Within t vs k i
  | tree {vs k i a j} : (hd t i = .all a j ∨ hd t i = .ex a j) →
      Within t vs k a → Within t vs k i
  | push {vs k i a j} : hd t i = .hide a j →
      Within t (j::vs) k a → Within t vs (k+1) i
  | pop {vs k i j} : ignores t i j → Within t vs (k+1) i → Within t (j::vs) k i

structure Assignments where
  domain : Type
  scope : domain → Scope

def frames : List Nat → Assignments
  | [] => ⟨Predicate, baseScope⟩
  | _ :: vs => ⟨Child (frames vs).scope, deepScope true (frames vs).scope⟩

def atLevel (c : Coordinates) : List Nat → Coordinates
  | [] => c
  | j :: vs => (atLevel c vs).enter j

theorem atLevel_push (c : Coordinates) (vs : List Nat) (i : Nat) :
    atLevel (c.push i) vs = (atLevel c vs).push i := by
  induction vs with
  | nil => rfl
  | cons j vs ih => rw [atLevel, atLevel, ih]; rfl

variable {d : Relations → Den} {t : Table} {i j k : Nat} {vs : List Nat}

theorem ignored (m : ∀ w, Model w t (d w)) (h : ignores t i j)
    (w : Relations) (ρ : Env) (r : Predicate) :
    d w i (bindRel ρ j r) = d w i ρ := by
  rcases h with f | ⟨a,e⟩
  · exact (m w).stable f _ _
  rw [(m w).atHead e]
  simp only [meaning, bindRel, update_twice]

theorem atomic_scope (m : ∀ w, Model w t (d w)) (e : atomic (hd t i))
    (c : Coordinates) : Describes 0 (fun p x => (d (c.service p) i (c.env p x)).2) := by
  have child (j : Nat) (lt : j < i) :
      DataMap (fun p x => (d (c.service p) j (c.env p x)).1) :=
    (table_covered m i j lt _ (Nat.le_refl _) c).1
  have order := (m (fun _ _ => False)).ordered i
  have eq : (fun p x => (d (c.service p) i (c.env p x)).2) =
      (fun p x => (meaning (c.service p) (d (c.service p)) (hd t i) (c.env p x)).2) := by
    funext p x
    rw [(m _).eval i]
  rw [eq]
  cases a : hd t i <;> rw [a] at order e <;> first | contradiction | skip
  case top => exact .one
  case eq => exact (child _ order.1).eq (child _ order.2)
  case atom _ v => exact (child _ order).test (c.external v)
  case probe _ v => exact (child _ order).test (c.bound v)
  all_goals exact .bot

def withEnv (d : Relations → Den) (i : Nat) (c : Coordinates) (p : Predicate) (x : Tree) :=
  (d (c.service p) i (c.env p x)).2

def atFrame (d : Relations → Den) (i : Nat) (c : Coordinates) (vs : List Nat)
    (z : (frames vs).domain) :=
  withEnv d i (atLevel c vs) ((frames vs).scope z).current

theorem Within.cover (m : ∀ w, Model w t (d w)) (h : Within t vs k i) (c : Coordinates) :
    Slice true k (frames vs).scope (atFrame d i c vs) := by
  induction h generalizing c with
  | @atom vs k i e =>
    exact (atomic_scope m e (atLevel c vs)).slice (Nat.zero_le k) (frames vs).scope true
  | @pair vs k i a e head _ _ ih₁ ih₂ =>
    rcases head with h|h|h
    · apply ((ih₁ c).and (ih₂ c)).congr
      intro z x
      simp only [atFrame, withEnv, (m _).atHead h, meaning]
    · apply ((ih₁ c).or (ih₂ c)).congr
      intro z x
      simp only [atFrame, withEnv, (m _).atHead h, meaning]
    · apply ((ih₁ c).imp (ih₂ c)).congr
      intro z x
      simp only [atFrame, withEnv, (m _).atHead h, meaning]
  | @tree vs k i a j head _ ih =>
    rcases head with h|h
    · apply (ih (c.push j)).all.congr
      intro z x
      simp only [atFrame, withEnv, atLevel_push, (m _).atHead h, meaning]; rfl
    · apply (ih (c.push j)).ex.congr
      intro z x
      simp only [atFrame, withEnv, atLevel_push, (m _).atHead h, meaning]; rfl
  | @push vs k i a j head _ ih =>
    let f := (frames vs).scope
    let g := atLevel c vs
    let P := fun (z : (frames vs).domain) (r : Predicate) (x : Tree) =>
      (d (g.service (f z).current) a (bindRel (g.env (f z).current x) j r)).2
    have sub : Slice true k (deepScope true f) (fun z => P z.old (first z.full)) := by
      apply Slice.congr (s := (frames (j::vs)).scope) (ih c)
      intro z x
      change Child f at z
      change withEnv d a (g.enter j) (deepScope true f z).current x ↔ _
      simp only [deepScope, enter_current, withEnv, Coordinates.enter, extends_eq z.ext]
      rfl
    apply (Slice.bind (P := P) sub).congr
    intro z x
    change (∃ r, P z r x) ↔ withEnv d i g (f z).current x
    rw [withEnv, (m _).atHead head]; rfl
  | @pop vs k i j h _ ih =>
    let f := (frames vs).scope
    let g := atLevel c vs
    apply (ih c).pop.congr
    intro z x
    change withEnv d i g (f z.old).current x ↔ withEnv d i (g.enter j) (deepScope true f z).current x
    rw [deepScope, enter_current]
    simp only [withEnv, Coordinates.enter, extends_eq z.ext, ignored m h]; rfl

theorem stack_covers (m : ∀ w, Model w t (d w)) (h : Within t [] k i) :
    Height k (denotes d i) := h.cover m initial

def OneName (t : Table) (j : Nat) := ∀ i a v, hd t i = .hide a v → v = j

theorem one_within (m : ∀ w, Model w t (d w)) (one : OneName t j) (i : Nat) :
    Within t [] 1 i ∧ Within t [j] 0 i := by
  suffices ∀ n i, i < n → Within t [] 1 i ∧ Within t [j] 0 i from
    this (i+1) i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i h; exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    intro i lt
    have prev (a : Nat) (h : a < i) := ih a (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ lt))
    have ord := (m (fun _ _ => False)).ordered i
    cases h : hd t i <;> rw [h] at ord
    case conj | disj | imp =>
      have l := prev _ ord.1
      have r := prev _ ord.2
      exact ⟨.pair (by solve | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)) l.1 r.1,
        .pair (by solve | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)) l.2 r.2⟩
    case all | ex =>
      have p := prev _ ord
      exact ⟨.tree (by first | exact .inl h | exact .inr h) p.1,
        .tree (by first | exact .inl h | exact .inr h) p.2⟩
    case hide a v =>
      obtain rfl := one i a v h
      have e : Within t [] 1 i := .push h (prev _ ord).2
      exact ⟨e,.pop (.inr ⟨a,h⟩) e⟩
    all_goals exact ⟨.atom (by rw [h]; rfl),.atom (by rw [h]; rfl)⟩

theorem one_name_obstruction (m : ∀ w, Model w t (d w)) (one : OneName t j)
    (p : Predicate) (i : Nat) : ¬ Between true 1 p (denotes d i p) :=
  no_height_link (stack_covers m (one_within m one i).1) p

end OathKernel
