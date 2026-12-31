import OathKernel.Grounding

/- A bounded local matching problem is first order. For fixed bounds,
   disjunction, conjunction and a first-order quantifier per intermediate
   state suffice. The execution being checked need not be bounded. -/
namespace OathKernel

set_option backward.match.sparseCases false

def anyBelow : Nat → (Nat → Prop) → Prop
  | 0, _ => False
  | n+1, P => anyBelow n P ∨ P n

def allBelow : Nat → (Nat → Prop) → Prop
  | 0, _ => True
  | n+1, P => allBelow n P ∧ P n

theorem any_index {n : Nat} {P : Nat → Prop} (h : anyBelow n P) : ∃ j, j < n ∧ P j := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases h with x|x
    · obtain ⟨j, l, p⟩ := ih x
      exact ⟨j, Nat.lt_succ_of_lt l, p⟩
    · exact ⟨n, Nat.lt_succ_self n, x⟩

theorem all_index {n j : Nat} {P : Nat → Prop} (h : allBelow n P) (lt : j < n) : P j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact ih h.1 l
    · exact h.2

variable {X Y E O : Type} {S : System X E O} {T : System Y E O}
  {C : O → O → Prop} {R : Coupling X Y} {k d n : Nat} {x x' : X} {y : Y} {e : Option E}

def segment (A : System X E O) : Nat → X → Option E → X → Prop
  | 0, x, e, z => e = none ∧ x = z
  | n+1, x, e, z => ∃ a,
      (A.turn x none a ∧ segment A n a e z) ∨
      (A.turn x e a ∧ segment A n a none z)

theorem segment_sound (h : segment S n x e x') : Path S x n (event e) x' := by
  induction n generalizing x e with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | succ n ih =>
    obtain ⟨a, ⟨turn, tail⟩ | ⟨turn, tail⟩⟩ := h
    · exact .cons turn (ih tail)
    · have p := Path.cons turn (ih tail)
      simpa only [event, List.append_nil] using p

def Conditions (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (R : Coupling X Y) (k d : Nat) (a : X) (b : Y) :=
  anyBelow k (R a b) ∧ allBelow k fun i => ∀ x y, R x y i →
    (∀ e y', T.turn y e y' → ∃ x', anyBelow (d+1) fun n =>
      segment S n x e x' ∧ anyBelow k fun j => R x' y' j ∧ 1+j ≤ n*k+i) ∧
    (∀ v, T.done y v → ∃ u z, C u v ∧ S.done z u ∧ anyBelow (d+1) fun n =>
      segment S n x none z) ∧
    (Live S x → Live T y)

theorem conditions_pass (h : Conditions S T C R k d x y) : Pass S T C k x y := by
  obtain ⟨i, lt, pair⟩ := any_index h.1
  refine ⟨fun a b j => j < k ∧ R a b j, i, ?_, lt, pair⟩
  constructor
  · exact fun _h => _h.1
  · rintro a b j label next ⟨small, linked⟩ move
    obtain ⟨a', path⟩ := (all_index h.2 small a b linked).1 label next move
    obtain ⟨l, _, p, dst⟩ := any_index path
    obtain ⟨v, less, q, credit⟩ := any_index dst
    exact ⟨a', l, v, segment_sound p, ⟨less, q⟩, credit⟩
  · rintro a b j v ⟨small, linked⟩ exit
    obtain ⟨u, z, post, done, ps⟩ := (all_index h.2 small a b linked).2.1 v exit
    obtain ⟨l, _, path⟩ := any_index ps
    exact ⟨u, ⟨z, l, segment_sound path, done⟩, post⟩
  · rintro a b j ⟨small, linked⟩
    exact (all_index h.2 small a b linked).2.2

variable {I : Type} {A B : Layer I E O} {D : I → Prop} {b z : Nat}
  {pin cert : Bytes} {V : Relations → I → Coupling A.State B.State}

def LocalGoal (A B : Layer I E O) (D : I → Prop) (C : O → O → Prop) (k d : Nat)
    (V : Relations → I → Coupling A.State B.State) (ω : Relations) :=
  ∀ i, D i → A.domain i ∧ B.domain i ∧
    Conditions (A.machine ω) (B.machine ω) C (V ω i) k d (A.start i) (B.start i)

theorem checked_pass (bind : Encodes pin (LocalGoal A B D C k d V))
    (ok : run b pin cert = some z) : Under (selects pin z) (On D A B C k) := by
  intro ω real i dom
  obtain ⟨a, t, p⟩ := consume bind ok ω real i dom
  exact ⟨a, t, conditions_pass p⟩

theorem local_grounding {F T U : Layer I E O} {l m n : Nat} {p q r : Support}
    (front : Under p (On D F A Eq l))
    (bind : Encodes pin (LocalGoal A B D C k d V)) (ok : run b pin cert = some z)
    (release : Under q (On D B T Eq m)) (back : Under r (On D T U Eq n)) :
    Under (merge (merge (merge p (selects pin z)) q) r) (On D F U C (l*k*m*n)) := by
  have first : Under (merge p (selects pin z)) (On D F B C (l*k)) :=
    link front (checked_pass bind ok) (by rintro _ _ _ rfl h; exact h)
  have second : Under (merge (merge p (selects pin z)) q) (On D F T C (l*k*m)) :=
    link first release (by rintro _ _ _ h rfl; exact h)
  exact link second back (by rintro _ _ _ h rfl; exact h)

/- Neither matching return values alone nor a common prefix of replies
   implies a simulation. The source can return immediately with no turn. -/
def halted : System Unit Unit Unit := ⟨fun _ _ _ => False, fun _ _ => True⟩
def stalled : System Unit Unit Unit := ⟨fun _ _ _ => False, fun _ _ => False⟩
def spinning : System Unit Unit Unit := ⟨fun _ e _ => e = none, fun _ _ => False⟩
def extraReply : System Unit Unit Unit := ⟨fun _ e _ => e = some (), fun _ _ => True⟩

theorem constant_path {n : Nat} {w : List Unit} {s : Unit} (p : Path halted () n w s) :
    n = 0 ∧ w = [] := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons h => contradiction

theorem no_stall (k : Nat) : ¬Pass halted stalled Eq k () () := by
  rintro ⟨_, _, a, p⟩
  rcases a.live p (.inl ⟨(), True.intro⟩) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> contradiction

theorem no_spin (k : Nat) : ¬Pass halted spinning Eq k () () := by
  intro sim
  have forever : Diverges spinning () :=
    ⟨fun _ => True, True.intro, fun _ _ => ⟨(), 0, .cons (e := none) rfl .nil, True.intro⟩⟩
  obtain ⟨_, _, p, _, start, step⟩ := sim.behavior.silent 0 [] () .nil forever
  obtain ⟨_, _, q, _⟩ := step _ start
  have bad := (constant_path q).1
  contradiction

theorem no_extra_reply (k : Nat) : ¬Pass halted extraReply Eq k () () := by
  rintro ⟨_, _, a, p⟩
  obtain ⟨_, _, _, path, _⟩ := a.turn (e := some ()) (y' := ()) p rfl
  have bad := (constant_path path).2
  contradiction

end OathKernel
