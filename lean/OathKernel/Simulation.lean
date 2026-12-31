import Init

/- Operational readout. A trace contains only visible labels. The natural
   number on a path counts all machine transitions, including silent ones. -/
namespace OathKernel

set_option backward.match.sparseCases false

universe u v w a b
structure System (X : Type u) (E : Type a) (O : Type b) where
  turn : X → Option E → X → Prop
  done : X → O → Prop

variable {X : Type u} {Y : Type v} {Z : Type w} {E : Type a} {O : Type b}
  {S : System X E O} {T : System Y E O} {U : System Z E O}
  {x x' x'' : X} {y y' : Y} {z : Z} {k m i j n l : Nat}
  {w w' : List E} {e : Option E} {o : O}

def event : Option E → List E
  | none => []
  | some e => [e]

inductive Path (S : System X E O) : X → Nat → List E → X → Prop
  | nil {x : X} : Path S x 0 [] x
  | cons {x x' x'' : X} {e : Option E} {n : Nat} {w : List E} :
      S.turn x e x' → Path S x' n w x'' → Path S x (n+1) (event e ++ w) x''

def Live (S : System X E O) (x : X) := (∃ o, S.done x o) ∨ ∃ e x', S.turn x e x'

def Returns (S : System X E O) (x : X) (w : List E) (o : O) :=
  ∃ x' n, Path S x n w x' ∧ S.done x' o

def Moves (S : System X E O) (x' x : X) := ∃ e, S.turn x e x'
def Stops (S : System X E O) (x : X) := Acc (Moves S) x
def Safe (S : System X E O) (x : X) := ∀ n w x', Path S x n w x' → Live S x'

theorem Path.one (p : S.turn x e x') : Path S x 1 (event e) x' := by
  simpa only [List.append_nil] using Path.cons p .nil

theorem Path.join (p : Path S x n w x') (q : Path S x' l w' x'') :
    Path S x (n+l) (w ++ w') x'' := by
  induction p with
  | nil => simpa only [Nat.zero_add, List.nil_append] using q
  | cons step _ ih => rw [Nat.succ_add, List.append_assoc]; exact .cons step (ih q)

theorem Path.zero (p : Path S x 0 w x') : x = x' ∧ w = [] := by
  cases p
  exact ⟨rfl, rfl⟩

theorem Path.stops (p : Path S x n w x') (a : Stops S x) : Stops S x' := by
  induction p with
  | nil => exact a
  | cons step _ ih => exact ih (Acc.inv a ⟨_, step⟩)

def Later (S : System X E O) (x' x : X) := ∃ n w, Path S x (n+1) w x'

theorem stops_later (a : Stops S x) : Acc (Later S) x := by
  induction a with
  | intro x _ ih =>
    apply Acc.intro
    rintro z ⟨n, w, p⟩
    cases p with
    | cons h tail =>
      have first := ih _ ⟨_, h⟩
      cases n with
      | zero => rw [← tail.zero.1]; exact first
      | succ n => exact Acc.inv first ⟨n, _, tail⟩

abbrev Coupling (X : Type u) (Y : Type v) := X → Y → Nat → Prop

/- i is current credit. A source turn buys k target turns. Every target
   turn is charged one unit. No credit is spent or created for the exit. -/
structure Sim (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (k : Nat) (R : Coupling X Y) : Prop where
  bound : ∀ {x y i}, R x y i → i < k
  turn : ∀ {x y i e y'}, R x y i → T.turn y e y' →
    ∃ x' n j, Path S x n (event e) x' ∧ R x' y' j ∧ 1 + j ≤ n*k + i
  done : ∀ {x y i v}, R x y i → T.done y v →
    ∃ u, Returns S x [] u ∧ C u v
  live : ∀ {x y i}, R x y i → Live S x → Live T y

variable {C D F : O → O → Prop} {R : Coupling X Y} {Q : Coupling Y Z}

theorem credit_chain {a b c d e f g : Nat} (p : a+b ≤ c+d) (q : e+f ≤ g+b) :
    e+a+f ≤ c+g+d := by
  rw [Nat.add_right_comm, Nat.add_right_comm c]
  refine Nat.le_trans (Nat.add_le_add_right q a) ?_
  rw [Nat.add_comm g, Nat.add_right_comm, Nat.add_comm b]
  exact Nat.add_le_add_right p _

theorem Sim.path (h : Sim S T C k R) (r : R x y i) (p : Path T y n w y') :
    ∃ x' l j, Path S x l w x' ∧ R x' y' j ∧ n + j ≤ l*k + i := by
  induction p generalizing x i with
  | nil => exact ⟨x, 0, i, .nil, r, by rw [Nat.zero_mul]; exact Nat.le_refl _⟩
  | cons t _ ih =>
    obtain ⟨b, f, a, head, rb, cost⟩ := h.turn r t
    obtain ⟨c, g, j, tail, rc, rest⟩ := ih rb
    refine ⟨c, f+g, j, head.join tail, rc, ?_⟩
    rw [Nat.add_mul]
    exact credit_chain cost rest

theorem Sim.returns (h : Sim S T C k R) (r : R x y i) (p : Returns T y w o) :
    ∃ u, Returns S x w u ∧ C u o := by
  obtain ⟨_, _, travel, final⟩ := p
  obtain ⟨_, _, _, first, rel, _⟩ := h.path r travel
  obtain ⟨u, ⟨b, l, last, done⟩, over⟩ := h.done rel final
  exact ⟨u, ⟨b, _, by simpa only [List.append_nil] using first.join last, done⟩, over⟩

theorem Sim.safe (h : Sim S T C k R) (r : R x y i) (a : Safe S x) : Safe T y := by
  intro n w z steps
  obtain ⟨_, _, _, p, q, _⟩ := h.path r steps
  exact h.live q (a _ _ _ p)

theorem Sim.stops (h : Sim S T C k R) (r : R x y i) (a : Stops S x) : Stops T y := by
  have later := stops_later a
  clear a
  induction later generalizing y i with
  | intro x _ ih =>
    suffices ∀ b j, j < b → ∀ z, R x z j → Stops T z from this k i (h.bound r) y r
    intro b
    induction b with
    | zero => intro j lt; exact False.elim (Nat.not_lt_zero _ lt)
    | succ b less =>
      intro j lt z pair
      apply Acc.intro
      rintro t ⟨_, step⟩
      obtain ⟨u, l, f, p, q, cost⟩ := h.turn pair step
      cases l with
      | zero =>
        rw [Nat.zero_mul] at cost
        rw [← p.zero.1] at q
        rw [Nat.add_comm, Nat.zero_add] at cost
        exact less f (Nat.lt_of_lt_of_le cost (Nat.le_of_lt_succ lt)) _ q
      | succ l => exact ih _ ⟨l, _, p⟩ q

def composite (R : Coupling X Y) (Q : Coupling Y Z) (m : Nat) : Coupling X Z :=
  fun x z a => ∃ y i j, R x y i ∧ Q y z j ∧ a = i*m+j

theorem Sim.compose (h : Sim S T C k R) (g : Sim T U D m Q)
    (post : ∀ a b c, C a b → D b c → F a c) :
    Sim S U F (k*m) (composite R Q m) := by
  constructor
  · rintro x z _ ⟨y, i, j, r, q, rfl⟩
    have b := Nat.mul_le_mul_right m (h.bound r)
    rw [Nat.succ_mul] at b
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (g.bound q) _) b
  · rintro x z _ e z' ⟨y, i, j, r, q, rfl⟩ step
    obtain ⟨y', n, v, p, q', a⟩ := g.turn q step
    obtain ⟨x', l, t, w, r', b⟩ := h.path r p
    refine ⟨x', l, t*m+v, w, ⟨y', t, v, r', q', rfl⟩, ?_⟩
    have bound := Nat.mul_le_mul_right m b
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at bound
    rw [Nat.add_comm (t*m), ← Nat.add_assoc, ← Nat.add_assoc]
    refine Nat.le_trans (Nat.add_le_add_right a _) ?_
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right bound _
  · rintro x z _ o ⟨y, i, j, r, q, rfl⟩ exit
    obtain ⟨v, t, e⟩ := g.done q exit
    obtain ⟨u, s, f⟩ := h.returns r t
    exact ⟨u, s, post u v o f e⟩
  · rintro x z _ ⟨y, i, j, r, q, rfl⟩ live
    exact g.live q (h.live r live)

theorem realizes_return (a : Stops S x) (live : Safe S x) : ∃ w o, Returns S x w o := by
  induction a with
  | intro s _ ih =>
    rcases live _ _ s .nil with ⟨o, exit⟩ | ⟨e, y, step⟩
    · exact ⟨[], o, s, 0, .nil, exit⟩
    · obtain ⟨w, o, z, n, p, f⟩ := ih y ⟨e, step⟩
        (fun _ _ _ p => live _ _ _ (.cons step p))
      exact ⟨event e ++ w, o, z, n+1, .cons step p, f⟩

/- A postfixed family is constructive. No selection of a stream of
   intermediate states is needed, even for an infinitely branching machine. -/
def Streams (S : System X E O) (x : X) (labels : Nat → E) :=
  ∃ P : Nat → X → Prop, P 0 x ∧ ∀ i y, P i y →
    ∃ z n, Path S y n [labels i] z ∧ P (i+1) z

theorem Sim.streams (h : Sim S T C k R) (r : R x y i) {labels : Nat → E}
    (p : Streams T y labels) : Streams S x labels := by
  obtain ⟨P, start, step⟩ := p
  refine ⟨fun n a => ∃ b j, R a b j ∧ P n b, ⟨y, i, r, start⟩, ?_⟩
  rintro n a ⟨b, j, q, now⟩
  obtain ⟨b', _, path, next⟩ := step n _ now
  obtain ⟨a', l, t, w, rel, _⟩ := h.path q path
  exact ⟨a', l, w, b', t, rel, next⟩

def Diverges (S : System X E O) (x : X) :=
  ∃ P : X → Prop, P x ∧ ∀ y, P y → ∃ z n, Path S y (n+1) [] z ∧ P z

theorem long_silent {P : X → Prop}
    (step : ∀ y, P y → ∃ z n, Path S y (n+1) [] z ∧ P z) (start : P x) (k : Nat) :
    ∃ y n, Path S x n [] y ∧ P y ∧ k ≤ n := by
  induction k generalizing x with
  | zero => exact ⟨x, 0, .nil, start, Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨y, n, p, q⟩ := step x start
    obtain ⟨z, l, w, next, b⟩ := ih q
    refine ⟨z, n+1+l, p.join w, next, ?_⟩
    rw [Nat.succ_add]
    exact Nat.succ_le_succ (Nat.le_trans b (Nat.le_add_left _ _))

theorem Sim.diverges (h : Sim S T C k R) (r : R x y i) (d : Diverges T y) : Diverges S x := by
  obtain ⟨P, start, step⟩ := d
  refine ⟨fun a => ∃ b j, R a b j ∧ P b, ⟨y, i, r, start⟩, ?_⟩
  rintro a ⟨b, j, q, now⟩
  obtain ⟨b', n, path, next, long⟩ := long_silent step now k
  obtain ⟨a', l, t, w, rel, cost⟩ := h.path q path
  cases l with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add] at cost
    exact False.elim (Nat.not_le_of_lt (h.bound q)
      (Nat.le_trans long (Nat.le_trans (Nat.le_add_right n t) cost)))
  | succ l => exact ⟨a', l, w, b', t, rel, next⟩

theorem Sim.silent_after (h : Sim S T C k R) (r : R x y i)
    (p : Path T y n w y') (d : Diverges T y') :
    ∃ x' l, Path S x l w x' ∧ Diverges S x' := by
  obtain ⟨v, l, _, path, q, _⟩ := h.path r p
  exact ⟨v, l, path, h.diverges q d⟩

def Pass (S : System X E O) (T : System Y E O) (C : O → O → Prop) (k : Nat) (x : X) (y : Y) :=
  ∃ R i, Sim S T C k R ∧ R x y i

theorem Pass.trans (h : Pass S T C k x y) (g : Pass T U D m y z)
    (post : ∀ a b c, C a b → D b c → F a c) :
    Pass S U F (k*m) x z := by
  obtain ⟨R, i, u, r⟩ := h
  obtain ⟨Q, j, v, q⟩ := g
  exact ⟨_, i*m+j, u.compose v post, y, i, j, r, q, rfl⟩

structure Behavior (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (x : X) (y : Y) : Prop where
  returns : ∀ w v, Returns T y w v → ∃ u, Returns S x w u ∧ C u v
  avoidsStuck : Safe S x → Safe T y
  halts : Stops S x → Stops T y
  silent : ∀ n w y', Path T y n w y' → Diverges T y' → ∃ x' l, Path S x l w x' ∧ Diverges S x'
  infinite : ∀ a, Streams T y a → Streams S x a

theorem Pass.behavior (h : Pass S T C k x y) : Behavior S T C x y := by
  obtain ⟨_, _, sim, r⟩ := h
  exact ⟨fun _ _ => sim.returns r, sim.safe r, sim.stops r, fun _ _ _ => sim.silent_after r,
    fun _ => sim.streams r⟩

theorem Pass.total (h : Pass S T C k x y) (a : Safe S x) (b : Stops S x) :
    ∃ w u v, Returns S x w u ∧ Returns T y w v ∧ C u v := by
  obtain ⟨w, v, p⟩ := realizes_return (h.behavior.halts b) (h.behavior.avoidsStuck a)
  obtain ⟨u, q, over⟩ := h.behavior.returns w v p
  exact ⟨w, u, v, q, p, over⟩

end OathKernel
