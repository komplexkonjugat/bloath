import OathKernel.Graphs

/- A single predicate stores the whole current interpretation. A new
   predicate can be put in front of this one without copying a formula.
   The proof works with any finite collection of data and predicate names. -/
namespace OathKernel

set_option backward.match.sparseCases false
open Tree

def DataMap (a : Predicate → Tree → Tree) :=
  ∃ f, Graph f ∧ ∀ p x, a p x = f x

def Address (a : Predicate → Tree → Predicate) :=
  ∃ f, Routed f ∧ ∀ p x y, a p x y ↔ p (f y)

structure Coordinates where
  service : Predicate → Relations
  env : Predicate → Tree → Env
  external : ∀ k, Address (fun p _ => service p k)
  data : ∀ k, DataMap (fun p x => (env p x).1 k)
  bound : ∀ k, Address (fun p x => (env p x).2 k)

def initial : Coordinates where
  service := fun p _ => p
  env := fun p x => (fun _ => x, fun _ => p)
  external := fun _ => ⟨_, .input, fun _ _ _ => .rfl⟩
  data := fun _ => ⟨_, .input, fun _ _ => rfl⟩
  bound := fun _ => ⟨_, .input, fun _ _ _ => .rfl⟩

def Coordinates.push (c : Coordinates) (i : Nat) : Coordinates where
  service := c.service
  env := fun p x => set (c.env p x.right) i x.left
  external := c.external
  data := by
    intro k
    by_cases h : k = i
    · refine ⟨_, .fst, fun p x => ?_⟩
      simp [set, updateVar, h]
    obtain ⟨f, g, e⟩ := c.data k
    refine ⟨_, Graph.snd.thenDo g, fun p x => ?_⟩
    simp only [set, updateVar, ite_eq_right h, e]
  bound := by
    intro k
    obtain ⟨f, g, e⟩ := c.bound k
    exact ⟨f, g, fun p x y => e p x.right y⟩

theorem Address.deeper {a : Predicate → Tree → Predicate} (h : Address a) :
    Address (fun p x => a (rest p) x) := by
  obtain ⟨f, g, e⟩ := h
  exact ⟨_, (Routed.constant (key 1)).pair g, fun p x y => e (rest p) x y⟩

def Coordinates.enter (c : Coordinates) (i : Nat) : Coordinates where
  service := fun p => c.service (rest p)
  env := fun p x => bindRel (c.env (rest p) x) i (first p)
  external := fun k => (c.external k).deeper
  data := by
    intro k
    obtain ⟨f, g, e⟩ := c.data k
    exact ⟨f, g, fun p x => e (rest p) x⟩
  bound := by
    intro k
    by_cases h : k = i
    · refine ⟨_, Routed.nil.pair .input, fun p x y => ?_⟩
      simp [bindRel, updateVar, h, first]
    obtain ⟨f, g, e⟩ := (c.bound k).deeper
    refine ⟨f, g, fun p x y => ?_⟩
    simp only [bindRel, updateVar, ite_eq_right h, e]

variable {f g a : Predicate → Tree → Tree} {n : Nat}

theorem DataMap.nil : DataMap (fun _ _ => .nil) := ⟨_, .nil, fun _ _ => rfl⟩

theorem DataMap.left (p : DataMap f) : DataMap (fun r x => (f r x).left) := by
  obtain ⟨_, g, e⟩ := p
  exact ⟨_, g.left, fun r x => congrArg Tree.left (e r x)⟩

theorem DataMap.right (p : DataMap f) : DataMap (fun r x => (f r x).right) := by
  obtain ⟨_, g, e⟩ := p
  exact ⟨_, g.right, fun r x => congrArg Tree.right (e r x)⟩

theorem DataMap.pair (p : DataMap f) (q : DataMap g) :
    DataMap (fun r x => .fork (f r x) (g r x)) := by
  obtain ⟨_, u, e⟩ := p
  obtain ⟨_, v, d⟩ := q
  exact ⟨_, u.pair v, fun r x => by simp only [e, d]⟩

theorem DataMap.select (p : DataMap f) (q : DataMap g) (w : DataMap a) :
    DataMap (fun r x => (f r x).select (g r x) (a r x)) := by
  obtain ⟨_, u, e⟩ := p
  obtain ⟨_, v, d⟩ := q
  obtain ⟨_, s, b⟩ := w
  exact ⟨_, u.select v s, fun r x => by simp only [e, d, b]⟩

theorem DataMap.fold (p : DataMap f) (q : DataMap g) (w : DataMap a) :
    DataMap (fun r x => Tree.fold (g r x) (fun u => a r (.fork u x)) (f r x)) := by
  obtain ⟨_, u, e⟩ := p
  obtain ⟨_, v, d⟩ := q
  obtain ⟨_, s, b⟩ := w
  exact ⟨_, u.fold v s, fun r x => by simp only [e, d, b]⟩

theorem DataMap.eq (p : DataMap f) (q : DataMap g) :
    Describes n (fun r x => f r x = g r x) := by
  obtain ⟨_, u, e⟩ := p
  obtain ⟨_, v, d⟩ := q
  exact (u.same v).congr (fun _ _ => by rw [e,d])

theorem DataMap.test {P : Predicate → Tree → Predicate} (p : DataMap f) (q : Address P) :
    Describes n (fun r x => P r x (f r x)) := by
  obtain ⟨_, u, e⟩ := p
  obtain ⟨_, v, d⟩ := q
  exact (u.test (Describes.read.pull v)).congr (fun _ _ => by rw [d, e])

theorem enters (c : Coordinates) (i : Nat) (F : Relations → Env → Prop)
    (p : Describes n (fun r x => F ((c.enter i).service r) ((c.enter i).env r x))) :
    Describes (n+1) (fun r x => ∃ q, F (c.service r) (bindRel (c.env r x) i q)) := by
  apply p.change.congr
  intro r x
  constructor
  · rintro ⟨q, he, h⟩
    change F (c.service (rest q)) (bindRel (c.env (rest q) x) i (first q)) at h
    rw [extends_eq he] at h
    exact ⟨_, h⟩
  · rintro ⟨q, h⟩
    exact ⟨packPred q r, fun _ => .rfl, h⟩

end OathKernel
