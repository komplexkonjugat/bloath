import OathKernel.Slices

/- Reproduce the local equations inside the classified language. Neither
   the universal path test nor the address evaluator is a logical oracle. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

theorem Graph.walk {f g : Tree → Tree} (v : Graph f) (p : Graph g) :
    Graph (fun x => OathKernel.walk (f x) (g x)) := by
  have d := Graph.input.left.left.left
  have t := Graph.input.left.right.right
  exact p.fold v (t.left.left.select t (d.select t.right.left t.right.right))

theorem Graph.route {f g : Tree → Tree} (code : Graph f) (arg : Graph g) :
    Graph (fun x => OathKernel.route (f x) (g x)) := by
  have r := Graph.input.left
  have op := r.left.left
  have sub := r.right.right
  have a := sub.right.left
  have d := sub.right.right
  have out := op.select (Graph.snd.thenDo arg) (op.left.select sub.left.left
    (op.left.left.select sub.left.right (op.left.left.left.select (a.pair d) (a.walk d))))
  exact (code.fold .nil (out.pair (r.right.left.left.pair sub.left))).left

theorem Graph.constant (a : Tree) : Graph (fun _ => a) := by
  induction a with
  | nil => exact .nil
  | fork _ _ u w => exact u.pair w

theorem Routed.graph {f : Tree → Tree} (v : Routed f) : Graph f := by
  obtain ⟨a, e⟩ := v
  rw [← funext e]
  exact (Graph.constant a).route .input

variable {A : Type} {s : A → Scope} {b : Bool} {n : Nat}
  {p h r : A → Predicate} {f g : Tree → Tree}

def Readable (s : A → Scope) (r : A → Predicate) :=
  (∀ z x, ¬r z x) ∨ ∃ f, Graph f ∧ ∀ z x, r z x ↔ (s z).current (f x)

theorem Readable.zero : Readable s (fun _ => zeroPred) := .inl (fun _ _ => id)
theorem Readable.current : Readable s (fun z => (s z).current) :=
  .inr ⟨_, .input, fun _ _ => .rfl⟩

theorem Readable.test (a : Readable s r) (u : Routed f) :
    Slice b n s (fun z x => r z (f x)) := by
  rcases a with h | ⟨g,v,e⟩
  · exact Slice.bot.congr (fun z x => ⟨False.elim,h _ _⟩)
  exact ((Slice.read.through v).pull u).congr (fun z x => (e z _).symm)

theorem Readable.child (a : Readable s r) (b : Bool) :
    Readable (deepScope b s) (fun z => r z.old) := by
  rcases a with h | ⟨g,v,e⟩
  · exact .inl (fun z => h z.old)
  refine .inr ⟨_, (Graph.constant (key 1)).pair v, fun z x => ?_⟩
  rw [deepScope, enter_current]
  exact (e z.old x).trans (z.ext _).symm

theorem Readable.new : Readable (deepScope b s) (fun z => first z.full) := by
  refine .inr ⟨_, Graph.nil.pair .input, fun z x => ?_⟩
  rw [deepScope, enter_current]; rfl

theorem Readable.first (a : Readable s r) : Readable s (fun z => OathKernel.first (r z)) := by
  rcases a with h | ⟨g,v,e⟩
  · exact .inl (fun z x => h z _)
  exact .inr ⟨_, (Graph.nil.pair .input).thenDo v, fun z x => e z _⟩

theorem Readable.rest (a : Readable s r) : Readable s (fun z => OathKernel.rest (r z)) := by
  rcases a with h | ⟨g,v,e⟩
  · exact .inl (fun z x => h z _)
  exact .inr ⟨_, ((Graph.constant (key 1)).pair .input).thenDo v, fun z x => e z _⟩

theorem Readable.parent (a : Readable s r) (d : Bool) :
    Readable s (fun z => OathKernel.parent d (r z)) := by
  cases d
  · exact .zero
  exact a

theorem Readable.extension (a : Readable s p) (u : Readable s r) :
    Slice b n s (fun z _ => Extends (p z) (r z)) :=
  ((u.rest.test Routed.input.left).iff (a.test Routed.input.left)).all

theorem Readable.leaves (a : Readable s p) (u : Readable s r) :
    Slice b n s (fun z _ => ∀ op x, query (r z) (.fork op .nil) x ↔ leafCase (p z) op x) := by
  have op := Routed.input.right.left
  have x := Routed.input.left
  have tag (i : Nat) : Slice b n s (fun _ y => y.right.left = key i) :=
    .eq op (.constant _)
  exact ((u.test ((op.pair .nil).pair x)).iff (((tag 0).and (.eq x.left x.right)).or
    ((tag 1).and (a.test x)))).all.all

theorem Readable.internal {l : A → Tree → Predicate}
    (o : Readable s h) (u : Readable s r)
    (lo : Slice b n s (fun z y => l z y.left y.right)) :
    Slice b n s (fun z _ => ∀ a d op x, query (r z) (.fork op (.fork a d)) x ↔
      combine op a (query (r z) a) (query (r z) d) (l z a) (query (h z) a) x) := by
  have a := Routed.input.right.right.right.left
  have d := Routed.input.right.right.left
  have op := Routed.input.right.left
  have x := Routed.input.left
  have test (i : Nat) : Slice b n s (fun _ y => y.right.left = key i) :=
    .eq op (.constant _)
  have lhs : Slice b n s (fun z y => query (r z) y.right.right.right.left y.left) :=
    u.test (a.pair x)
  have rhs : Slice b n s (fun z y => query (r z) y.right.right.left y.left) :=
    u.test (d.pair x)
  have quantify : Slice b n s (fun z y => query (r z) y.right.right.right.right.left
      (.fork y.left y.right.left)) :=
    u.test (Routed.input.right.right.right.right.left.pair (x.pair op))
  have addr : Slice b n s (fun z y => query (r z) y.right.right.left
      (route y.right.right.right.left y.left)) :=
    (u.test .input).through (d.graph.pair (a.graph.route x.graph))
  have pull := (test 5).and addr
  have lower := (test 6).and (lo.pull (a.pair x))
  have up := (test 7).and (o.test (a.pair x))
  have res := ((test 0).and (lhs.and rhs)).or (((test 1).and (lhs.or rhs)).or
    (((test 2).and (lhs.imp rhs)).or (((test 3).and quantify.all).or
      (((test 4).and quantify.ex).or (pull.or lower)))))
  exact ((u.test ((op.pair (a.pair d)).pair x)).iff (res.or up)).all.all.all.all

theorem Readable.laws {l : A → Tree → Predicate}
    (a : Readable s p) (o : Readable s h) (u : Readable s r)
    (lo : Slice b n s (fun z y => l z y.left y.right)) :
    Slice b n s (fun z _ => Laws (p z) (h z) (r z) (l z)) := by
  exact ((u.test .nil).imp .bot).and (((u.test (Routed.nil.pair Routed.input.left)).imp
    .bot).all.and ((a.leaves u).and (o.internal u lo)))

end OathKernel
