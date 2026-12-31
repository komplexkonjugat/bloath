import OathKernel.Classifier
import OathKernel.Trace

/- The comparison language admits every data operation, even an
   arbitrarily nested fold, without consuming any predicate depth. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def Graph (f : Tree → Tree) :=
  ∀ n, Describes n (fun _ x => x.right = f x.left)

variable {f g a b c : Tree → Tree} {n : Nat}

theorem Graph.on (h : Graph f) (p : Routed a) (q : Routed b) :
    Describes n (fun _ x => b x = f (a x)) := (h n).pull (p.pair q)

theorem Graph.input : Graph (fun x => x) := fun _ => .eq Routed.input.right Routed.input.left
theorem Graph.nil : Graph (fun _ => .nil) := fun _ => .eq Routed.input.right .nil
theorem Graph.fst : Graph Tree.left := fun _ => .eq Routed.input.right Routed.input.left.left
theorem Graph.snd : Graph Tree.right := fun _ => .eq Routed.input.right Routed.input.left.right

theorem Graph.thenDo (p : Graph f) (q : Graph g) : Graph (fun x => g (f x)) := by
  intro n
  have w : Describes n (fun _ x => x.left = f x.right.left ∧ x.right.right = g x.left) :=
    (p.on Routed.input.right.left Routed.input.left).and (q.on Routed.input.left Routed.input.right.right)
  exact w.ex.congr (by simp [Tree.left, Tree.right])

theorem Graph.left (p : Graph f) : Graph (fun x => (f x).left) := p.thenDo .fst
theorem Graph.right (p : Graph f) : Graph (fun x => (f x).right) := p.thenDo .snd

theorem Graph.pair (p : Graph f) (q : Graph g) : Graph (fun x => .fork (f x) (g x)) := by
  intro n
  have nz : Describes n (fun _ x => x.right ≠ .nil) :=
    (Describes.eq Routed.input.right .nil).imp .bot
  apply (nz.and ((p.on Routed.input.left Routed.input.right.left).and
    (q.on Routed.input.left Routed.input.right.right))).congr
  intro _ x
  cases e : x.right <;> simp [Tree.left, Tree.right]

theorem Graph.select (p : Graph f) (yes : Graph a) (no : Graph b) :
    Graph (fun x => (f x).select (a x) (b x)) := by
  intro n
  have zero : Describes n (fun _ x => Tree.nil = f x.left) := p.on Routed.input.left .nil
  apply ((zero.and (yes n)).or ((zero.imp .bot).and (no n))).congr
  intro _ x
  cases e : f x.left <;> simp [e, Tree.select]

theorem near_graph (z : Graph f) (s : Graph g) (src : Routed a) (cursor : Routed b) :
    Describes n (fun _ x => Near (f (a x)) (fun w => g (.fork w (a x))) (b x)) := by
  have l := cursor.right.left
  have r := cursor.right.right
  have root := cursor.left.left
  have ans := cursor.left.right
  have val := l.left.right.pair r.left.right
  exact ((Describes.eq root .nil).and (z.on src ans)).or
    ((Describes.eq root (l.left.left.pair r.left.left)).and
      (s.on ((root.pair val).pair src) ans))

theorem Graph.fold (input : Graph a) (z : Graph f) (s : Graph g) :
    Graph (fun x => Tree.fold (f x) (fun w => g (.fork w x)) (a x)) := by
  intro n
  have root : Describes n (fun _ x => rootOf x.left = a x.right.left) :=
    input.on Routed.input.right.left Routed.input.left.left.left
  have ans : Describes n (fun _ x => answerOf x.left = x.right.right) :=
    .eq Routed.input.left.left.right Routed.input.right.right
  have all : Describes n (fun _ x => Everywhere (f x.right.left)
      (fun w => g (.fork w x.right.left)) x.left) :=
    (near_graph z s Routed.input.right.right.left (Routed.input.right.left.walk Routed.input.left)).all
  exact (root.and (ans.and all)).ex.congr (fun _ x =>
    fold_graph (z := f x.left) (s := fun w => g (.fork w x.left)) (a x.left) x.right)

theorem Graph.same (p : Graph f) (q : Graph g) : Describes n (fun _ x => f x = g x) := by
  have d : Describes n (fun _ x => x.left = f x.right ∧ x.left = g x.right) :=
    (p.on Routed.input.right Routed.input.left).and (q.on Routed.input.right Routed.input.left)
  exact d.ex.congr (by simp [Tree.left, Tree.right])

theorem Graph.test {P : Predicate → Predicate} (p : Graph f) (q : Describes n P) :
    Describes n (fun r x => P r (f x)) := by
  have d : Describes n (fun r x => x.left = f x.right ∧ P r x.left) :=
    (p.on Routed.input.right Routed.input.left).and (q.pull Routed.input.left)
  exact d.ex.congr (by simp [Tree.left, Tree.right])

end OathKernel
