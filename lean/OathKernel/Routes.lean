import OathKernel.Tree

/- A small data fragment for the satisfaction construction. A path is
   followed in a tree of annotations. At a leaf the cursor stays put.
   The interpreter for finite expressions in this fragment itself uses
   only two nested tree folds. -/
namespace OathKernel

set_option backward.match.sparseCases false
open Tree

def key : Nat → Tree
  | 0 => .nil
  | n+1 => .fork (key n) .nil

def turnAt (d t : Tree) := t.left.left.select t (d.select t.right.left t.right.right)

def walkStep (r : Tree) := turnAt r.left.left r.right.right

def walk (u p : Tree) := Tree.fold u walkStep p

theorem walk_nil (u : Tree) : walk u .nil = u := rfl

theorem walk_step (u d p : Tree) : walk u (.fork d p) = turnAt d (walk u p) := rfl

theorem walk_append (u p q : Tree) : ∃ t, walk u t = walk (walk u p) q := by
  induction q with
  | nil => exact ⟨p, rfl⟩
  | fork d q _ ih =>
    obtain ⟨t, h⟩ := ih
    refine ⟨.fork d t, ?_⟩
    rw [walk_step, walk_step, h]

def routeStep (x r : Tree) :=
  let op := r.left.left
  let sub := r.right.right
  let a := sub.right.left
  let b := sub.right.right
  let out := op.select x <| op.left.select sub.left.left <|
    op.left.left.select sub.left.right <| op.left.left.left.select (.fork a b) (walk a b)
  Tree.fork out (.fork r.right.left.left sub.left)

def route (c x : Tree) := (Tree.fold .nil (routeStep x) c).left

/- An address calculation is a closed unary expression. There are no
   tests on truth values and no iteration other than following paths. -/
def Routed (f : Tree → Tree) := ∃ c, ∀ x, route c x = f x

variable {f g : Tree → Tree}

theorem Routed.input : Routed (fun x => x) := ⟨.fork .nil .nil, fun _ => rfl⟩

theorem Routed.nil : Routed (fun _ => .nil) := ⟨.nil, fun _ => rfl⟩

theorem Routed.left (p : Routed f) : Routed (fun x => (f x).left) := by
  obtain ⟨c, h⟩ := p
  refine ⟨.fork (key 1) c, fun x => ?_⟩
  change (route c x).left = _
  rw [h]

theorem Routed.right (p : Routed f) : Routed (fun x => (f x).right) := by
  obtain ⟨c, h⟩ := p
  exact ⟨.fork (key 2) c, fun x => congrArg Tree.right (h x)⟩

theorem Routed.pair (p : Routed f) (q : Routed g) : Routed (fun x => .fork (f x) (g x)) := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  refine ⟨.fork (key 3) (.fork a b), fun x => ?_⟩
  change Tree.fork (route a x) (route b x) = _
  rw [ha, hb]

theorem Routed.walk (p : Routed f) (q : Routed g) : Routed (fun x => OathKernel.walk (f x) (g x)) := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  refine ⟨.fork (key 4) (.fork a b), fun x => ?_⟩
  change OathKernel.walk (route a x) (route b x) = _
  rw [ha, hb]

theorem Routed.constant (c : Tree) : Routed (fun _ => c) := by
  induction c with
  | nil => exact .nil
  | fork _ _ p q => exact p.pair q

end OathKernel
