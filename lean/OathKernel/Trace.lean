import OathKernel.Routes

/- A first-order graph for a fold. The trace stores an input and a
   proposed answer at each vertex. One data quantifier over routes
   suffices to inspect every vertex. -/
namespace OathKernel

set_option backward.match.sparseCases false
open Tree

def rootOf (t : Tree) := t.left.left
def answerOf (t : Tree) := t.left.right

def annotate (z : Tree) (s : Tree → Tree) : Tree → Tree
  | .nil => .fork (.fork .nil z) .nil
  | .fork a b => .fork (.fork (.fork a b) (Tree.fold z s (.fork a b)))
    (.fork (annotate z s a) (annotate z s b))

def Near (z : Tree) (s : Tree → Tree) (t : Tree) :=
  let l := t.right.left
  let r := t.right.right
  (rootOf t = .nil ∧ answerOf t = z) ∨
  (rootOf t = .fork (rootOf l) (rootOf r) ∧
   answerOf t = s (.fork (rootOf t) (.fork (answerOf l) (answerOf r))))

def Everywhere (z : Tree) (s : Tree → Tree) (t : Tree) :=
  ∀ p, Near z s (walk t p)

variable {z t u : Tree} {s : Tree → Tree}

theorem root_annotate (x : Tree) : rootOf (annotate z s x) = x := by cases x <;> rfl

theorem answer_annotate (x : Tree) : answerOf (annotate z s x) = Tree.fold z s x := by
  cases x <;> rfl

theorem near_annotate (x : Tree) : Near z s (annotate z s x) := by
  cases x with
  | nil => exact .inl ⟨rfl, rfl⟩
  | fork a b =>
    right
    change Tree.fork a b = .fork (rootOf (annotate z s a)) (rootOf (annotate z s b)) ∧
      Tree.fold z s (.fork a b) = s (.fork (.fork a b)
        (.fork (answerOf (annotate z s a)) (answerOf (annotate z s b))))
    rw [root_annotate, root_annotate, answer_annotate, answer_annotate]
    exact ⟨rfl, rfl⟩

theorem all_annotate (x : Tree) : Everywhere z s (annotate z s x) := by
  intro p
  suffices existsTrace : ∃ y, walk (annotate z s x) p = annotate z s y by
    obtain ⟨y, eq⟩ := existsTrace
    rw [eq]
    exact near_annotate y
  induction p with
  | nil => exact ⟨x, rfl⟩
  | fork d p _ ih =>
    obtain ⟨y, eq⟩ := ih
    rw [walk_step, eq]
    cases y with
    | nil => exact ⟨.nil, rfl⟩
    | fork a b =>
      cases d with
      | nil => exact ⟨a, rfl⟩
      | fork => exact ⟨b, rfl⟩

theorem Everywhere.atPath (h : Everywhere z s t) (p : Tree) :
    Everywhere z s (walk t p) := by
  intro q
  obtain ⟨a, eq⟩ := walk_append t p q
  rw [← eq]
  exact h a

theorem Everywhere.value (h : Everywhere z s t) (e : rootOf t = u) :
    answerOf t = Tree.fold z s u := by
  induction u generalizing t with
  | nil =>
    have a : Near z s t := h .nil
    rcases a with b | ⟨b, _⟩
    · exact b.2
    rw [e] at b
    contradiction
  | fork l r hl hr =>
    have a : Near z s t := h .nil
    rcases a with ⟨b,_⟩ | ⟨b, res⟩
    · rw [e] at b; contradiction
    rw [e] at b
    obtain ⟨leftEq, rightEq⟩ := Tree.fork.inj b
    have atLeft : walk t (.fork .nil .nil) = t.right.left := by
      rw [walk_step, walk_nil, turnAt, show t.left.left = .fork l r from e]
      rfl
    have atRight : walk t (.fork (key 1) .nil) = t.right.right := by
      rw [walk_step, walk_nil, turnAt, show t.left.left = .fork l r from e]
      rfl
    have lGood := h.atPath (.fork .nil .nil)
    have rGood := h.atPath (.fork (key 1) .nil)
    rw [atLeft] at lGood
    rw [atRight] at rGood
    rw [res, e, hl lGood leftEq.symm, hr rGood rightEq.symm]
    rfl

theorem fold_graph (a b : Tree) :
    (∃ t, rootOf t = a ∧ answerOf t = b ∧ Everywhere z s t) ↔ b = Tree.fold z s a := by
  constructor
  · rintro ⟨_, root, rfl, h⟩
    exact h.value root
  · rintro rfl
    exact ⟨_, root_annotate _, answer_annotate _, all_annotate _⟩

end OathKernel
