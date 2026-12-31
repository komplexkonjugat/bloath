import OathKernel.Paths
import OathKernel.Interfaces
import OathKernel.Jump

/- A first-order game may use the external predicate and all tree
   operations. The game positions, questions and replies are data.
   One existential relation suffices for the simulation assertion. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

abbrev Game := Board Tree Tree
abbrev Games := Predicate → Game
def triple (x a y : Tree) := Tree.fork x (.fork a y)
def boardCode (r : Games) : Operator := fun p t => r p t.left t.right.left t.right.right
def FirstOrderBoard (r : Games) := Describes 0 (boardCode r)
def solvesGame (r : Games) : Operator := fun p => Win (r p)

variable {r : Games} {F : Operator} {f g h : Tree → Tree} {n : Nat}

theorem Routed.triple (x : Routed f) (y : Routed g) (z : Routed h) :
    Routed (fun t => OathKernel.triple (f t) (g t) (h t)) := x.pair (y.pair z)

theorem Describes.iff (a : Describes n F) {G : Operator} (b : Describes n G) :
    Describes n (fun p y => F p y ↔ G p y) :=
  ((a.imp b).and (b.imp a)).congr (by intro p y; exact iff_iff_implies_and_implies.symm)

theorem FirstOrderBoard.atTerms (a : FirstOrderBoard r)
    (x : Routed f) (y : Routed g) (z : Routed h) :
    Describes 0 (fun p t => r p (f t) (g t) (h t)) :=
  Describes.pull a (x.triple y z)

theorem game_depth (a : FirstOrderBoard r) : Describes 1 (solvesGame r) := by
  have cur : Readable baseScope (fun p => p) := .current
  let u := deepScope false baseScope
  have own : Readable u (fun z => first z.full) := .new
  have step : Slice false 0 u (fun z t =>
      r z.old t.right.right.left t.right.left t.left) :=
    ((cur.child false).replace a (Nat.le_refl 0)).pull
      (Routed.input.right.right.left.triple Routed.input.right.left Routed.input.left)
  have inv : Slice false 0 u (fun z _ => ∀ x, first z.full x →
      ∀ a, ∃ y, r z.old x a y ∧ first z.full y) :=
    ((own.test Routed.input.left).imp (step.and (own.test Routed.input.left)).ex.all).all
  apply (base_slice ..).mp
  have v := Slice.bind (P := fun p R t =>
    (∀ x, R x → ∀ b, ∃ y, r p x b y ∧ R y) ∧ R t) (inv.and (own.test .input))
  apply v.congr
  intro p t
  exact ⟨fun ⟨_,u,y⟩ => win_by u y,fun h => ⟨_,fun _ e => win_step.mp e,h⟩⟩

theorem game_native (a : FirstOrderBoard r) (g : Graph f) :
    Native true 1 1 (fun p t => Answers (enumeratedSystem (r p) trees trees) (entryPoint (f t))) :=
  stack_registers ((g.test (game_depth a)).congr (fun _ _ => (binary_universal ..).2.symm)).height
    (by decide)

def hasTask (h d : Tree) : Bool :=
  match h with
  | .nil => false
  | .fork e t => decide (e = d) || hasTask t d

def singletonTask (d : Tree) := Tree.fork d .nil

theorem task_cons (d h e : Tree) :
    hasTask (.fork d h) e = true ↔ d = e ∨ hasTask h e = true := by
  rw [hasTask,Bool.or_eq_true,decide_eq_true_eq]

theorem task_single (d e : Tree) : hasTask (singletonTask d) e = true ↔ d = e := by
  rw [singletonTask,task_cons,hasTask,Bool.false_eq_true,or_false]

/- The list of tasks is finite. An address moves to the right once
   per right edge. Its depth is arbitrary but the source is unchanged. -/
def atTail (h t : Tree) := Tree.fold h (fun u => u.right.right.right) t

theorem tail_step (h a b : Tree) : atTail h (.fork a b) = (atTail h b).right := rfl

theorem next_tail (h a t : Tree) :
    (atTail (.fork a h) t).right = atTail h t := by
  induction t with
  | nil => rfl
  | fork x y _ ih => rw [tail_step,tail_step,ih]

theorem address_task (h d : Tree) : hasTask h d = true ↔
    ∃ t, atTail h t ≠ .nil ∧ (atTail h t).left = d := by
  induction h with
  | nil =>
    have t (u : Tree) : atTail .nil u = .nil := by
      induction u with
      | nil => rfl
      | fork a b _ ih => rw [tail_step,ih]; rfl
    simp only [hasTask,t,ne_eq,not_true_eq_false,false_and,exists_false,Bool.false_eq_true]
  | fork a h _ ih =>
    rw [task_cons,ih]
    constructor
    · rintro (rfl|⟨t,u,v⟩)
      · exact ⟨.nil,(by intro e; cases e),rfl⟩
      exact ⟨.fork .nil t,by rw [tail_step,next_tail]; exact ⟨u,v⟩⟩
    rintro ⟨_|⟨_,t⟩,u,v⟩
    · exact .inl v
    rw [tail_step,next_tail] at u v
    exact .inr ⟨_,u,v⟩

theorem Graph.atTail (a : Graph f) (b : Graph g) :
    Graph (fun t => OathKernel.atTail (f t) (g t)) :=
  b.fold a Graph.input.left.right.right.right

theorem task_code (a : Routed f) (b : Routed g) :
    Describes 0 (fun _ t => hasTask (f t) (g t) = true) := by
  have tail := (Routed.input.right.graph.thenDo a.graph).atTail Graph.input.left
  have e := (Graph.nil.same tail).imp (Describes.bot (n := 0))
  have t := tail.left.same (n := 0) (Routed.input.right.graph.thenDo b.graph)
  apply (e.and t).ex.congr
  intro _ y
  rw [address_task]
  exact ⟨fun ⟨z,h,j⟩ => ⟨z,Ne.symm h,j⟩,fun ⟨z,h,j⟩ => ⟨z,Ne.symm h,j⟩⟩

end OathKernel
