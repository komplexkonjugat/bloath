import Init

/- A data value has exactly two forms. Logical truth lives in Prop.
   The environment for relation parameters is universally quantified. -/
namespace OathKernel

set_option backward.match.sparseCases false

inductive Tree where
  | nil
  | fork (l r : Tree)
  deriving DecidableEq

def Tree.left : Tree → Tree
  | .nil => .nil
  | .fork l _ => l

def Tree.right : Tree → Tree
  | .nil => .nil
  | .fork _ r => r

def Tree.select (x yes no : Tree) : Tree :=
  match x with
  | .nil => yes
  | .fork _ _ => no

def Tree.fold (z : Tree) (s : Tree → Tree) : Tree → Tree
  | .nil => z
  | .fork l r => s (.fork (.fork l r) (.fork (fold z s l) (fold z s r)))

abbrev Predicate := Tree → Prop
abbrev Relations := Nat → Tree → Prop
abbrev Env := (Nat → Tree) × Relations
abbrev Den := Nat → Env → Tree × Prop

def plain (f : Nat → Tree) : Env := (f, fun _ _ => False)

def updateVar {α : Type} (f : Nat → α) (x : Nat) (d : α) : Nat → α :=
  fun y => if y = x then d else f y

def set (ρ : Env) (x : Nat) (d : Tree) : Env := (updateVar ρ.1 x d, ρ.2)
def bindRel (ρ : Env) (x : Nat) (r : Predicate) : Env := (ρ.1, updateVar ρ.2 x r)

theorem update_same {α : Type} (f : Nat → α) (i : Nat) : updateVar f i (f i) = f := by
  funext j
  by_cases h : j = i <;> simp [updateVar, h]

theorem update_twice {α : Type} (f : Nat → α) (i : Nat) (x y : α) :
    updateVar (updateVar f i x) i y = updateVar f i y := by
  funext j
  by_cases h : j = i <;> simp [updateVar, h]

theorem update_switch {α : Type} (f : Nat → α) {i j : Nat} (h : i ≠ j) (x y : α) :
    updateVar (updateVar f i x) j y = updateVar (updateVar f j y) i x := by
  funext k
  by_cases hi : k = i
  · simp [updateVar, hi, h]
  · simp [updateVar, hi]

theorem set_same (ρ : Env) (i : Nat) : set ρ i (ρ.1 i) = ρ := by
  rw [set, update_same]

theorem shadow (ρ : Env) (i : Nat) (x y : Tree) : set (set ρ i x) i y = set ρ i y := by
  simp only [set, update_twice]

theorem commute (ρ : Env) {i j : Nat} (h : i ≠ j) (x y : Tree) :
    set (set ρ i x) j y = set (set ρ j y) i x := by
  simp only [set, update_switch _ h]

theorem rel_same (ρ : Env) (i : Nat) : bindRel ρ i (ρ.2 i) = ρ := by
  rw [bindRel, update_same]

theorem rel_commute (ρ : Env) (i j : Nat) (x : Tree) (r : Predicate) :
    bindRel (set ρ i x) j r = set (bindRel ρ j r) i x := rfl


end OathKernel
