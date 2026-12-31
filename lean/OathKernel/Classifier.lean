import OathKernel.Routes

/- The depth counter pays only for a change of predicate interpretation.
   It never pays for a data quantifier, a logical connective or a path.
   All input trees, including malformed descriptions, have a meaning. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def first (p : Predicate) : Predicate := fun x => p (.fork .nil x)
def rest (p : Predicate) : Predicate := fun x => p (.fork (key 1) x)

def packPred (p q : Predicate) : Predicate := fun x =>
  if x.left = .nil then p x.right else q x.right

theorem first_pack (p q : Predicate) : first (packPred p q) = p := rfl
theorem rest_pack (p q : Predicate) : rest (packPred p q) = q := rfl

def Extends (p q : Predicate) := ∀ x, rest q x ↔ p x

theorem extends_eq {p q : Predicate} (h : Extends p q) : rest q = p :=
  funext fun x => propext (h x)

abbrev Meaning := Predicate → Tree → Predicate

def down (u : Meaning) (p : Predicate) (c x : Tree) :=
  ∃ q, Extends p q ∧ u q c x

def leafCase (p : Predicate) (op x : Tree) :=
  (op = key 0 ∧ x.left = x.right) ∨ (op = key 1 ∧ p x)

def binaryCase (lower : Tree → Predicate) (op a : Tree) (A B : Predicate) (x : Tree) :=
  (op = key 0 ∧ A x ∧ B x) ∨
  (op = key 1 ∧ (A x ∨ B x)) ∨
  (op = key 2 ∧ (A x → B x)) ∨
  (op = key 3 ∧ ∀ z, A (.fork z x)) ∨
  (op = key 4 ∧ ∃ z, A (.fork z x)) ∨
  (op = key 5 ∧ B (route a x)) ∨
  (op = key 6 ∧ lower a x)

def classify (lower : Tree → Predicate) (p : Predicate) : Tree → Predicate
  | .nil => fun _ => False
  | .fork op .nil => leafCase p op
  | .fork op (.fork a b) =>
    binaryCase lower op a (classify lower p a) (classify lower p b)

def truth : Nat → Meaning
  | 0 => fun p => classify (fun _ _ => False) p
  | n+1 => fun p => classify (down (truth n) p) p

def lowerAt : Nat → Meaning
  | 0 => fun _ _ _ => False
  | n+1 => down (truth n)

theorem truth_eq (n : Nat) (p : Predicate) : truth n p = classify (lowerAt n p) p := by
  cases n <;> rfl

def Describes (n : Nat) (F : Predicate → Predicate) :=
  ∃ c, ∀ p x, truth n p c x ↔ F p x

def node (op : Nat) (a b : Tree) := Tree.fork (key op) (.fork a b)

theorem truth_node (n op : Nat) (a b : Tree) (p : Predicate) (x : Tree) :
    truth n p (node op a b) x =
      binaryCase (lowerAt n p) (key op) a (truth n p a) (truth n p b) x := by
  rw [truth_eq]; rfl

variable {n : Nat} {F G : Predicate → Predicate} {f g : Tree → Tree}

theorem Describes.bot : Describes n (fun _ _ => False) := by
  refine ⟨.nil, fun p x => ?_⟩
  rw [truth_eq]; rfl

theorem Describes.read : Describes n (fun p x => p x) := by
  refine ⟨.fork (key 1) .nil, fun p x => ?_⟩
  rw [truth_eq]
  change leafCase p (key 1) x ↔ _
  simp [leafCase, key]

theorem Describes.equal : Describes n (fun _ x => x.left = x.right) := by
  refine ⟨.fork (key 0) .nil, fun p x => ?_⟩
  rw [truth_eq]
  change leafCase p (key 0) x ↔ _
  simp [leafCase, key]

theorem Describes.and (u : Describes n F) (v : Describes n G) :
    Describes n (fun p x => F p x ∧ G p x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  refine ⟨node 0 a b, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha, hb]

theorem Describes.or (u : Describes n F) (v : Describes n G) :
    Describes n (fun p x => F p x ∨ G p x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  refine ⟨node 1 a b, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha, hb]

theorem Describes.imp (u : Describes n F) (v : Describes n G) :
    Describes n (fun p x => F p x → G p x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  refine ⟨node 2 a b, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha, hb]

theorem Describes.all (u : Describes n F) :
    Describes n (fun p x => ∀ z, F p (.fork z x)) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 3 a .nil, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha]

theorem Describes.ex (u : Describes n F) :
    Describes n (fun p x => ∃ z, F p (.fork z x)) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 4 a .nil, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha]

theorem Describes.pull (u : Describes n F) (v : Routed f) :
    Describes n (fun p x => F p (f x)) := by
  obtain ⟨b, hb⟩ := u
  obtain ⟨a, ha⟩ := v
  refine ⟨node 5 a b, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, ha, hb]

theorem Describes.change (u : Describes n F) :
    Describes (n+1) (fun p x => ∃ q, Extends p q ∧ F q x) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 6 a .nil, fun p x => ?_⟩
  rw [truth_node]
  simp [binaryCase, key, lowerAt, down, ha]

theorem Describes.congr (u : Describes n F) (h : ∀ p x, F p x ↔ G p x) : Describes n G := by
  obtain ⟨a, ha⟩ := u
  exact ⟨a, fun p x => (ha p x).trans (h p x)⟩

theorem Describes.one : Describes n (fun _ _ => True) :=
  (Describes.bot.imp .bot).congr (by simp)

theorem Describes.eq (u : Routed f) (v : Routed g) :
    Describes n (fun _ x => f x = g x) :=
  Describes.equal.pull (u.pair v)

def diagonal (n : Nat) (p : Predicate) (x : Tree) := truth n p x x

theorem diagonal_limit (p : Predicate) (u : Describes n F)
    (same : ∀ x, F p x ↔ diagonal n p x) : False := by
  obtain ⟨c, hc⟩ := u.imp .bot
  have f : diagonal n p c ↔ ¬diagonal n p c :=
    (hc p c).trans (not_congr (same c))
  have no : ¬diagonal n p c := fun x => f.mp x x
  exact no (f.mpr no)

end OathKernel
