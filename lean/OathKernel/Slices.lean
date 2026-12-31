import OathKernel.Equations
import OathKernel.Graphs

/- A single code must work for all assignments z, at the indicated scope
   and for every value of the input tree. This also covers families whose
   parameters include several predicate interpretations. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def Slice {A : Type} (b : Bool) (k : Nat) (s : A → Scope) (F : A → Predicate) :=
  ∃ c, ∀ z x, evaluate b c k (s z) x ↔ F z x

def baseScope (p : Predicate) := Scope.root p zeroPred
def Height (k : Nat) (F : Predicate → Predicate) := Slice true k baseScope F

/- Only opcodes six and seven depend on available space or on an
   enclosing scope. In particular there is no data quantifier cost. -/
def trim (k : Nat) : Tree → Tree
  | .nil => .nil
  | .fork op .nil => .fork op .nil
  | .fork op (.fork a d) =>
    if op = key 7 ∨ (op = key 6 ∧ k = 0) then .nil else
    if op = key 6 then .fork op (.fork (trim (k-1) a) .nil) else
    if op = key 5 then .fork op (.fork a (trim k d)) else
    .fork op (.fork (trim k a) (trim k d))

theorem trim_exact (c : Tree) (b : Bool) (s : Scope) {k n : Nat} (le : k ≤ n) :
    evaluate b (trim k c) n s = truth k s.current c := by
  induction c using classify.induct generalizing s k n with
  | case1 => rw [truth_eq]; rfl
  | case2 => rw [truth_eq]; rfl
  | case3 op a d ih₁ ih₂ =>
    rw [trim, truth_eq, classify]
    split
    next e =>
      rcases e with rfl | ⟨rfl,rfl⟩ <;> funext x <;>
        simp [evaluate, zeroPred, binaryCase, key, lowerAt]
    next ng =>
      have not7 : op ≠ key 7 := fun h => ng (Or.inl h)
      split
      next eq =>
        cases k with
        | zero => exact False.elim (ng (Or.inr ⟨eq,rfl⟩))
        | succ k =>
          cases n with
          | zero => exact False.elim (Nat.not_lt_zero _ le)
          | succ n =>
            subst op
            funext x
            have step := ih₁ (k := k) (n := n)
            have same (q : Predicate) :
                evaluate b (trim k a) n (s.enter b q) = truth k q a := by
              rw [step _ (Nat.le_of_succ_le_succ le), enter_current]
            simp [evaluate, combine, binaryCase, key, enterAt, same, lowerAt, down]
      next not6 =>
        have right := ih₂ s le
        rw [truth_eq] at right
        split
        next eq =>
          subst op
          funext x
          simp only [evaluate, combine, binaryCase, right]
          simp [key]
        next not5 =>
          have left := ih₁ s le
          rw [truth_eq] at left
          funext x
          simp only [evaluate, combine, binaryCase, left, right, not5, not6, not7, false_and,
            or_false]

variable {A : Type} {s : A → Scope} {b : Bool} {k n : Nat} {F G : A → Predicate}
  {p q : Predicate → Predicate} {f g : Tree → Tree}

theorem Describes.slice (h : Describes k p) (le : k ≤ n) (s : A → Scope) (b : Bool) :
    Slice b n s (fun z => p (s z).current) := by
  obtain ⟨c, e⟩ := h
  exact ⟨trim k c, fun z x => by rw [trim_exact _ _ _ le]; exact e _ _⟩

theorem Describes.height (h : Describes k p) : Height k p := h.slice (Nat.le_refl _) baseScope true

theorem base_slice (k : Nat) (p : Predicate → Predicate) :
    Slice false k baseScope p ↔ Describes k p := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun z x => ?_⟩
    rw [← no_return]
    exact h z x
  exact fun h => h.slice (Nat.le_refl _) baseScope false

theorem Slice.congr (f : Slice b k s F) (e : ∀ z x, F z x ↔ G z x) :
    Slice b k s G := by
  obtain ⟨c, h⟩ := f
  exact ⟨c, fun z x => (h z x).trans (e z x)⟩

theorem Slice.bot : Slice b k s (fun _ _ => False) := ⟨.nil, fun _ _ => .rfl⟩

theorem Slice.eq (u : Routed f) (v : Routed g) : Slice b k s (fun _ x => f x = g x) :=
  (Describes.eq u v).slice (Nat.zero_le _) s b

theorem Slice.top : Slice b k s (fun _ _ => True) :=
  Describes.one.slice (Nat.zero_le _) s b

theorem Slice.read : Slice b k s (fun z => (s z).current) :=
  Describes.read.slice (Nat.zero_le _) s b

theorem Slice.and (u : Slice b k s F) (v : Slice b k s G) :
    Slice b k s (fun z x => F z x ∧ G z x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨d, hd⟩ := v
  refine ⟨node 0 a d, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha, hd]

theorem Slice.or (u : Slice b k s F) (v : Slice b k s G) :
    Slice b k s (fun z x => F z x ∨ G z x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨d, hd⟩ := v
  refine ⟨node 1 a d, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha, hd]

theorem Slice.imp (u : Slice b k s F) (v : Slice b k s G) :
    Slice b k s (fun z x => F z x → G z x) := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨d, hd⟩ := v
  refine ⟨node 2 a d, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha, hd]

theorem Slice.iff (u : Slice b k s F) (v : Slice b k s G) :
    Slice b k s (fun z x => F z x ↔ G z x) :=
  ((u.imp v).and (v.imp u)).congr (by intro z x; exact iff_iff_implies_and_implies.symm)

theorem Slice.all (u : Slice b k s F) :
    Slice b k s (fun z x => ∀ y, F z (.fork y x)) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 3 a .nil, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha]

theorem Slice.ex (u : Slice b k s F) :
    Slice b k s (fun z x => ∃ y, F z (.fork y x)) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 4 a .nil, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha]

theorem Slice.pull (u : Slice b k s F) (v : Routed f) :
    Slice b k s (fun z x => F z (f x)) := by
  obtain ⟨d, hd⟩ := u
  obtain ⟨a, ha⟩ := v
  refine ⟨node 5 a d, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, ha, hd]

theorem Slice.through (u : Slice b k s F) (v : Graph f) :
    Slice b k s (fun z x => F z (f x)) := by
  have pair : Slice b k s (fun z x => x.left = f x.right ∧ F z x.left) :=
    ((v.on Routed.input.right Routed.input.left).slice (Nat.zero_le _) s b).and
      (u.pull Routed.input.left)
  exact pair.ex.congr (by simp [Tree.left, Tree.right])

structure Child {A : Type} (s : A → Scope) where
  old : A
  full : Predicate
  ext : Extends (s old).current full

def deepScope (b : Bool) (s : A → Scope) (z : Child s) := (s z.old).enter b z.full

theorem Slice.bind {P : A → Predicate → Predicate}
    (u : Slice b k (deepScope b s) (fun z => P z.old (first z.full))) :
    Slice b (k+1) s (fun z x => ∃ r, P z r x) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 6 a .nil, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, enterAt]
  constructor
  · rintro ⟨q, ext, h⟩
    exact ⟨first q, (ha ⟨z, q, ext⟩ x).mp h⟩
  · rintro ⟨q, h⟩
    let m := packPred q (s z).current
    have e : Extends (s z).current m := fun _ => .rfl
    exact ⟨m, e, (ha ⟨z, m, e⟩ x).mpr h⟩

theorem Slice.pop (u : Slice true (k+1) s F) :
    Slice true k (deepScope true s) (fun z => F z.old) := by
  obtain ⟨a, ha⟩ := u
  refine ⟨node 7 a .nil, fun z x => ?_⟩
  simp [node, evaluate, combine, binaryCase, key, deepScope, Scope.enter, leaveAt, ha]

theorem height_limit (k : Nat) (u : Height k p) (r : Predicate)
    (e : ∀ x, p r x ↔ publicQuery true k r x) : False := by
  obtain ⟨c,h⟩ := Slice.imp u .bot
  have bad : publicQuery true k r c ↔ ¬publicQuery true k r c :=
    (h r c).trans (not_congr (e c))
  have no : ¬publicQuery true k r c := fun x => bad.mp x x
  exact no (bad.mpr no)

end OathKernel
