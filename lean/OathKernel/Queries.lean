import OathKernel.Networks
import OathKernel.Covering

/- A rank increase supplies one public service for arbitrarily many
   simultaneous observations. Every strict comparison admits the same
   finite-test argument, even after the initial service has been fixed. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {u v : List Nat} {m w : Nat} {I : Type} {P : Prediction I}
  {R : Test I m} {A : Adequate m}

def questions (u : List Nat) (p : Predicate) (t : Tree) :=
  rootEval false 0 (tower u p) t.left t.right

def answersAt (F : Operator) (m : Nat) (p : Predicate) (x : Tree) (i : Fin m) :=
  F p (.fork (component i.val x) x)

theorem question_level (lt : lowerWord u v) : Level v (questions u) :=
  successor_inclusion lt _ ((Level.step ..).mpr
    ⟨_,represent_at false 0 Routed.input.left Routed.input.right,rfl⟩)

theorem word_simultaneous {P : Prediction (Fin m)} (defs : ∀ i, Level u (P i)) :
    ∃ f : Fin m → Tree, ∀ p x i,
      answersAt (questions u) m p (bundle f x) i ↔ P i p (bundle f x) := by
  suffices ∃ f : Fin m → Tree, ∀ i p x, rootEval false 0 (tower u p) (f i) x ↔ P i p x by
    obtain ⟨f,e⟩ := this
    refine ⟨f,fun p x i => ?_⟩
    rw [answersAt,component_exact]
    exact e i p _
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,e⟩ := defs 0
    obtain ⟨f,t⟩ := ih (P := fun i => P i.succ) (fun i => defs i.succ)
    refine ⟨Fin.cases a f,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact t i

def passesTest (R : Test I m) (P : Prediction I) (F : Operator) (p : Predicate) (x : Tree) :=
  ValidTest R (bitsAt P p x) (answersAt F m p x)

theorem word_failure [DecidableEq I] {l : List I} (all : Enumerates l)
    (outside : ¬Static R) (defs : ∀ i, Level u (P i)) :
    ∃ f : Fin m → Tree, ∀ p x, ¬passesTest R P (questions u) p (bundle f x) := by
  let F : Prediction (Fin m) := fun i => finiteTest P (fun v => counter R v i)
  have gen : ∀ i, Level u (F i) := fun i => Slice.test all _ defs
  obtain ⟨f,e⟩ := word_simultaneous gen
  refine ⟨f,fun p x good => ?_⟩
  apply double_present all (bitsAt P p (bundle f x))
  rintro ⟨v,h⟩
  have values : Presents (answersAt (questions u) m p (bundle f x)) (counter R v) :=
    fun i => (e p x i).trans (finite_test_exact h (fun u => counter R u i))
  have pass := good _ _ h values
  rw [counter_fails outside] at pass
  contradiction

theorem word_transfer [DecidableEq I] {l : List I} (all : Enumerates l)
    (u : List Nat) (R : Test I m) (p : Predicate) :
    (∃ P : Prediction I, (∀ i, Level u (P i)) ∧ ∀ x, passesTest R P (questions u) p x) ↔
      Static R := by
  constructor
  · rintro ⟨P,defs,ok⟩
    rcases static_cases all R with h | h
    · exact h
    obtain ⟨_,bad⟩ := word_failure all h defs
    exact False.elim (bad p .nil (ok _))
  · rintro ⟨v,pass⟩
    refine ⟨fun i _ _ => v i = true,fun i => Slice.flag _,?_⟩
    intro x w y e _
    have same : v = w := Presents.unique (p := fun i => v i = true) (fun _ => .rfl) e
    rw [← same]
    exact pass y

def CanPredict (u : List Nat) (F : Operator) (p : Predicate) (A : Adequate m) (w : Nat) :=
  ∃ P : Menu w m, (∀ i, Level u (P i)) ∧
    ∀ x, ¬¬Success A (bitsAt P p x) (answersAt F m p x)

theorem gap_cover (lt : lowerWord u v) :
    ∃ F, Level v F ∧ ∀ m (A : Adequate m) w p, CanPredict u F p A w ↔ Covers A w := by
  refine ⟨_,question_level lt,fun m A w p => ?_⟩
  rw [← static_cover,← word_transfer index_pairs u _ p]
  simp only [CanPredict,passesTest,menu_equiv]

theorem simultaneous_miss (outside : ¬Covers A w) {P : Menu w m}
    (defs : ∀ i, Level u (P i)) :
    ∃ f : Fin m → Tree, ∀ p x,
      ¬Success A (bitsAt P p (bundle f x)) (answersAt (questions u) m p (bundle f x)) := by
  obtain ⟨f,bad⟩ := word_failure index_pairs (R := contest A w)
    (fun h => outside ((static_cover ..).mp h)) defs
  exact ⟨f,fun p x h => bad p x ((menu_equiv ..).mpr (fun no => no h))⟩

def distance (a y : Word m) := ((List.finRange m).filter fun i => !(a i == y i)).length
def radius (m r : Nat) : Adequate m := fun a y => decide (distance a y ≤ r)

theorem hamming_cover (u : List Nat) (m r w : Nat) (p : Predicate) :
    CanPredict u (questions u) p (radius m r) w ↔
      ∃ book : Fin w → Word m, ∀ y, ∃ i, distance (book i) y ≤ r := by
  rw [show CanPredict u (questions u) p (radius m r) w ↔ Covers (radius m r) w from by
    rw [← static_cover,← word_transfer index_pairs u _ p]
    simp only [CanPredict,passesTest,menu_equiv]]
  simp only [Covers,radius,decide_eq_true_eq]

theorem network_width {gs hs : List Gate} {i j : Nat}
    (lt : lowerWord (ranks gs i) (ranks hs j)) :
    ∃ F, Output hs j F ∧ ∀ m w p,
      (∃ P : Menu w m, (∀ a, Output gs i (P a)) ∧
        ∀ x, ¬¬ExactAnswer (bitsAt P p x) (answersAt F m p x)) ↔ 2^m ≤ w := by
  obtain ⟨F,h,e⟩ := gap_cover lt
  refine ⟨_,(network_exact ..).mpr h,fun m w p => ?_⟩
  rw [← exact_cardinality, ← e m _ w p]
  simp only [CanPredict,network_exact,exact_success]

end OathKernel
