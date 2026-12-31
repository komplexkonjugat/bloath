import OathKernel.Games

/- A position is a finite list of obligations. The opponent asks for
   consistency of two listed obligations and one expansion of the first.
   The reply is added to the list. An out-of-list request has no effect. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

abbrev ConflictTest := Tree → Tree → Prop

def Joint (c : ConflictTest) (r : Game) (P : Predicate) :=
  (∀ d e, P d → P e → c d e) ∧ (∀ d, P d → ∀ a, ∃ y, r d a y ∧ P y)

def Coherent (c : ConflictTest) (r : Game) (d : Tree) :=
  ∃ P, Joint c r P ∧ P d

def presentPair (h a : Tree) :=
  hasTask h a.left = true ∧ hasTask h a.right.left = true

def tasks (c : ConflictTest) (r : Game) : Game := fun h a y =>
  (presentPair h a ∧ c a.left a.right.left ∧
    r a.left a.right.right y.left ∧ y = .fork y.left h) ∨
  (¬presentPair h a ∧ y = h)

variable {d e a h y : Tree} {c : ConflictTest} {r : Game}

theorem tasks_elementary {C : Predicate → ConflictTest} {R : Games}
    (u : Describes 0 (fun p t => C p t.left t.right)) (v : FirstOrderBoard R) :
    FirstOrderBoard (fun p => tasks (C p) (R p)) := by
  let x := Routed.input.left
  let q := Routed.input.right.left
  let z := Routed.input.right.right
  have pair := (task_code x q.left).and (task_code x q.right.left)
  have guard := u.pull (q.left.pair q.right.left)
  have next := v.atTerms q.left q.right.right z.left
  exact (pair.and (guard.and (next.and (.eq z (z.left.pair x))))).or
    ((pair.imp .bot).and (.eq z x))

theorem tasks_test (u : ∀ a b, Decidable (c a b)) (v : ∀ a b z, Decidable (r a b z)) :
    TestsBoard (tasks c r) := by
  have d (h a y : Tree) : Decidable (tasks c r h a y) := by
    letI := u a.left a.right.left
    letI := v a.left a.right.right y.left
    unfold tasks presentPair
    infer_instance
  exact ⟨fun h a y => @decide _ (d h a y),fun _ _ _ => decide_eq_true_eq.symm.to_iff⟩

theorem task_grows (t : tasks c r h a y) (z : Tree) (e : hasTask h z = true) :
    hasTask y z = true := by
  rcases t with ⟨_,_,_,u⟩|⟨_,rfl⟩
  · rw [u,task_cons]
    exact .inr e
  exact e

theorem task_expands (t : tasks c r h (triple d e a) y)
    (u : hasTask h d = true) (v : hasTask h e = true) :
    c d e ∧ r d a y.left ∧ hasTask y y.left = true := by
  rcases t with ⟨_,b,p,z⟩|⟨bad,_⟩
  · refine ⟨b,p,?_⟩
    exact (congrArg (fun w => hasTask w y.left) z).trans ((task_cons ..).mpr (.inl rfl))
  exact (bad ⟨u,v⟩).elim

theorem Coherent.wins (h : Coherent c r d) : Win (tasks c r) (singletonTask d) := by
  obtain ⟨P,⟨u,v⟩,t⟩ := h
  refine win_by (P := fun h => ∀ y, hasTask h y = true → P y) ?_
    (fun _ a => (task_single ..).mp a ▸ t)
  intro l ok a
  have split : presentPair l a ∨ ¬presentPair l a := by unfold presentPair; exact Decidable.em _
  rcases split with w|w
  · have x := ok _ w.1
    obtain ⟨z,e,b⟩ := v _ x a.right.right
    refine ⟨.fork z l,.inl ⟨w,u _ _ x (ok _ w.2),e,rfl⟩,fun y j => ?_⟩
    rcases (task_cons ..).mp j with rfl|s
    · exact b
    exact ok _ s
  exact ⟨l,.inr ⟨w,rfl⟩,ok⟩

/- Unconditionally every task seen at some winning position can be
   expanded. Pairwise consistency across different positions requires
   more: one fair graph of positions. -/
def OccursWinning (c : ConflictTest) (r : Game) (d : Tree) :=
  ∃ h, Win (tasks c r) h ∧ hasTask h d = true

theorem OccursWinning.unfold (u : OccursWinning c r d) (a : Tree) :
    c d d ∧ ∃ y, r d a y ∧ OccursWinning c r y := by
  obtain ⟨h,t,e⟩ := u
  obtain ⟨z,j,m⟩ := win_step.mp t (triple d d a)
  obtain ⟨g,b,f⟩ := task_expands j e e
  exact ⟨g,_,b,z,m,f⟩

def fair (n : Nat) := trees.atIndex (diagPair n).1

theorem fair_later (t : Tree) (n : Nat) : ∃ j, n ≤ j ∧ fair j = t := by
  obtain ⟨i,rfl⟩ := trees.covers t
  exact ⟨pairIndex i n,Nat.le_add_left ..,by rw [fair,pair_inverse]⟩

def Collect := ∀ c r d, Win (tasks c r) (singletonTask d) → Coherent c r d

theorem GraphSteps.collect (g : GraphSteps) : Collect := by
  intro c r d h
  let G := tasks c r
  obtain ⟨F,start,all,one,step⟩ := g (fun _ => Win G) (fun n y => G y (fair n))
    _ h (fun i y a => win_step.mp a (fair i))
  let P := fun e => ∃ n l, F n l ∧ hasTask l e = true
  have later {i j : Nat} {u z l : Tree} (p : F i u) (e : hasTask u z = true)
      (le : i ≤ j) (q : F j l) : hasTask l z = true := by
    induction le generalizing l with
    | refl => exact one _ _ _ p q ▸ e
    | @step n _ ih =>
      obtain ⟨t,a⟩ := all n
      exact task_grows (step n _ _ a q) _ (ih a)
  have joint (x y : Tree) (u : P x) (v : P y) (a : Tree) :
      c x y ∧ ∃ z, r x a z ∧ P z := by
    obtain ⟨i,l,p,b⟩ := u
    obtain ⟨j,t,q,s⟩ := v
    obtain ⟨n,le,k⟩ := fair_later (triple x y a) (max i j)
    obtain ⟨w,f⟩ := all n
    obtain ⟨z,e⟩ := all (n+1)
    have move := step n _ _ f e
    rw [k] at move
    obtain ⟨ok,m,y⟩ := task_expands move
      (later p b (Nat.le_trans (Nat.le_max_left ..) le) f)
      (later q s (Nat.le_trans (Nat.le_max_right ..) le) f)
    exact ⟨ok,_,m,_,_,e,y⟩
  exact ⟨P,⟨fun _ _ a b => (joint _ _ a b .nil).1,fun _ e a => (joint _ _ e e a).2⟩,
    0,_,start,(task_single ..).mpr rfl⟩

end OathKernel
