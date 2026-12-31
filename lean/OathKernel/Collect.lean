import OathKernel.Tasks

/- The fairness argument loses exactly the relational form of dependent
   choice on the data type. The reverse reduction uses consistency only
   to require a unique value at each natural number. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def consistentTime (u v : Tree) := u.left = v.left → u.right = v.right

def advanceTime (r : Nat → Tree → Predicate) : Game := fun x _ y =>
  ∃ n, x.left = key n ∧ y.left = key (n+1) ∧ r n x.right y.right

def timed (n : Nat) (x : Tree) := Tree.fork (key n) x

theorem key_injection {i j : Nat} (h : key i = key j) : i = j := by
  induction i generalizing j with
  | zero => cases j; rfl; contradiction
  | succ i ih =>
    cases j
    · contradiction
    exact congrArg Nat.succ (ih (Tree.fork.inj h).1)

variable {P : Nat → Predicate} {r : Nat → Tree → Predicate} {x : Tree}

def TimePrefix (P : Nat → Predicate) (r : Nat → Tree → Predicate)
    (f : Nat → Tree) (n : Nat) (l : Tree) :=
  P n (f n) ∧ (∀ i, i < n → r i (f i) (f (i+1))) ∧
  ∀ d, hasTask l d = true → ∃ i, i ≤ n ∧ d = timed i (f i)

theorem prefix_longer {l : Tree} {f : Nat → Tree} {n : Nat}
    (serial : ∀ i y, P i y → ∃ z, r i y z ∧ P (i+1) z) (u : TimePrefix P r f n l) :
    ∃ g, TimePrefix P r g (n+1) l ∧
      ∀ d, hasTask l d = true → ∃ i, i ≤ n ∧ d = timed i (g i) := by
  obtain ⟨z,t,q⟩ := serial _ _ u.1
  let g := fun i => if i = n+1 then z else f i
  have old (i) (a : i ≤ n) : g i = f i := ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le a))
  have keep (d) (p : hasTask l d = true) : ∃ i, i ≤ n ∧ d = timed i (g i) := by
    obtain ⟨i,a,b⟩ := u.2.2 d p
    exact ⟨i,a,by rwa [old i a]⟩
  refine ⟨g,⟨by rw [show g (n+1) = z from ite_eq_left rfl]; exact q,?_,?_⟩,keep⟩
  · intro i p
    rw [old i (Nat.le_of_lt_succ p)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with a|rfl
    · rw [old _ a]
      exact u.2.1 _ a
    rw [show g (i+1) = z from ite_eq_left rfl]
    exact t
  intro d p
  obtain ⟨i,a,b⟩ := keep _ p
  exact ⟨i,Nat.le_succ_of_le a,b⟩

theorem time_wins (e : P 0 x) (serial : ∀ i y, P i y → ∃ z, r i y z ∧ P (i+1) z) :
    Win (tasks consistentTime (advanceTime r)) (singletonTask (timed 0 x)) := by
  apply win_by (P := fun l => ∃ f n, TimePrefix P r f n l)
  · rintro l ⟨f,n,u⟩ a
    have split : presentPair l a ∨ ¬presentPair l a := by unfold presentPair; exact Decidable.em _
    rcases split with w|w
    · obtain ⟨g,s,k⟩ := prefix_longer serial u
      obtain ⟨i,le,hd⟩ := k _ w.1
      obtain ⟨j,_,he⟩ := k _ w.2
      have agree : consistentTime a.left a.right.left := by
        rw [hd,he]
        exact fun e => congrArg g (key_injection e)
      let y := timed (i+1) (g (i+1))
      have h : advanceTime r a.left a.right.right y := by
        rw [hd]
        exact ⟨i,rfl,rfl,s.2.1 i (Nat.lt_succ_of_le le)⟩
      refine ⟨.fork y l,.inl ⟨w,agree,h,rfl⟩,g,n+1,s.1,s.2.1,fun d p => ?_⟩
      rcases (task_cons ..).mp p with eq|m
      · exact ⟨i+1,Nat.succ_le_succ le,eq.symm⟩
      exact s.2.2 _ m
    exact ⟨l,.inr ⟨w,rfl⟩,f,n,u⟩
  exact ⟨fun _ => x,0,e,fun i l => (Nat.not_lt_zero i l).elim,
    fun _ m => ⟨0,Nat.le_refl _,((task_single ..).mp m).symm⟩⟩

theorem Collect.graph (h : Collect) : GraphSteps := by
  intro P r x e d
  obtain ⟨Q,⟨agree,step⟩,root⟩ := h _ _ _ (time_wins e d)
  let F := fun i y => Q (timed i y)
  have one (i y z) (u : F i y) (v : F i z) : y = z := agree _ _ u v rfl
  have t (i y) (u : F i y) : ∃ z, F (i+1) z ∧ r i y z := by
    obtain ⟨z,⟨j,p,q,a⟩,b⟩ := step _ u .nil
    have zEq : i = j := key_injection p
    subst j
    have nz : z = timed (i+1) z.right := by
      cases z
      · contradiction
      exact congrArg (fun w => Tree.fork w _) q
    exact ⟨z.right,(congrArg Q nz).mp b,a⟩
  refine ⟨F,root,?_,one,?_⟩
  · intro n
    induction n with
    | zero => exact ⟨x,root⟩
    | succ n ih =>
      obtain ⟨y,u⟩ := ih
      obtain ⟨z,b,_⟩ := t n y u
      exact ⟨z,b⟩
  intro n y z a b
  obtain ⟨u,v,p⟩ := t n _ a
  exact one _ _ _ v b ▸ p

theorem collect_exact : Collect ↔ GraphSteps := ⟨Collect.graph,GraphSteps.collect⟩

end OathKernel
