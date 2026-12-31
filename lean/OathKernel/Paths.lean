import OathKernel.Selection
import OathKernel.Unbounded

/- Selecting a stream of states is stronger than carrying a postfixed
   family in the definition of observation. In the countable case a
   functional graph in Prop can also be used instead of a function. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def DependentSteps (X : Type) :=
  ∀ (P : Nat → X → Prop) (r : Nat → X → X → Prop) x, P 0 x →
    (∀ n y, P n y → ∃ z, r n y z ∧ P (n+1) z) →
    ∃ f : Nat → X, f 0 = x ∧ ∀ n, P n (f n) ∧ r n (f n) (f (n+1))

def SelectRuns :=
  ∀ {X E : Type} (S : System X E Unit) (x : X) (a : Nat → E), Streams S x a →
    ∃ f : Nat → X, f 0 = x ∧ ∀ n, ∃ l, Path S (f n) l [a n] (f (n+1))

def PulseRuns :=
  ∀ {X : Type} (r : X → X → Prop) x, sustained r x →
    ∃ f : Nat → X, f 0 = x ∧ ∀ n, r (f n) (f (n+1))

theorem SelectRuns.pulse (s : SelectRuns) : PulseRuns := by
  intro X r x t
  have p : Streams (emits r) x (fun _ => ()) := by
    refine ⟨fun _ => sustained r,t,?_⟩
    intro i y a
    obtain ⟨z,e,h⟩ := sustained_step.mp a
    exact ⟨z,1,Path.one (e := some ()) ⟨rfl,e⟩,h⟩
  obtain ⟨f,h,e⟩ := s _ _ _ p
  exact ⟨f,h,fun n => (e n).elim (fun _ u => emits_visible u)⟩

theorem PulseRuns.dependent (h : PulseRuns) (X : Type) : DependentSteps X := by
  intro P r x e d
  let g := fun a b : Nat × X => P a.1 a.2 ∧ b.1 = a.1 + 1 ∧ r a.1 a.2 b.2
  have t : sustained g (0,x) := by
    refine pulse_coinduction (P := fun y => P y.1 y.2) ?_ e
    rintro ⟨i,y⟩ p
    obtain ⟨z,b,q⟩ := d i _ p
    exact ⟨(i+1,z),⟨p,rfl,b⟩,q⟩
  obtain ⟨f,start,step⟩ := h _ _ t
  have val (n : Nat) : (f n).1 = n := by
    induction n with
    | zero => exact congrArg Prod.fst start
    | succ n ih => exact (step n).2.1.trans (congrArg Nat.succ ih)
  refine ⟨fun n => (f n).2,congrArg Prod.snd start,fun n => ?_⟩
  have t : P (f n).1 (f n).2 ∧ r (f n).1 (f n).2 (f (n+1)).2 := ⟨(step n).1,(step n).2.2⟩
  rwa [val n] at t

theorem stream_cost :
    (SelectRuns ↔ ∀ X, DependentSteps X) ∧ (PulseRuns ↔ ∀ X, DependentSteps X) := by
  have upper (d : ∀ X, DependentSteps X) : SelectRuns := by
    rintro X E S x a ⟨P,e,t⟩
    let r := fun n y z => ∃ l, Path S y l [a n] z
    have next (n y) (p : P n y) : ∃ z, r n y z ∧ P (n+1) z := by
      obtain ⟨z,l,u,q⟩ := t n y p
      exact ⟨z,⟨l,u⟩,q⟩
    obtain ⟨f,s,u⟩ := d X P r x e next
    exact ⟨f,s,fun n => (u n).2⟩
  exact ⟨⟨fun h => PulseRuns.dependent (SelectRuns.pulse h),upper⟩,
    ⟨PulseRuns.dependent,fun h => SelectRuns.pulse (upper h)⟩⟩

def ExcludedMiddle := ∀ P : Prop, P ∨ ¬P

def GraphSteps :=
  ∀ (P : Nat → Predicate) (r : Nat → Tree → Predicate) x, P 0 x →
    (∀ n y, P n y → ∃ z, r n y z ∧ P (n+1) z) →
    ∃ F : Nat → Predicate, F 0 x ∧ (∀ n, ∃ y, F n y) ∧
      (∀ n y z, F n y → F n z → y = z) ∧
      (∀ n y z, F n y → F (n+1) z → r n y z)

theorem DependentSteps.graph (d : DependentSteps Tree) : GraphSteps := by
  intro P r x e h
  obtain ⟨f,s,t⟩ := d P r x e h
  refine ⟨fun i y => y = f i,s.symm,fun i => ⟨_,rfl⟩,fun _ _ _ a b => a.trans b.symm,?_⟩
  rintro i _ _ rfl rfl
  exact (t i).2

def Earliest (p : Predicate) (x : Tree) :=
  ∃ n, trees.atIndex n = x ∧ p x ∧ ∀ m, m < n → ¬p (trees.atIndex m)

theorem earliest_one {p : Predicate} {x y : Tree} (a : Earliest p x) (b : Earliest p y) :
    x = y := by
  obtain ⟨n,rfl,a,u⟩ := a
  obtain ⟨m,rfl,b,v⟩ := b
  rcases Nat.lt_trichotomy n m with l|rfl|l
  · exact (v n l a).elim
  · rfl
  exact (u m l b).elim

theorem ExcludedMiddle.earliest (em : ExcludedMiddle) (p : Predicate) (e : ∃ x, p x) :
    ∃ x, Earliest p x := by
  obtain ⟨x,a⟩ := e
  obtain ⟨n,rfl⟩ := trees.covers x
  suffices ∀ n, (∃ i, i ≤ n ∧ p (trees.atIndex i)) → ∃ y, Earliest p y from this n ⟨n,Nat.le_refl _,a⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨i,l,t⟩
    exact ⟨_,i,rfl,t,fun m h => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h l)).elim⟩
  | succ k ih =>
    rintro ⟨i,l,t⟩
    rcases em (∃ j, j ≤ k ∧ p (trees.atIndex j)) with u|u
    · exact ih u
    exact ⟨_,i,rfl,t,fun j g v => u ⟨j,Nat.le_of_lt_succ (Nat.lt_of_lt_of_le g l),v⟩⟩

def firstPath (P : Nat → Predicate) (r : Nat → Tree → Predicate) (x : Tree) :
    Nat → Predicate
  | 0 => fun y => y = x
  | n+1 => fun z => ∃ y, firstPath P r x n y ∧
      Earliest (fun u => r n y u ∧ P (n+1) u) z

theorem ExcludedMiddle.graph (em : ExcludedMiddle) : GraphSteps := by
  intro P r x e h
  let F := firstPath P r x
  have ok (i y) (a : F i y) : P i y := by
    cases i with
    | zero => exact (show y = x from a).symm ▸ e
    | succ i =>
      obtain ⟨_,_,_,_,⟨_,t⟩,_⟩ := a
      exact t
  have all (i : Nat) : ∃ y, F i y := by
    induction i with
    | zero => exact ⟨_,rfl⟩
    | succ i ih =>
      obtain ⟨y,a⟩ := ih
      obtain ⟨z,t⟩ := em.earliest _ (h _ _ (ok i y a))
      exact ⟨z,y,a,t⟩
  have one (i y z) (a : F i y) (b : F i z) : y = z := by
    induction i generalizing y z with
    | zero => exact (show y = x from a).trans (show z = x from b).symm
    | succ i ih =>
      obtain ⟨y',u,s⟩ := a
      obtain ⟨z',v,t⟩ := b
      cases ih _ _ u v
      exact earliest_one s t
  refine ⟨F,rfl,all,one,?_⟩
  rintro i y z a ⟨b,t,_,_,⟨u,_⟩,_⟩
  cases one _ _ _ a t
  exact u

end OathKernel
