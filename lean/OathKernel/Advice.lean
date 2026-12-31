import OathKernel.FiniteTests

/- For a finite collection of queries, give the producer arbitrary
   information about the input. Its publicly definable candidate bits
   can meet a finite specification exactly when a fixed vector can meet
   that specification against every possible word. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def component : Nat → Tree → Tree
  | 0, x => x.left
  | i+1, x => component i x.right

def bundle : {n : Nat} → (Fin n → Tree) → Tree → Tree
  | 0, _, x => x
  | _+1, f, x => .fork (f 0) (bundle (fun i => f i.succ) x)

variable {m k : Nat} {b : Bool} {I : Type}

theorem component_exact (f : Fin m → Tree) (i : Fin m) (x : Tree) :
    component i.val (bundle f x) = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun i => f i.succ) i

theorem bundle_injective (f : Fin m → Tree) {x y : Tree} (h : bundle f x = bundle f y) :
    x = y := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [bundle, bundle] at h
    exact ih _ (Tree.fork.inj h).2

theorem component_routed (i : Nat) : Routed (component i) := by
  suffices ∀ f, Routed f → Routed (fun x => component i (f x)) from this _ .input
  induction i with
  | zero => exact fun _ v => v.left
  | succ i ih => exact fun _ v => ih _ v.right

def batch (b : Bool) (k m : Nat) (p : Predicate) (x : Tree) (i : Fin m) :=
  rootEval b k p (component i.val x) x

theorem batch_level (b : Bool) (k m : Nat) (i : Fin m) :
    Describes (k+1) (fun p x => batch b k m p x i) :=
  represent_at b k (component_routed i.val) .input

theorem batch_single_table (b : Bool) (k m : Nat) (p : Predicate) (x : Tree) :
    ∃ r, Equations b k p zeroPred r ∧ ∀ i : Fin m,
      batch b k m p x i ↔ query r (component i.val x) x :=
  ⟨_, (equations_iff ..).mpr rfl, fun _ => .rfl⟩

theorem simultaneous {F : Fin m → Predicate → Predicate}
    (definable : ∀ i, Slice b k baseScope (F i)) :
    ∃ f : Fin m → Tree, ∀ p x i, batch b k m p (bundle f x) i ↔ F i p (bundle f x) := by
  suffices codes : ∃ f : Fin m → Tree, ∀ i p x, rootEval b k p (f i) x ↔ F i p x by
    obtain ⟨f, h⟩ := codes
    exact ⟨f, fun p x i => by rw [batch, component_exact]; exact h i _ _⟩
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := definable 0
    obtain ⟨f, hf⟩ := ih (F := fun i => F i.succ) (fun i => definable i.succ)
    refine ⟨Fin.cases a f, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact hf i

abbrev Test (I : Type) (m : Nat) := Bits I → Word m → Bool
abbrev Prediction (I : Type) := I → Predicate → Predicate
def Static (R : Test I m) := ∃ v, ∀ y, R v y = true
def ValidTest (R : Test I m) (P : I → Prop) (Y : Fin m → Prop) :=
  ∀ v y, Presents P v → Presents Y y → R v y = true

def Wins (b : Bool) (k : Nat) (R : Test I m) (P : Prediction I) (p : Predicate) (x : Tree) :=
  ValidTest R (bitsAt P p x) (batch b k m p x)

theorem test_reading [DecidableEq I] {l : List I} (all : Enumerates l)
    (R : Test I m) (P : I → Prop) (Y : Fin m → Prop) :
    ValidTest R P Y ↔ ¬¬∃ v y, Presents P v ∧ Presents Y y ∧ R v y = true := by
  constructor
  · intro h no
    apply double_present all P
    rintro ⟨v,a⟩
    apply double_present List.mem_finRange Y
    rintro ⟨y,d⟩
    exact no ⟨v,y,a,d,h v y a d⟩
  · intro h v y a d
    cases e : R v y with
    | true => rfl
    | false =>
      apply False.elim
      apply h
      rintro ⟨w,z,aw,dz,hz⟩
      rw [a.unique aw, d.unique dz, hz] at e
      contradiction

def counter (R : Test I m) (v : Bits I) :=
  ((cube m).find? fun y => !(R v y)).getD (fun _ => false)

theorem counter_fails {R : Test I m} (h : ¬Static R) (v : Bits I) : R v (counter R v) = false := by
  unfold counter
  cases e : (cube m).find? (fun y => !(R v y)) with
  | none =>
    apply False.elim
    apply h
    refine ⟨v, fun y => ?_⟩
    have a := List.find?_eq_none.mp e y (cube_all m y)
    simp at a
    exact a
  | some y =>
    have a := List.find?_some e
    simpa using a

theorem static_cases [DecidableEq I] {l : List I} (all : Enumerates l)
    (R : Test I m) : Static R ∨ ¬Static R := by
  have f : (patterns l).any (fun v => (cube m).all (R v)) = true ↔ Static R := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨v,_,e⟩ => ⟨v,fun y => List.all_eq_true.mp e y (cube_all m y)⟩,
      fun ⟨v,h⟩ => ⟨v,patterns_all all v,List.all_eq_true.mpr (fun y _ => h y)⟩⟩
  rw [← f]
  exact Decidable.em _

/- The same code prefix defeats this entire scheme at every payload and
   under every oracle, even if it reads that oracle on the whole input. -/
theorem simultaneous_failure [DecidableEq I] {l : List I} (all : Enumerates l)
    {R : Test I m} (outside : ¬Static R)
    {P : Prediction I} (defs : ∀ i, Slice b k baseScope (P i)) :
    ∃ f : Fin m → Tree, ∀ p x, ¬Wins b k R P p (bundle f x) := by
  let F := fun (i : Fin m) => finiteTest P (fun v => counter R v i)
  have gen : ∀ i, Slice b k baseScope (F i) := fun i => Slice.test all _ defs
  obtain ⟨f, eq⟩ := simultaneous gen
  refine ⟨f, fun p x good => ?_⟩
  apply double_present all (bitsAt P p (bundle f x))
  rintro ⟨v,h⟩
  have values : Presents (batch b k m p (bundle f x)) (counter R v) :=
    fun i => (eq p x i).trans (finite_test_exact h (fun u => counter R u i))
  have pass := good v _ h values
  rw [counter_fails outside] at pass
  contradiction

theorem finite_transfer [DecidableEq I] {l : List I} (all : Enumerates l)
    (b : Bool) (k : Nat) (R : Test I m) (p : Predicate) :
    (∃ P : Prediction I, (∀ i, Slice b k baseScope (P i)) ∧ ∀ x, Wins b k R P p x) ↔
      Static R := by
  constructor
  · rintro ⟨P,defs,ok⟩
    rcases static_cases all R with h | h
    · exact h
    obtain ⟨f, bad⟩ := simultaneous_failure all h defs
    exact False.elim (bad p .nil (ok _))
  · rintro ⟨v,pass⟩
    refine ⟨fun i _ _ => v i = true, fun i => .flag _, ?_⟩
    intro x w y e _
    have same : v = w := Presents.unique (p := fun i => v i = true) (fun _ => .rfl) e
    rw [← same]
    exact pass y

end OathKernel
