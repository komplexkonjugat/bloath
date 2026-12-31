import OathKernel.Sequences

/- The target repeats a single event. The source has no silent steps,
   so any weak answer is one source transition. This small fragment
   suffices for both necessity directions of the limit theorem. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def emits {X : Type} (r : X → X → Prop) : System X Unit Unit :=
  ⟨fun x e y => e = some () ∧ r x y,fun _ _ => False⟩

def pulse := emits (fun _ _ : Unit => True)
def requestPulse : Option Unit × Unit := (some (),())

variable {X : Type} {r : X → X → Prop} {x y : X} {n i : Nat}

def here (x : X) : Position X Unit := ⟨x,(),0⟩
def pulseTrial (r : X → X → Prop) := trial (emits r) pulse Eq 1
def survives (r : X → X → Prop) (n : Nat) (x : X) := Horizon (pulseTrial r) n (here x)
def sustained (r : X → X → Prop) (x : X) := Pass (emits r) pulse Eq 1 x ()

theorem pulse_live : Live pulse () := .inr ⟨some (),(),rfl,True.intro⟩

theorem emits_silent (p : Path (emits r) x n [] y) : x = y := by
  generalize e : ([] : List Unit) = w at p
  induction p with
  | nil => rfl
  | cons h _ _ =>
    rw [h.1] at e
    contradiction

theorem emits_visible (p : Path (emits r) x n [()] y) : r x y := by
  generalize e : [()] = w at p
  cases p with
  | nil => contradiction
  | @cons _ _ _ _ _ w h q =>
    rw [h.1] at e
    change () :: [] = () :: w at e
    obtain ⟨_,u⟩ := List.cons.inj e
    rw [← u] at q
    rw [← emits_silent q]
    exact h.2

theorem pulse_reply {v : Position X Unit} :
    (pulseTrial r).reply (here x) requestPulse v ↔ ∃ y, r x y ∧ v = here y := by
  rcases v with ⟨y,_,j⟩
  constructor
  · rintro ⟨_,lt,n,p,_⟩
    have eq : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst j
    exact ⟨y,emits_visible p,rfl⟩
  rintro ⟨z,e,h⟩
  cases h
  exact ⟨rfl,Nat.zero_lt_succ _,1,Path.one ⟨rfl,e⟩,Nat.le_refl _⟩

theorem pulse_round {P : Position X Unit → Prop} :
    (pulseTrial r).step P (here x) ↔ ∃ y, r x y ∧ P (here y) := by
  constructor
  · intro h
    obtain ⟨v,e,p⟩ := h.2 requestPulse ⟨rfl,True.intro⟩
    obtain ⟨w,a,rfl⟩ := pulse_reply.mp e
    exact ⟨w,a,p⟩
  rintro ⟨y,d,p⟩
  refine ⟨⟨Nat.zero_lt_succ _,fun _ => pulse_live,fun _ f => False.elim f⟩,?_⟩
  rintro ⟨e,⟨⟩⟩ ⟨h,_⟩
  change e = some () at h
  subst e
  exact ⟨_,pulse_reply.mpr ⟨_,d,rfl⟩,p⟩

theorem survives_step : survives r (n+1) x ↔ ∃ y, r x y ∧ survives r n y :=
  pulse_round

theorem pulse_coinduction {P : X → Prop} (h : ∀ x, P x → ∃ y, r x y ∧ P y)
    (p : P x) : sustained r x := by
  apply (pass_best ..).mpr
  refine ⟨fun z => z.credit = 0 ∧ P z.src,?_,rfl,p⟩
  rintro ⟨a,⟨⟩,i⟩ ⟨e,v⟩
  change i = 0 at e
  subst i
  obtain ⟨y,b,q⟩ := h _ v
  exact pulse_round.mpr ⟨_,b,rfl,q⟩

theorem sustained_step : sustained r x ↔ ∃ y, r x y ∧ sustained r y := by
  simp only [sustained,pass_best]
  exact (viable_step _ (here x)).trans pulse_round

theorem sustained_finite (h : sustained r x) : ∀ n, survives r n x := Pass.finite h

/- One nondeterministic reply followed by a deterministic run. The guard
   at index t is the only service query on that turn. -/
abbrev Lane (B : Type) := Option (B × Nat)

def forkTest {B : Type} (P : B → Tests) : Lane B → Lane B → Prop
  | none, y => ∃ a, y = some (a,0)
  | some (a,i), y => P a i ∧ y = some (a,i+1)

variable {B : Type} {P : B → Tests} {a : B}

theorem test_horizon (n i : Nat) :
    survives (forkTest P) n (some (a,i)) ↔ ∀ j, j < n → P a (i+j) := by
  induction n generalizing i with
  | zero => exact ⟨fun _ j lt => False.elim (Nat.not_lt_zero _ lt),fun _ => True.intro⟩
  | succ n ih =>
    rw [survives_step]
    constructor
    · rintro ⟨_,⟨p,rfl⟩,q⟩ j lt
      cases j with
      | zero => exact p
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact (ih _).mp q j (Nat.lt_of_succ_lt_succ lt)
    intro p
    refine ⟨_,⟨p 0 (Nat.zero_lt_succ _),rfl⟩,(ih _).mpr ?_⟩
    intro j lt
    rw [Nat.succ_add,← Nat.add_succ]
    exact p (j+1) (Nat.succ_lt_succ lt)

theorem fork_finite (P : B → Tests) :
    FinitePass (emits (forkTest P)) pulse Eq 1 none () ↔
      ∀ n, ∃ a, ∀ j, j < n → P a j := by
  constructor
  · intro h n
    obtain ⟨_,⟨a,rfl⟩,q⟩ := survives_step.mp (h (n+1))
    exact ⟨a,by simpa only [Nat.zero_add] using (test_horizon ..).mp q⟩
  intro h n
  cases n with
  | zero => exact True.intro
  | succ n =>
    obtain ⟨a,q⟩ := h n
    exact survives_step.mpr ⟨_,⟨a,rfl⟩,(test_horizon ..).mpr (by simpa only [Nat.zero_add] using q)⟩

theorem remains (P : B → Tests) (a : B) :
    sustained (forkTest P) (some (a,0)) ↔ ∀ i, P a i := by
  constructor
  · intro h i
    have p := (test_horizon ..).mp (sustained_finite h (i+1)) i (Nat.lt_succ_self _)
    rwa [Nat.zero_add] at p
  intro h
  apply pulse_coinduction (P := fun x => ∃ n, x = some (a,n)) _ ⟨0,rfl⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨_,⟨h n,rfl⟩,n+1,rfl⟩

theorem fork_full (P : B → Tests) :
    sustained (forkTest P) none ↔ ∃ a, ∀ n, P a n := by
  rw [sustained_step]
  exact ⟨fun ⟨_,⟨a,e⟩,q⟩ => ⟨a,(remains ..).mp (e ▸ q)⟩,
    fun ⟨a,h⟩ => ⟨_,⟨a,rfl⟩,(remains ..).mpr h⟩⟩

theorem countable_fork :
    ∃ r : Lane Nat → Lane Nat → Prop,
      (∀ x y, r x y ∨ ¬r x y) ∧ FinitePass (emits r) pulse Eq 1 none () ∧ ¬sustained r none := by
  let P := fun i j : Nat => j < i
  refine ⟨forkTest P,?_,(fork_finite _).mpr (fun n => ⟨n,fun _ l => l⟩),?_⟩
  · rintro (_|⟨a,i⟩) y
    · cases y with
      | none => exact .inr (fun ⟨_,e⟩ => by contradiction)
      | some z =>
        rcases z with ⟨b,_|m⟩
        · exact .inl ⟨b,rfl⟩
        exact .inr (fun ⟨_,e⟩ => by cases e)
    change (i < a ∧ y = some (a,i+1)) ∨ ¬(i < a ∧ y = some (a,i+1))
    exact Decidable.em _
  intro h
  obtain ⟨a,f⟩ := (fork_full _).mp h
  exact Nat.lt_irrefl a (f a)

end OathKernel
