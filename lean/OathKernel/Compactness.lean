import OathKernel.Pulses

/- A single binary choice suffices to attain the strength of the
   principle for all finite bases, even with no silent moves, no exits
   and just one target state. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def delay (P : Tests) : Tests
  | 0 => True
  | n+1 => P n

def StableClass (C : TestClass) := Disjunctive C ∧ ∀ P, C P → C (delay P)

theorem general_stable : StableClass General :=
  ⟨general_class,fun _ _ => True.intro⟩

theorem detachable_stable : StableClass Detachable := by
  refine ⟨detachable_class,?_⟩
  rintro P ⟨f,e⟩
  refine ⟨fun n => match n with | 0 => true | j+1 => f j,?_⟩
  intro n
  cases n
  · exact ⟨fun _ => rfl,fun _ => True.intro⟩
  exact e _

variable {C : TestClass} {P : Bool → Tests}

theorem branch_profile (h : ∀ a, Falls (P a)) (a : Bool) :
    profile (pulseTrial (forkTest P)) (here (some (a,0))) = delay (P a) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    apply propext
    rw [show profile _ _ (n+1) = survives (forkTest P) (n+1) (some (a,0)) from rfl,
        test_horizon,delay]
    simp only [Nat.zero_add]
    exact ⟨fun p => p n (Nat.lt_succ_self _),fun q j l => h a _ _ (Nat.le_of_lt_succ l) q⟩

theorem fork_basis (cl : StableClass C) (h : ∀ a, Falls (P a)) (defn : ∀ a, C (P a)) :
    BinaryBasis C (pulseTrial (forkTest P)) := by
  let G := pulseTrial (forkTest P)
  rintro ⟨x,⟨⟩,i⟩ u ⟨e,⟨⟩⟩ q
  have lt : i < 1 := (show G.step _ _ from u 1).1.1
  have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
  have eq : e = some () := q.1
  subst i e
  have someAt (n : Nat) : ∃ v, G.reply (here x) requestPulse v ∧ Horizon G n v :=
    (show G.step _ _ from u (n+1)).2 _ q
  cases x with
  | none =>
    let b := fun a : Bool => here (some (a,0))
    have good (a : Bool) : G.reply (here none) requestPulse (b a) ∧ C (profile G (b a)) := by
      refine ⟨pulse_reply.mpr ⟨_,⟨a,rfl⟩,rfl⟩,?_⟩
      rw [branch_profile h]
      exact cl.2 _ (defn a)
    refine ⟨[b false,b true],Nat.le_refl _,?_,?_⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|e
      · exact good _
      rw [List.mem_singleton.mp e]
      exact good _
    intro n
    obtain ⟨v,e,t⟩ := someAt n
    obtain ⟨_,⟨a,rfl⟩,rfl⟩ := pulse_reply.mp e
    exact ⟨b a,by cases a <;> simp,t⟩
  | some z =>
    rcases z with ⟨a,j⟩
    let v := here (some (a,j+1))
    have only (n : Nat) : G.reply (here (some (a,j))) requestPulse v ∧ Horizon G n v := by
      obtain ⟨w,e,t⟩ := someAt n
      obtain ⟨_,⟨b,rfl⟩,rfl⟩ := pulse_reply.mp e
      exact ⟨e,t⟩
    have eq : profile G v = fun _ => True :=
      funext (fun n => propext ⟨fun _ => True.intro,fun _ => (only n).2⟩)
    refine ⟨[v],Nat.le_succ 1,?_,fun n => ⟨v,List.mem_cons_self,(only n).2⟩⟩
    intro w m
    rw [List.mem_singleton.mp m]
    exact ⟨(only 0).1,eq.symm ▸ cl.1.top⟩

def FiniteLimit (C : TestClass) :=
  ∀ {X Y E O : Type} (S : System X E O) (T : System Y E O) (D : O → O → Prop) (k : Nat),
    FiniteBasis C (trial S T D k) → ∀ x y, FinitePass S T D k x y → Pass S T D k x y

def ForkLimit (C : TestClass) :=
  ∀ P : Bool → Tests, BinaryBasis C (pulseTrial (forkTest P)) →
    FinitePass (emits (forkTest P)) pulse Eq 1 none () → sustained (forkTest P) none

theorem FiniteLimit.fork (h : FiniteLimit C) : ForkLimit C :=
  fun _ b f => h _ _ _ _ b.finite _ _ f

theorem ForkLimit.select (h : ForkLimit C) (cl : StableClass C) : SelectsPair C := by
  intro U V u v hu hv all
  let p : Bool → Tests := fun b => if b then V else U
  have dec : ∀ a, C (p a) := by intro a; cases a; exact u; exact v
  have falls : ∀ a, Falls (p a) := by intro a; cases a; exact hu; exact hv
  have finite : FinitePass (emits (forkTest p)) pulse Eq 1 none () := by
    apply (fork_finite p).mpr
    intro n
    rcases all n with left|right
    · exact ⟨false,fun j l => hu _ _ (Nat.le_of_lt l) left⟩
    exact ⟨true,fun j l => hv _ _ (Nat.le_of_lt l) right⟩
  obtain ⟨b,g⟩ := (fork_full _).mp (h p (fork_basis cl falls dec) finite)
  cases b
  · exact .inl g
  exact .inr g

theorem SelectsPair.finite (h : SelectsPair C) (cl : Disjunctive C) : FiniteLimit C :=
  fun _ _ _ _ a _ _ f => f.complete (finite_limit cl h a)

theorem exact_principle (cl : StableClass C) :
    (FiniteLimit C ↔ SelectsPair C) ∧ (ForkLimit C ↔ SelectsPair C) :=
  ⟨⟨fun h => h.fork.select cl,fun p => p.finite cl.1⟩,
   ⟨fun h => h.select cl,fun p => FiniteLimit.fork (p.finite cl.1)⟩⟩

theorem general_limit :
    (FiniteLimit General ↔ CountableCD) ∧ (ForkLimit General ↔ CountableCD) := by
  rw [← constant_domain]
  exact exact_principle general_stable

theorem decidable_limit :
    (FiniteLimit Detachable ↔ LLPO) ∧ (ForkLimit Detachable ↔ LLPO) := by
  rw [← binary_omniscience]
  exact exact_principle detachable_stable

/- The regularity hypothesis is on the raw guards. The converse already
   follows by testing sources whose guards have explicit Boolean tests. -/
def BinaryLimit :=
  ∀ f : Bool → Nat → Bool, let p := fun a i => f a i = true
    FinitePass (emits (forkTest p)) pulse Eq 1 none () → sustained (forkTest p) none

theorem binary_limit : BinaryLimit ↔ LLPO := by
  constructor
  · intro l
    apply binary_omniscience.mp
    rintro U V ⟨f,e⟩ ⟨g,b⟩ hu hv h
    let t := fun a : Bool => if a then g else f
    have u : FinitePass (emits (forkTest (fun a i => t a i = true))) pulse Eq 1 none () := by
      apply (fork_finite _).mpr
      intro n
      rcases h n with p|p
      · exact ⟨false,fun j y => (e j).mp (hu _ _ (Nat.le_of_lt y) p)⟩
      exact ⟨true,fun j y => (b j).mp (hv _ _ (Nat.le_of_lt y) p)⟩
    obtain ⟨a,ok⟩ := (fork_full _).mp (l t u)
    cases a
    · exact .inl (fun j => (e j).mpr (ok j))
    exact .inr (fun j => (b j).mpr (ok j))
  intro l f p finite
  apply (fork_full p).mpr
  have disjoint : ¬((∃ i, (!f false i) = true) ∧ (∃ i, (!f true i) = true)) := by
    rintro ⟨⟨i,u⟩,⟨j,v⟩⟩
    obtain ⟨a,q⟩ := (fork_finite p).mp finite (max i j + 1)
    cases a with
    | false =>
      have e : f false i = true := q _ (Nat.lt_succ_of_le (Nat.le_max_left ..))
      rw [e] at u; contradiction
    | true =>
      have e : f true j = true := q _ (Nat.lt_succ_of_le (Nat.le_max_right ..))
      rw [e] at v; contradiction
  have pos (b : Bool) : (!b) = false → b = true := by cases b <;> decide
  rcases l _ _ disjoint with z|z
  · exact ⟨false,fun n => pos _ (z n)⟩
  exact ⟨true,fun n => pos _ (z n)⟩

end OathKernel
