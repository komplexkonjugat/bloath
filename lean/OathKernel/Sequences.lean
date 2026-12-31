import OathKernel.Horizons

/- The test for an answer says whether it survives the next n rounds.
   The extra logical principle depends on which tests are available. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Tests := Nat → Prop
abbrev TestClass := Tests → Prop
def Falls (P : Tests) := ∀ n m, n ≤ m → P m → P n
def SelectsPair (C : TestClass) := ∀ P Q, C P → C Q → Falls P → Falls Q →
  (∀ n, P n ∨ Q n) → (∀ n, P n) ∨ ∀ n, Q n

def General : TestClass := fun _ => True
def Detachable : TestClass := fun P => ∃ f : Nat → Bool, ∀ n, P n ↔ f n = true

structure Disjunctive (C : TestClass) : Prop where
  bot : C (fun _ => False)
  top : C (fun _ => True)
  either : ∀ {P Q}, C P → C Q → C (fun n => P n ∨ Q n)

theorem general_class : Disjunctive General :=
  ⟨True.intro,True.intro,fun _ _ => True.intro⟩

theorem detachable_class : Disjunctive Detachable := by
  refine ⟨⟨fun _ => false,by simp⟩,⟨fun _ => true,by simp⟩,?_⟩
  rintro P Q ⟨f,e⟩ ⟨g,h⟩
  exact ⟨fun n => f n || g n,fun n => by simp only [e,h,Bool.or_eq_true]⟩

/- Countable constant domains and the simply existential De Morgan
   principle (LLPO). They are propositions throughout this development. -/
def CountableCD := ∀ P : Prop, ∀ Q : Tests, (∀ n, P ∨ Q n) → P ∨ ∀ n, Q n
def LLPO := ∀ f g : Nat → Bool, ¬((∃ n, f n = true) ∧ (∃ n, g n = true)) →
  (∀ n, f n = false) ∨ ∀ n, g n = false

def Through (P : Tests) (n : Nat) := ∀ i, i ≤ n → P i

variable {P Q : Tests} {C : TestClass}

theorem through_falls (P : Tests) : Falls (Through P) :=
  fun _ _ le a i b => a i (Nat.le_trans b le)

theorem through_all (P : Tests) : (∀ n, Through P n) ↔ ∀ n, P n :=
  ⟨fun h n => h n n (Nat.le_refl _),fun f _ i _ => f i⟩

theorem through_or {A : Prop} (p : ∀ n, A ∨ P n) : ∀ n, A ∨ Through P n := by
  intro n
  induction n with
  | zero =>
    exact (p 0).imp_right (fun b i h => (Nat.eq_zero_of_le_zero h).symm ▸ b)
  | succ n ih =>
    rcases ih with a|h
    · exact .inl a
    rcases p (n+1) with a|b
    · exact .inl a
    right
    intro i le
    rcases Nat.lt_or_eq_of_le le with l|rfl
    · exact h i (Nat.le_of_lt_succ l)
    exact b

theorem constant_domain : SelectsPair General ↔ CountableCD := by
  constructor
  · intro h A P p
    exact (h (fun _ => A) (Through P) True.intro True.intro (fun _ _ _ a => a)
      (through_falls _) (through_or p)).imp (fun a => a 0) (through_all _).mp
  intro h P Q _ _ left right all
  have every (n m : Nat) : P n ∨ Q m :=
    (all (max n m)).imp (left _ _ (Nat.le_max_left ..)) (right _ _ (Nat.le_max_right ..))
  exact (h (∀ m, Q m) P (fun n => (h (P n) Q (every n)).symm)).symm

theorem through_test (f : Nat → Bool) : Detachable (Through (fun i => f i = false)) := by
  refine ⟨fun n => (List.range (n+1)).all (fun i => !f i),fun n => ?_⟩
  simp only [Through,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.not_eq_true']

theorem through_cases (f : Nat → Bool) (n : Nat) :
    Through (fun i => f i = false) n ∨ ∃ i, f i = true := by
  cases h : (List.range (n+1)).any f with
  | true =>
    obtain ⟨i,_,e⟩ := List.any_eq_true.mp h
    exact .inr ⟨i,e⟩
  | false =>
    left
    intro i le
    cases e : f i with
    | false => rfl
    | true =>
      have a : (List.range (n+1)).any f = true :=
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le le),e⟩
      rw [h] at a
      contradiction

theorem binary_omniscience : SelectsPair Detachable ↔ LLPO := by
  constructor
  · intro h f g notBoth
    have all (n : Nat) : Through (fun i => f i = false) n ∨ Through (fun i => g i = false) n := by
      rcases through_cases f n with p|p
      · exact .inl p
      exact .inr ((through_cases g n).resolve_right (fun q => notBoth ⟨p,q⟩))
    exact (h _ _ (through_test f) (through_test g) (through_falls _) (through_falls _) all).imp
      (through_all _).mp (through_all _).mp
  rintro h P Q ⟨f,e⟩ ⟨g,t⟩ left right all
  have sep : ¬((∃ n, (!f n) = true) ∧ (∃ n, (!g n) = true)) := by
    rintro ⟨⟨n,a⟩,⟨m,b⟩⟩
    rcases all (max n m) with l | r
    · rw [(e n).mp (left _ _ (Nat.le_max_left ..) l)] at a; contradiction
    rw [(t m).mp (right _ _ (Nat.le_max_right ..) r)] at b; contradiction
  have pos (b : Bool) : (!b) = false → b = true := by cases b <;> decide
  rcases h _ _ sep with u|u
  · exact .inl (fun n => (e n).mpr (pos _ (u n)))
  exact .inr (fun n => (t n).mpr (pos _ (u n)))

variable {Z A : Type} {G : Trial Z A} {l : List Z} {f : Z → Tests}

def offered (l : List Z) (f : Z → Tests) (n : Nat) := ∃ w ∈ l, f w n

theorem Disjunctive.listed (cl : Disjunctive C) (ok : ∀ w ∈ l, C (f w)) :
    C (offered l f) := by
  induction l with
  | nil =>
    have eq : offered ([] : List Z) f = fun _ => False := by funext; simp [offered]
    rw [eq]; exact cl.bot
  | cons w t ih =>
    have eq : offered (w::t) f = fun n => f w n ∨ offered t f n := by funext; simp [offered]
    rw [eq]
    exact cl.either (ok _ List.mem_cons_self) (ih (fun _ m => ok _ (.tail _ m)))

theorem select_list (cl : Disjunctive C) (pick : SelectsPair C) (dec : ∀ w ∈ l, C (f w))
    (falls : ∀ w, Falls (f w)) (all : ∀ n, offered l f n) :
    ∃ w ∈ l, ∀ n, f w n := by
  induction l with
  | nil => obtain ⟨_,h,_⟩ := all 0; contradiction
  | cons w t ih =>
    have tail : ∀ v ∈ t, C (f v) := fun _ m => dec _ (.tail _ m)
    have some : ∀ n, f w n ∨ offered t f n := by simpa [offered] using all
    have smaller : Falls (offered t f) := by
      rintro n m le ⟨v,h,a⟩
      exact ⟨v,h,falls v n m le a⟩
    rcases pick _ _ (dec _ List.mem_cons_self) (cl.listed tail) (falls w) smaller some with h|h
    · exact ⟨w,List.mem_cons_self,h⟩
    obtain ⟨v,a,b⟩ := ih tail h
    exact ⟨v,.tail _ a,b⟩

def profile (G : Trial Z A) (w : Z) := fun n => Horizon G n w

/- Only lists cofinal for the approximants are required. The lists may
   depend on the position and question, but must work for all horizons. -/
def Basis (C : TestClass) (G : Trial Z A) (z : Z) (a : A) (l : List Z) :=
  (∀ w ∈ l, G.reply z a w ∧ C (profile G w)) ∧ ∀ n, offered l (profile G) n

def FiniteBasis (C : TestClass) (G : Trial Z A) :=
  ∀ z, Unbounded G z → ∀ a, G.ask z a → ∃ l, Basis C G z a l

def BinaryBasis (C : TestClass) (G : Trial Z A) :=
  ∀ z, Unbounded G z → ∀ a, G.ask z a → ∃ l, l.length ≤ 2 ∧ Basis C G z a l

theorem BinaryBasis.finite (h : BinaryBasis C G) : FiniteBasis C G := by
  intro z u a q
  obtain ⟨l,_,e⟩ := h z u a q
  exact ⟨l,e⟩

theorem image_basis (h : ∀ z a, G.ask z a → ∃ l : List Z, ∀ w, w ∈ l ↔ G.reply z a w)
    (d : ∀ w, C (profile G w)) : FiniteBasis C G := by
  intro z u a q
  obtain ⟨l,e⟩ := h z a q
  refine ⟨l,fun w m => ⟨(e w).mp m,d w⟩,fun n => ?_⟩
  obtain ⟨w,r,b⟩ := (show G.step _ _ from u (n+1)).2 a q
  exact ⟨w,(e w).mpr r,b⟩

theorem finite_limit (cl : Disjunctive C) (pick : SelectsPair C) (h : FiniteBasis C G) :
    ExactLimit G := by
  apply (exact_limit G).mpr
  intro z u a q
  obtain ⟨l,d,f⟩ := h z u a q
  obtain ⟨w,m,b⟩ := select_list cl pick (fun w e => (d w e).2)
    (fun _ _ _ le r => Horizon.shorten le r) f
  exact ⟨w,(d _ m).1,b⟩

end OathKernel
