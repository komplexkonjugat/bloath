import OathKernel.Survey

/- The order of the three quantifiers is the only difference between
   the observations at this fixed binary machine. The selector extracted
   below reads one position of the strategy for each selected bit. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev ReplyTree := List Bool → Survey × Nat
def CorrectTree (f : Signals) (g : ReplyTree) :=
  g [] = firstIndex ∧ ∀ w b, EmitsOne (surveySystem f) (g w) b (g (b::w))

def asked (i : Nat) := true :: List.replicate i false
def chosen (g : ReplyTree) (i : Nat) : Bool :=
  match (g (false :: asked i)).1.2 with
  | some (.guess b) => b
  | _ => false

def GoodAt (p : Nat → Bool → Prop) : Survey → Prop
  | (i,some (.guess b)) | (i,some (.track b _)) => p i b
  | _ => True

def soundChoice (f : Signals) (i : Nat) (b : Bool) := ∀ n, f i b n = true
def Compatible (f : Signals) := ∀ i, ∃ b, soundChoice f i b
def Selects (f : Signals) (w : Nat → Bool) := ∀ i, soundChoice f i (w i)

variable {f : Signals} {i j n : Nat} {b : Bool} {v : Nat → Bool} {g : ReplyTree}

theorem CorrectTree.step (p : CorrectTree f g) (w : List Bool) (b : Bool) :
    survey f (g w).1 b (g (b::w)).1 := by
  obtain ⟨_,u⟩ := p.2 w b
  exact (survey_presents f).edge u

theorem CorrectTree.atIndex (p : CorrectTree f g) (i : Nat) :
    (g (List.replicate i false)).1 = looking i := by
  induction i with
  | zero => rw [List.replicate_zero,p.1]; rfl
  | succ i ih =>
    rw [List.replicate_succ]
    have a := p.step (List.replicate i false) false
    rw [ih] at a
    exact a

theorem CorrectTree.atRow (p : CorrectTree f g) (i : Nat) :
    (g (asked i)).1 = taking i .start := by
  have a := p.step (List.replicate i false) true
  rw [p.atIndex] at a
  exact a

theorem CorrectTree.selected (p : CorrectTree f g) (i : Nat) :
    (g (false :: asked i)).1 = taking i (.guess (chosen g i)) := by
  have a := p.step (asked i) false
  rw [p.atRow] at a
  obtain ⟨_,e,t⟩ := a
  obtain ⟨_,rfl⟩ := switch_start.mp e
  rw [chosen,t]
  rfl

theorem CorrectTree.selects (p : CorrectTree f g) : Selects f (chosen g) := by
  have won (w : List Bool) : Win (survey f) (g w).1 := by
    refine win_by (P := fun y => ∃ w, y = (g w).1) ?_ ⟨w,rfl⟩
    rintro _ ⟨l,rfl⟩ b
    exact ⟨_,p.step l b,_,rfl⟩
  intro i n
  have q := won (false :: asked i)
  rw [p.selected] at q
  have r := (survey_rounds f i (n+2) _).mp (Viable.all q _)
  exact (switch_play ..).mp r n (Nat.lt_succ_self _)

/- A total function is specified even on losing positions, where its
   answer is irrelevant. Only tagged guesses and tests of the selected
   branch are reachable from the starting state. -/
def decideRow (a : Bool) : Switch → Bool → Switch
  | .start, false => .guess a
  | x, b => mainReply x b

def decideSurvey (v : Nat → Bool) : Survey → Bool → Survey
  | (i,none), b => askIndex i b
  | (i,some x), b => taking i (decideRow (v i) x b)

theorem choose_here (x : Survey) (h : GoodAt (soundChoice f) x)
    (b : Bool) (good : soundChoice f x.1 (v x.1)) :
    survey f x b (decideSurvey v x b) ∧ GoodAt (soundChoice f) (decideSurvey v x b) := by
  rcases x with ⟨i,_|(_|a|⟨a,n⟩|_)⟩
  · cases b <;> exact ⟨rfl,True.intro⟩
  · cases b
    · exact ⟨⟨_,switch_start.mpr ⟨_,rfl⟩,rfl⟩,good⟩
    exact ⟨⟨_,.inl ⟨True.intro,rfl⟩,rfl⟩,True.intro⟩
  · refine ⟨⟨_,switch_guess.mpr rfl,rfl⟩,?_⟩
    change GoodAt (soundChoice f) (taking i (mainReply (.guess a) b))
    rw [mainReply]
    split
    · exact True.intro
    exact h
  · exact ⟨⟨_,switch_track.mpr ⟨h n,rfl⟩,rfl⟩,h⟩
  exact ⟨⟨_,.inl ⟨True.intro,rfl⟩,rfl⟩,True.intro⟩

def withChoices (v : Nat → Bool) : ReplyTree :=
  fun w => (responses (decideSurvey v) (looking 0) w,0)

theorem withChoices_correct (h : Selects f v) : CorrectTree f (withChoices v) := by
  refine ⟨rfl,fun w b => ?_⟩
  have good : GoodAt (soundChoice f) (responses (decideSurvey v) (looking 0) w) := by
    induction w with
    | nil => exact True.intro
    | cons a _ ih => exact (choose_here _ ih a (h _)).2
  exact (survey_presents f).path (choose_here _ good b (h _)).1

theorem survey_strategy (f : Signals) :
    Responds (surveySystem f) firstIndex ↔ ∃ v, Selects f v :=
  ⟨fun ⟨g,p⟩ => ⟨_,CorrectTree.selects (g := g) p⟩,
    fun ⟨_,h⟩ => ⟨_,withChoices_correct h⟩⟩

theorem survey_answer (f : Signals) :
    Answers (surveySystem f) firstIndex ↔ Compatible f := by
  refine ((survey_presents f).exact _).trans ?_
  constructor
  · intro h i
    have indices (j : Nat) : Win (survey f) (looking j) := by
      induction j with
      | zero => exact h
      | succ j ih =>
        obtain ⟨_,rfl,q⟩ := win_step.mp ih false
        exact q
    obtain ⟨_,rfl,q⟩ := win_step.mp (indices i) true
    obtain ⟨_,⟨_,h,rfl⟩,win⟩ := win_step.mp q false
    obtain ⟨b,rfl⟩ := switch_start.mp h
    exact ⟨b,fun n => (switch_play ..).mp
      ((survey_rounds f i (n+2) _).mp (Viable.all win _)) n (Nat.lt_succ_self _)⟩
  intro h
  refine win_by (P := GoodAt (soundChoice f)) ?_ True.intro
  intro x a b
  obtain ⟨u,t⟩ := h x.1
  exact ⟨_,choose_here (v := fun _ => u) x a b t⟩

theorem survey_horizons (f : Signals) :
    FinitePass (surveySystem f) broadcast Eq 1 firstIndex () ↔ OpenRows f := by
  refine ⟨fun h => ?_,fun p => (survey_all p).finite⟩
  have indices (i n : Nat) : Plays (survey f) n (looking i) := by
    induction i generalizing n with
    | zero => exact ((survey_presents f).tried n _).mp (h n)
    | succ i ih =>
      obtain ⟨_,rfl,q⟩ := plays_step.mp (ih (n+1)) false
      exact q
  intro i
  apply (switch_finite (rowTest f i)).mp
  intro n
  obtain ⟨_,rfl,q⟩ := plays_step.mp (indices i (n+1)) true
  exact ((switch_presents _).tried _ _).mpr ((survey_rounds f i n .start).mp q)

theorem survey_exact (f : Signals) :
    (FinitePass (surveySystem f) broadcast Eq 1 firstIndex () ↔ OpenRows f) ∧
      (Answers (surveySystem f) firstIndex ↔ Compatible f) ∧
      (Responds (surveySystem f) firstIndex ↔ ∃ v, Selects f v) :=
  ⟨survey_horizons f,survey_answer f,survey_strategy f⟩

theorem SingleReplies.parallel (h : SingleReplies) : ParallelLLPO :=
  fun f p => (survey_strategy f).mp
    (h surveyIndex _ _ (survey_listed f) (survey_two f) (survey_all p))

theorem one_lookahead (s t : Nat → Bool) (n : Nat) (e : ∀ i, i ≤ n → s i = t i) :
    anticipate s n = anticipate t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anticipate,anticipate,ih (fun _ l => e _ (Nat.le_succ_of_le l)),
      e n (Nat.le_succ n),e (n+1) (Nat.le_refl _)]

end OathKernel
