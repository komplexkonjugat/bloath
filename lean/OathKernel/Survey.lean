import OathKernel.Resolvers

/- A single starting state. After i false challenges a true challenge
   asks for row i. A resolver must answer all these histories, although
   any one run ever sees at most one row. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Survey := Nat × Option Switch
def looking (i : Nat) : Survey := (i,none)
def taking (i : Nat) (x : Switch) : Survey := (i,some x)
def rowTest (f : Signals) (i : Nat) (b : Bool) (n : Nat) := f i b n = true
def askIndex (i : Nat) (b : Bool) := if b then taking i .start else looking (i+1)

def survey (f : Signals) : Board Survey Bool
  | (i,none), b, y => y = askIndex i b
  | (i,some x), b, y => ∃ z, branching (rowTest f i) x b z ∧ y = taking i z

def proposed : Survey → Nat → Bool × Survey
  | (i,none), j => (slotLabel j,askIndex i (slotLabel j))
  | (i,some x), j => ((proposal x j).1,taking i (proposal x j).2)

def proposes (f : Signals) : Survey → Nat → Bool
  | (_,none), j => decide (j < 2)
  | (i,some x), j => (decide (j < 2) && x.test (f i)) || (decide (j = 2) && x.initial)

variable {f : Signals} {i j n : Nat} {b : Bool} {x : Switch} {y : Survey}

theorem proposes_local (f : Signals) (i : Nat) (x : Switch) (j : Nat) :
    proposes f (taking i x) j = true ↔ enabled (rowTest f i) x j := by
  have t : x.test (f i) = true ↔ x.allows (rowTest f i) := by
    cases x <;> first | exact .rfl | exact ⟨fun _ => True.intro,fun _ => rfl⟩
  have h : x.initial = true ↔ x = .start := by cases x <;> simp [Switch.initial]
  simp only [taking,proposes,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,t,h,enabled]

def surveySchedule (f : Signals) : Schedule Survey where
  rotate _ i := i < 2
  offer x i b y := proposes f x i = true ∧ (b,y) = proposed x i
  reaches := by
    rintro ⟨i,_|x⟩ j b y ⟨t,_⟩ k lt
    · exact Nat.lt_trans lt (of_decide_eq_true t)
    rcases (proposes_local f i x j).mp t with ⟨e,_⟩|⟨rfl,_⟩
    · exact Nat.lt_trans lt e
    exact lt
  unique a b := Prod.mk.inj (a.2.trans b.2.symm)

theorem survey_presents (f : Signals) : (surveySchedule f).presents (survey f) := by
  rintro ⟨i,_|x⟩ b y
  · constructor
    · rintro ⟨j,_,e⟩
      rw [proposed] at e
      cases e
      rfl
    rintro rfl
    cases b
    · exact ⟨0,rfl,rfl⟩
    exact ⟨1,rfl,rfl⟩
  constructor
  · rintro ⟨j,t,e⟩
    rw [proposed] at e
    cases e
    exact ⟨_,(switch_presents _ ..).mp ⟨j,(proposes_local ..).mp t,rfl⟩,rfl⟩
  rintro ⟨z,h,rfl⟩
  obtain ⟨j,t,e⟩ := (switch_presents _ ..).mpr h
  exact ⟨j,(proposes_local ..).mpr t,by rw [proposed,← e]⟩

def surveySystem (f : Signals) := (surveySchedule f).raw
def firstIndex := (looking 0,0)

theorem survey_two (f : Signals) : TwoSilent (surveySystem f) := by
  rintro ⟨x,i⟩ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨l,_⟩
  exact Nat.not_lt_of_ge (Nat.le_add_left 2 i) l

theorem survey_listed (f : Signals) : Listed (surveySystem f) := by
  let g := fun (z : Survey × Nat) (o : Option Bool) => match o with
    | none => if z.2 < 2 then [(z.1,z.2+1)] else []
    | some b =>
      let r := proposed z.1 z.2
      if proposes f z.1 z.2 = true ∧ b = r.1 then [(r.2,0)] else []
  have mem (A : Prop) [Decidable A] (y z : Survey × Nat) :
      y ∈ (if A then [z] else []) ↔ A ∧ y = z := by
    by_cases t : A <;> simp [t]
  refine ⟨g,?_⟩
  rintro ⟨x,i⟩ (_|b) ⟨y,k⟩
  · exact mem _ _ _
  simp only [g,mem,surveySystem,Schedule.raw,surveySchedule,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,t⟩,p,q⟩
    exact ⟨⟨r,Prod.ext t p⟩,q⟩
  rintro ⟨⟨r,t⟩,q⟩
  exact ⟨⟨r,congrArg Prod.fst t⟩,congrArg Prod.snd t,q⟩

def indexLocal : Indexing (Option Switch) where
  put x := match x with
    | none => 0
    | some .start => 1
    | some .free => 2
    | some (.guess b) => indexBool.put b + 3
    | some (.track b n) => pairIndex (indexBool.put b) n + 5
  get i := match i with
    | 0 => none
    | 1 => some .start
    | 2 => some .free
    | 3 => some (.guess true)
    | 4 => some (.guess false)
    | n+5 => some (.track (indexBool.get (diagPair n).1) (diagPair n).2)
  ok := by
    rintro (_|(_|b|⟨_,_⟩|_)) <;> first | rfl | solve | cases b <;> rfl | simp only [pair_inverse,indexBool.ok]

def surveyIndex := (indexNat.prod indexLocal).prod indexNat

theorem survey_rounds (f : Signals) (i n : Nat) (x : Switch) :
    Plays (survey f) n (taking i x) ↔ Plays (branching (rowTest f i)) n x := by
  induction n generalizing x with
  | zero => exact .rfl
  | succ n ih =>
    rw [plays_step,plays_step]
    constructor
    · intro h a
      obtain ⟨_,⟨_,t,rfl⟩,p⟩ := h a
      exact ⟨_,t,(ih _).mp p⟩
    intro h a
    obtain ⟨_,t,p⟩ := h a
    exact ⟨_,⟨_,t,rfl⟩,(ih _).mpr p⟩

theorem survey_finite (h : OpenRows f) (n i : Nat) : Plays (survey f) n (looking i) := by
  induction n generalizing i with
  | zero => exact True.intro
  | succ n ih =>
    apply plays_step.mpr
    intro b
    refine ⟨askIndex i b,rfl,?_⟩
    cases b
    · exact ih _
    have t := (switch_finite (rowTest f i)).mpr (h i)
    exact (survey_rounds f i n .start).mpr
      (((switch_presents (rowTest f i)).tried n .start).mp (t n))

/- A selected off-line run even without a resolver. The first
   prediction only inspects the next challenge. -/
def anticipate (s : Nat → Bool) : Nat → Survey
  | 0 => looking 0
  | n+1 =>
    match anticipate s n with
    | (i,none) => askIndex i (s n)
    | (i,some .start) => taking i (if s n then .free else .guess (s (n+1)))
    | (i,some _) => taking i .free

theorem anticipate_good (s : Nat → Bool) (n : Nat) :
    (∃ i, anticipate s n = looking i) ∨ (∃ i, anticipate s n = taking i .start) ∨
      (∃ i, anticipate s n = taking i (.guess (s n))) ∨ ∃ i, anticipate s n = taking i .free := by
  induction n with
  | zero => exact .inl ⟨0,rfl⟩
  | succ n ih =>
    rw [anticipate]
    rcases ih with ⟨i,h⟩|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩ <;> rw [h]
    · cases s n
      · exact .inl ⟨_,rfl⟩
      exact .inr (.inl ⟨_,rfl⟩)
    · cases s n
      · exact .inr (.inr (.inl ⟨_,rfl⟩))
      exact .inr (.inr (.inr ⟨_,rfl⟩))
    · exact .inr (.inr (.inr ⟨_,rfl⟩))
    exact .inr (.inr (.inr ⟨_,rfl⟩))

theorem anticipate_hop (f : Signals) (s : Nat → Bool) (n : Nat) :
    survey f (anticipate s n) (s n) (anticipate s (n+1)) := by
  rw [anticipate]
  rcases anticipate_good s n with ⟨i,h⟩|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩ <;> rw [h]
  · rfl
  · cases s n
    · exact ⟨_,switch_start.mpr ⟨s (n+1),rfl⟩,rfl⟩
    exact ⟨_,.inl ⟨True.intro,rfl⟩,rfl⟩
  · exact ⟨.free,switch_guess.mpr (by rw [mainReply,ite_eq_left rfl]),rfl⟩
  exact ⟨_,.inl ⟨True.intro,rfl⟩,rfl⟩

theorem anticipate_run (f : Signals) (s : Nat → Bool) :
    ∀ n, EmitsOne (surveySystem f) (anticipate s n,0) (s n) (anticipate s (n+1),0) :=
  fun n => (survey_presents f).path (anticipate_hop f s n)

theorem survey_all (h : OpenRows f) : AllObservations (surveySystem f) firstIndex := by
  have run (s : Nat → Bool) : Streams (surveySystem f) firstIndex s := by
    refine ⟨fun i x => x = (anticipate s i,0),rfl,?_⟩
    rintro i _ rfl
    obtain ⟨_,p⟩ := anticipate_run f s i
    exact ⟨_,_,p,rfl⟩
  refine ⟨Schedule.binary _,fun _ => True.intro,?_,fun n =>
    ((survey_presents f).tried n _).mpr (survey_finite h _ _)⟩
  constructor
  · intro w o _
    obtain ⟨_,_,p⟩ := stream_prefix w (run _)
    exact ⟨o,⟨_,_,p,True.intro⟩,rfl⟩
  · exact fun _ _ _ _ _ => .inl ⟨(),True.intro⟩
  · exact fun k => (stream_never_stops (run (fun _ => false)) k).elim
  · exact fun _ _ _ _ k => (broadcast_visible k).elim
  exact fun a _ => run a

end OathKernel
