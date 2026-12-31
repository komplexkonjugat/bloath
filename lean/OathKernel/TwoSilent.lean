import OathKernel.SilentSharp
import OathKernel.Forecast

/- The first false event has two possible replies. Either reply can
   guess the second event, but against arbitrary future events its
   unguessed continuation must pass all the tests of the chosen row. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

inductive Switch where
  | start
  | guess (a : Bool)
  | track (a : Bool) (n : Nat)
  | free

def mainReply : Switch → Bool → Switch
  | .start, true => .free
  | .start, false => .guess false
  | .guess a, b => if b = a then .free else .track a 0
  | .track a i, _ => .track a (i+1)
  | .free, _ => .free

def Switch.allows (P : Bool → Tests) : Switch → Prop
  | .track a i => P a i
  | _ => True

def branching (P : Bool → Tests) : Board Switch Bool :=
  fun x b y => (Switch.allows P x ∧ y = mainReply x b) ∨
    (x = .start ∧ b = false ∧ y = .guess true)

def slotLabel (i : Nat) := decide (i = 1)
def proposal (x : Switch) (i : Nat) :=
  if i = 2 then (false, Switch.guess true) else (slotLabel i,mainReply x (slotLabel i))
def enabled (P : Bool → Tests) (x : Switch) (i : Nat) :=
  (i < 2 ∧ Switch.allows P x) ∨ (i = 2 ∧ x = .start)

def switchSchedule (P : Bool → Tests) : Schedule Switch where
  rotate _ i := i < 2
  offer x i b y := enabled P x i ∧ (b,y) = proposal x i
  reaches := by
    rintro x i b y ⟨(⟨t,_⟩|⟨rfl,_⟩),_⟩ j l
    · exact Nat.lt_trans l t
    exact l
  unique a b := Prod.mk.inj (a.2.trans b.2.symm)

variable {P : Bool → Tests} {x y : Switch} {a b : Bool} {n i : Nat}

theorem switch_presents (P : Bool → Tests) : (switchSchedule P).presents (branching P) := by
  intro x b y
  constructor
  · rintro ⟨i,⟨l,h⟩|⟨rfl,rfl⟩,e⟩
    · rw [proposal,ite_eq_right (Nat.ne_of_lt l)] at e
      cases e
      exact .inl ⟨h,rfl⟩
    cases e
    exact .inr ⟨rfl,rfl,rfl⟩
  rintro (⟨h,rfl⟩|⟨rfl,rfl,rfl⟩)
  · cases b with
    | false => exact ⟨0,.inl ⟨by decide,h⟩,rfl⟩
    | true => exact ⟨1,.inl ⟨by decide,h⟩,rfl⟩
  exact ⟨2,.inr ⟨rfl,rfl⟩,rfl⟩

theorem switch_two (P : Bool → Tests) : TwoSilent (switchSchedule P).raw := by
  rintro ⟨x,i⟩ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨l,_⟩
  exact Nat.not_lt_of_ge (Nat.le_add_left 2 i) l

def Switch.test (t : Bool → Nat → Bool) : Switch → Bool
  | .track a n => t a n
  | _ => true

def Switch.initial : Switch → Bool
  | .start => true
  | _ => false

def switchTurns (t : Bool → Nat → Bool) (z : Switch × Nat) (o : Option Bool) :=
  match o with
  | none => if z.2 < 2 then [(z.1,z.2+1)] else []
  | some b =>
    let r := proposal z.1 z.2
    if ((z.2 < 2 ∧ z.1.test t = true) ∨ (z.2 = 2 ∧ z.1.initial = true)) ∧ b = r.1
      then [(r.2,0)] else []

theorem switch_raw {t : Bool → Nat → Bool} (d : ∀ a i, P a i ↔ t a i = true) :
    ListsTurns (switchSchedule P).raw (switchTurns t) := by
  have e (x : Switch) : Switch.allows P x ↔ x.test t = true := by
    cases x with
    | track a n => exact d a n
    | _ => exact ⟨fun _ => rfl,fun _ => True.intro⟩
  have j (x : Switch) : x = .start ↔ x.initial = true := by cases x <;> simp [Switch.initial]
  have mem (A : Prop) [Decidable A] (y z : Switch × Nat) :
      y ∈ (if A then [z] else []) ↔ A ∧ y = z := by
    by_cases t : A <;> simp [t]
  rintro ⟨x,i⟩ (_|b) ⟨y,k⟩
  · exact mem _ _ _
  simp only [switchTurns,mem,Schedule.raw,switchSchedule,enabled,e,j,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r,t⟩,p,q⟩
    exact ⟨⟨r,Prod.ext t p⟩,q⟩
  rintro ⟨⟨r,t⟩,q⟩
  exact ⟨⟨r,congrArg Prod.fst t⟩,congrArg Prod.snd t,q⟩

theorem switch_lists (d : ∀ a, Detachable (P a)) :
    ∃ f, ListsTurns (switchSchedule P).raw f := by
  obtain ⟨g,u⟩ := d false
  obtain ⟨h,v⟩ := d true
  refine ⟨switchTurns (fun b => if b then h else g),switch_raw ?_⟩
  intro a
  cases a; exact u; exact v

theorem switch_track : branching P (.track a i) b y ↔ P a i ∧ y = .track a (i+1) := by
  exact ⟨fun h => h.resolve_right (fun ⟨e,_⟩ => by contradiction),Or.inl⟩

theorem switch_guess : branching P (.guess a) b y ↔ y = mainReply (.guess a) b := by
  exact ⟨fun h => (h.resolve_right (fun ⟨e,_⟩ => by contradiction)).2,
    fun t => .inl ⟨True.intro,t⟩⟩

theorem switch_start : branching P .start false y ↔ ∃ a, y = .guess a := by
  constructor
  · rintro (⟨_,rfl⟩|⟨_,_,rfl⟩)
    · exact ⟨false,rfl⟩
    exact ⟨true,rfl⟩
  rintro ⟨a,rfl⟩
  cases a
  · exact .inl ⟨True.intro,rfl⟩
  exact .inr ⟨rfl,rfl,rfl⟩

theorem switch_free (P : Bool → Tests) : Win (branching P) .free := by
  refine win_by (P := fun x => x = .free) ?_ rfl
  rintro _ rfl b
  exact ⟨_,.inl ⟨True.intro,rfl⟩,rfl⟩

theorem switch_rounds (P : Bool → Tests) (n i : Nat) (a : Bool) :
    Plays (branching P) n (.track a i) ↔ survives (forkTest P) n (some (a,i)) := by
  induction n generalizing i with
  | zero => exact .rfl
  | succ n ih =>
    rw [plays_step,survives_step]
    constructor
    · intro h
      obtain ⟨_,p,q⟩ := h false
      obtain ⟨g,rfl⟩ := switch_track.mp p
      exact ⟨_,⟨g,rfl⟩,(ih _).mp q⟩
    rintro ⟨_,⟨g,rfl⟩,q⟩ b
    exact ⟨_,switch_track.mpr ⟨g,rfl⟩,(ih _).mpr q⟩

theorem switch_unguessed (a : Bool) : mainReply (.guess a) (!a) = .track a 0 := by
  cases a <;> rfl

theorem switch_play (P : Bool → Tests) (n : Nat) (a : Bool) :
    Plays (branching P) (n+1) (.guess a) ↔ ∀ i, i < n → P a i := by
  rw [plays_step]
  have link := (switch_rounds P n 0 a).trans (test_horizon n 0)
  simp only [Nat.zero_add] at link
  constructor
  · intro h
    obtain ⟨_,r,t⟩ := h (!a)
    rw [switch_guess.mp r,switch_unguessed] at t
    exact link.mp t
  intro g b
  refine ⟨_,switch_guess.mpr rfl,?_⟩
  rw [mainReply]
  split
  · exact Viable.all (switch_free P) n
  exact link.mpr g

def startsHere : Switch × Nat := (.start,0)
def switchSystem (P : Bool → Tests) := (switchSchedule P).raw

theorem switch_finite (P : Bool → Tests) :
    FinitePass (switchSystem P) broadcast Eq 1 startsHere () ↔
      ∀ n, ∃ a, ∀ i, i < n → P a i := by
  have e := switch_presents P
  constructor
  · intro h n
    obtain ⟨_,r,t⟩ := plays_step.mp ((e.tried (n+2) .start).mp (h _)) false
    obtain ⟨a,rfl⟩ := switch_start.mp r
    exact ⟨a,(switch_play ..).mp t⟩
  intro h n
  apply (e.tried _ _).mpr
  cases n with
  | zero => exact True.intro
  | succ n =>
    apply plays_step.mpr
    intro b
    cases b with
    | true => exact ⟨_,.inl ⟨True.intro,rfl⟩,Viable.all (switch_free P) _⟩
    | false =>
      obtain ⟨a,q⟩ := h n
      exact ⟨_,switch_start.mpr ⟨a,rfl⟩,Horizon.drop ((switch_play ..).mpr q)⟩

theorem switch_answer (P : Bool → Tests) :
    Answers (switchSystem P) startsHere ↔ ∃ a, ∀ i, P a i := by
  refine ((switch_presents P).exact .start).trans ?_
  rw [win_step]
  constructor
  · intro h
    obtain ⟨_,r,t⟩ := h false
    obtain ⟨a,rfl⟩ := switch_start.mp r
    exact ⟨a,fun i => (switch_play P (i+1) a).mp (Viable.all t _) i (Nat.lt_succ_self _)⟩
  rintro ⟨a,p⟩ b
  cases b with
  | true => exact ⟨_,.inl ⟨True.intro,rfl⟩,switch_free P⟩
  | false =>
    refine ⟨_,switch_start.mpr ⟨a,rfl⟩,win_step.mpr ?_⟩
    intro c
    refine ⟨_,switch_guess.mpr rfl,?_⟩
    rw [mainReply]
    split
    · exact switch_free P
    refine win_by (P := fun x => ∃ i, x = .track a i) ?_ ⟨0,rfl⟩
    rintro _ ⟨i,rfl⟩ d
    exact ⟨_,switch_track.mpr ⟨p i,rfl⟩,_,rfl⟩

def guessNext (s : Nat → Bool) : Nat → Switch
  | 0 => .start
  | 1 => if s 0 then .free else .guess (s 1)
  | _+2 => .free

theorem switch_stream (P : Bool → Tests) (s : Nat → Bool) : Streams (switchSystem P) startsHere s := by
  refine ⟨fun n x => x = (guessNext s n,0),rfl,?_⟩
  rintro n _ rfl
  have hop : branching P (guessNext s n) (s n) (guessNext s (n+1)) := by
    match n with
    | 0 =>
      cases p : s 0
      · exact switch_start.mpr ⟨s 1,by simp only [guessNext,p,Bool.false_eq_true,ite_false]⟩
      exact .inl ⟨True.intro,by simp only [guessNext,p,ite_true,mainReply]⟩
    | 1 =>
      simp only [guessNext]
      split
      · exact .inl ⟨True.intro,rfl⟩
      exact switch_guess.mpr (by rw [mainReply,ite_eq_left rfl])
    | _+2 => exact .inl ⟨True.intro,rfl⟩
  obtain ⟨_,t⟩ := (switch_presents P).path hop
  exact ⟨_,_,t,rfl⟩

theorem switch_behavior (P : Bool → Tests) : Behavior (switchSystem P) broadcast Eq startsHere () := by
  constructor
  · intro w o _
    obtain ⟨_,_,p⟩ := stream_prefix w (switch_stream P _)
    exact ⟨o,⟨_,_,p,True.intro⟩,rfl⟩
  · exact fun _ _ _ _ _ => .inl ⟨(),True.intro⟩
  · exact fun h => (stream_never_stops (switch_stream P (fun _ => false)) h).elim
  · exact fun _ _ _ _ h => (broadcast_visible h).elim
  exact fun a _ => switch_stream P a

end OathKernel
