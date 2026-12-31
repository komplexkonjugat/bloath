import OathKernel.Selection
import OathKernel.Covering

/- A closed test for one of the two answers fixes the corresponding
   coordinate of a Boolean cube. The remaining possible selections form
   a face. A finite list of proposed strategies projects to a matrix. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Face (m : Nat) := Fin m → Option Bool
abbrev Matrix (w m : Nat) := Fin w → Word m
def blank (m : Nat) : Face m := fun _ => none

variable {m w k n : Nat} {p q r : Face m} {M : Matrix w m} {u : Word m}

def Narrows (p q : Face m) := ∀ i b, p i = some b → q i = some b
def Matches (p : Face m) (u : Word m) := ∀ i b, p i = some b → u i = b
def Hit (p : Face m) (M : Matrix w m) := ∃ i, Matches p (M i)
def fill (p : Face m) (b : Bool) : Word m := fun i => (p i).getD b
def point (u : Word m) : Face m := fun i => some (u i)

theorem Narrows.refl (p : Face m) : Narrows p p := fun _ _ => id
theorem Narrows.trans (h : Narrows p q) (g : Narrows q r) : Narrows p r :=
  fun i b e => g _ _ (h i b e)
theorem Narrows.start (q : Face m) : Narrows (blank m) q :=
  fun _ _ h => by contradiction

theorem Matches.undo (e : Matches q u) (h : Narrows p q) : Matches p u :=
  fun i b t => e i b (h i b t)

theorem fill_matches (p : Face m) (b : Bool) : Matches p (fill p b) := by
  intro i a e
  rw [fill,e]
  rfl

theorem matches_point (u v : Word m) : Matches (point u) v ↔ v = u :=
  ⟨fun h => funext (fun i => h i _ rfl),fun e i _ t => (congrFun e i).trans (Option.some.inj t)⟩

theorem Hit.undo (e : Hit q M) (h : Narrows p q) : Hit p M :=
  let ⟨i,t⟩ := e; ⟨i,t.undo h⟩

/- The budget counts complete matrices, including the first one.
   At zero no matrix can be produced, even for a fixed point. -/
def Enough (w : Nat) : Nat → Face m → Prop
  | 0, _ => False
  | k+1, p => ∃ M : Matrix w m, Hit p M ∧ ∀ q, Narrows p q → ¬Hit q M → Enough w k q

def Robust (k : Nat) (p : Face m) (M : Matrix w m) :=
  Hit p M ∧ ∀ q, Narrows p q → ¬Hit q M → Enough w k q

theorem Robust.keep (h : Robust k p M) (e : Narrows p q) (v : Hit q M) : Robust k q M :=
  ⟨v,fun _ g => h.2 _ (e.trans g)⟩

def matrices (m w : Nat) : List (Matrix w m) :=
  (patterns (positions w m)).map (fun b i j => b (i,j))

theorem matrices_all (m w : Nat) : Enumerates (matrices m w) :=
  fun M => List.mem_map.mpr ⟨fun z => M z.1 z.2,patterns_all index_pairs _,rfl⟩

def faceOf (s u : Word m) : Face m := fun i => if s i then some (u i) else none
def faces (m : Nat) := (cube m).flatMap (fun s => (cube m).map (faceOf s))

theorem faces_all (m : Nat) : Enumerates (faces m) := by
  intro p
  refine List.mem_flatMap.mpr ⟨fun i => (p i).isSome,cube_all _ _,
    List.mem_map.mpr ⟨fill p false,cube_all _ _,?_⟩⟩
  funext i
  have f (x : Option Bool) : (if x.isSome then some (x.getD false) else none) = x := by
    cases x <;> rfl
  exact f (p i)

def allowsBit (u : Option Bool) (b : Bool) :=
  match u with
  | none => true
  | some a => decide (b = a)

theorem allows_iff (u : Option Bool) (b : Bool) :
    allowsBit u b = true ↔ ∀ a, u = some a → b = a := by
  cases u <;> simp [allowsBit]

def matchesBit (p : Face m) (u : Word m) := (List.finRange m).all fun i => allowsBit (p i) (u i)
def hitsBit (p : Face m) (M : Matrix w m) := (List.finRange w).any fun i => matchesBit p (M i)
def narrowsBit (p q : Face m) := (List.finRange m).all fun i =>
  match p i with
  | none => true
  | some a => decide (q i = some a)

theorem matches_bit (p : Face m) (u : Word m) : matchesBit p u = true ↔ Matches p u := by
  simp only [matchesBit,List.all_eq_true,allows_iff]
  exact ⟨fun h i => h i (List.mem_finRange _),fun h i _ => h i⟩

theorem hits_bit (p : Face m) (M : Matrix w m) : hitsBit p M = true ↔ Hit p M := by
  simp only [hitsBit,List.any_eq_true,matches_bit]
  exact ⟨fun ⟨j,_,e⟩ => ⟨j,e⟩,fun ⟨j,e⟩ => ⟨j,List.mem_finRange _,e⟩⟩

theorem Hit.cases (p : Face m) (M : Matrix w m) : Hit p M ∨ ¬Hit p M := by
  rw [← hits_bit]
  exact Decidable.em _

theorem narrows_bit (p q : Face m) : narrowsBit p q = true ↔ Narrows p q := by
  rw [narrowsBit,List.all_eq_true]
  constructor
  · intro h i b e
    have t := h i (List.mem_finRange _)
    rw [e] at t
    exact of_decide_eq_true t
  intro h i _
  cases e : p i
  · rfl
  exact decide_eq_true (h i _ e)

/- Backward induction on a finite search space gives a total policy.
   Enumeration is used only here, far outside the checker. -/
def robustBit (d : Face m → Bool) (p : Face m) (M : Matrix w m) :=
  hitsBit p M && (faces m).all (fun q => !narrowsBit p q || hitsBit q M || d q)

def enoughBit (w : Nat) : Nat → Face m → Bool
  | 0, _ => false
  | k+1, p => (matrices m w).any (robustBit (enoughBit w k) p)

theorem robust_bit (ih : ∀ q : Face m, enoughBit w k q = true ↔ Enough w k q)
    (p : Face m) (M : Matrix w m) :
    robustBit (enoughBit w k) p M = true ↔ Robust k p M := by
  simp only [robustBit,Bool.and_eq_true,hits_bit,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,narrows_bit,ih]
  constructor
  · rintro ⟨h,t⟩
    refine ⟨h,fun q e g => ?_⟩
    rcases t q (faces_all _ _) with (a|a)|a
    · exact (a e).elim
    · exact (g a).elim
    exact a
  rintro ⟨h,t⟩
  refine ⟨h,fun q _ => ?_⟩
  have test : Narrows p q ∨ ¬Narrows p q := by rw [← narrows_bit]; exact Decidable.em _
  rcases test with e|e
  · rcases Hit.cases q M with g|g
    · exact .inl (.inr g)
    exact .inr (t q e g)
  exact .inl (.inl e)

theorem enough_bit (w k : Nat) (p : Face m) :
    enoughBit w k p = true ↔ Enough w k p := by
  induction k generalizing p with
  | zero => exact ⟨fun e => by contradiction,fun e => e.elim⟩
  | succ k ih =>
    rw [enoughBit,List.any_eq_true]
    simp only [robust_bit ih]
    exact ⟨fun ⟨M,_,u⟩ => ⟨M,u⟩,fun ⟨M,u⟩ => ⟨M,matrices_all _ _ _,u⟩⟩

def recommend (w k : Nat) (p : Face m) : Matrix w m :=
  ((matrices m w).find? (robustBit (enoughBit w k) p)).getD (fun _ _ => false)

theorem recommend_good (h : Enough w (k+1) p) : Robust k p (recommend w k p) := by
  unfold recommend
  cases e : (matrices m w).find? (robustBit (enoughBit w k) p) with
  | none =>
    obtain ⟨M,u⟩ := h
    exact (List.find?_eq_none.mp e M (matrices_all _ _ _)
      ((robust_bit (enough_bit w k) p M).mpr u)).elim
  | some M => exact (robust_bit (enough_bit w k) p M).mp (List.find?_some e)

end OathKernel
