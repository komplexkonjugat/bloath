import OathKernel.Advice

/- A menu offers w candidates, each with m predicates. An adviser may
   choose the index after seeing the input and every correct answer.
   The success relation need not be symmetric or metric. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Menu (w m : Nat) := Prediction (Fin w × Fin m)
abbrev Adequate (m : Nat) := Word m → Word m → Bool
variable {m w k : Nat} {b : Bool} {A : Adequate m}

def Covers (A : Adequate m) (w : Nat) :=
  ∃ book : Fin w → Word m, ∀ y, ∃ i, A (book i) y = true

def contest (A : Adequate m) (w : Nat) : Test (Fin w × Fin m) m :=
  fun v y => (List.finRange w).any fun j => A (fun i => v (j,i)) y

theorem contest_success (v : Bits (Fin w × Fin m)) (y : Word m) :
    contest A w v y = true ↔ ∃ j, A (fun i => v (j,i)) y = true := by
  rw [contest, List.any_eq_true]
  exact ⟨fun ⟨j,_,e⟩ => ⟨j,e⟩, fun ⟨j,e⟩ => ⟨j,List.mem_finRange _,e⟩⟩

theorem static_cover (A : Adequate m) (w : Nat) : Static (contest A w) ↔ Covers A w := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun j i => v (j,i),fun y => (contest_success v y).mp (h y)⟩
  · rintro ⟨book,h⟩
    exact ⟨fun i => book i.1 i.2,fun y => (contest_success _ _).mpr (h y)⟩

def positions (w m : Nat) := (List.finRange w).flatMap fun j =>
  (List.finRange m).map fun i => (j,i)

theorem index_pairs : Enumerates (positions w m) := by
  rintro ⟨j,i⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

def Success (A : Adequate m) (P : Fin w × Fin m → Prop) (Y : Fin m → Prop) :=
  ∃ j : Fin w, ValidTest A (fun i => P (j,i)) Y

theorem menu_equiv (A : Adequate m) (P : Fin w × Fin m → Prop) (Y : Fin m → Prop) :
    ValidTest (contest A w) P Y ↔ ¬¬Success A P Y := by
  constructor
  · intro test no
    apply (test_reading index_pairs _ _ _).mp test
    rintro ⟨v,y,rows,out,pass⟩
    obtain ⟨j,h⟩ := (contest_success _ _).mp pass
    have row : Presents (fun i => P (j,i)) (fun i => v (j,i)) := fun i => rows _
    refine no ⟨j, fun f g af ag => ?_⟩
    rw [af.unique row, ag.unique out]
    exact h
  · intro p v y rows out
    cases e : contest A w v y with
    | true => rfl
    | false =>
      apply False.elim
      apply p
      rintro ⟨j,a⟩
      have h := (contest_success (A := A) v y).mpr ⟨j, a _ _ (fun i => rows (j,i)) out⟩
      rw [h] at e
      contradiction

def MenuWorks (b : Bool) (k : Nat) (p : Predicate) (A : Adequate m) (w : Nat) :=
  ∃ P : Menu w m, (∀ i, Slice b k baseScope (P i)) ∧
    ∀ x, ¬¬Success A (bitsAt P p x) (batch b k m p x)

theorem cover_exact (b : Bool) (k : Nat) (p : Predicate) (A : Adequate m) (w : Nat) :
    MenuWorks b k p A w ↔ Covers A w := by
  rw [← static_cover, ← finite_transfer index_pairs b k _ p]
  simp only [MenuWorks, Wins, menu_equiv]

theorem uncovered (outside : ¬Covers A w) {P : Menu w m}
    (defs : ∀ i, Slice b k baseScope (P i)) :
    ∃ f : Fin m → Tree, ∀ p x, ¬Success A (bitsAt P p (bundle f x)) (batch b k m p (bundle f x)) := by
  have no := fun h => outside ((static_cover A w).mp h)
  obtain ⟨f,bad⟩ := simultaneous_failure index_pairs no defs
  exact ⟨f, fun p x h => bad p x ((menu_equiv ..).mpr (fun u => u h))⟩

/- At radius zero there must be exactly as many options available as
   there are answer vectors, even when each option can depend on x. -/
def sameWord (a d : Word m) : Bool := (List.finRange m).all fun i => a i == d i

theorem same_bit_iff (a d : Bool) : (a == d) = true ↔ a = d := by
  cases a <;> cases d <;> decide

theorem same_word_iff (a d : Word m) : sameWord a d = true ↔ a = d := by
  rw [sameWord, List.all_eq_true]
  exact ⟨fun h => funext (fun i => (same_bit_iff ..).mp (h i (List.mem_finRange _))),
    fun e i _ => (same_bit_iff ..).mpr (congrFun e i)⟩

theorem splits (l : List (Word (m+1))) :
    (l.filter (fun v => v 0 == false)).length +
    (l.filter (fun v => v 0 == true)).length = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases v 0 <;> simp only [Bool.false_eq_true, Bool.false_beq,
      Bool.true_beq, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons,
      Nat.succ_add, Nat.add_succ, ih]

theorem cube_lower (l : List (Word m)) (all : Enumerates l) : 2^m ≤ l.length := by
  induction m with
  | zero =>
    cases l with
    | nil => exact False.elim (List.not_mem_nil (all (fun _ => false)))
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ m ih =>
    have branch (a : Bool) : 2^m ≤ (l.filter (fun v => v 0 == a)).length := by
      have part : Enumerates ((l.filter (fun v => v 0 == a)).map (fun v i => v i.succ)
          : List (Word m)) := by
        intro v
        apply List.mem_map.mpr
        let u : Word (m+1) := Fin.cases a v
        exact ⟨u, List.mem_filter.mpr ⟨all u, (same_bit_iff ..).mpr rfl⟩, funext (fun _ => rfl)⟩
      have s := ih _ part
      rwa [List.length_map] at s
    rw [Nat.pow_succ, Nat.mul_two, ← splits l]
    exact Nat.add_le_add (branch false) (branch true)

theorem exact_cardinality (m w : Nat) : Covers (sameWord (m := m)) w ↔ 2^m ≤ w := by
  constructor
  · rintro ⟨f,h⟩
    have all : Enumerates (List.ofFn f) := by
      intro y
      obtain ⟨i,e⟩ := h y
      exact List.mem_ofFn.mpr ⟨i,(same_word_iff ..).mp e⟩
    have ge := cube_lower _ all
    rwa [List.length_ofFn] at ge
  · intro le
    rw [← cube_count] at le
    refine ⟨fun i => if h : i.val < (cube m).length then (cube m).get ⟨i.val,h⟩
      else (fun _ => false),fun y => ?_⟩
    obtain ⟨i,h⟩ := List.mem_iff_get.mp (cube_all m y)
    refine ⟨i.castLE le, (same_word_iff ..).mpr ?_⟩
    dsimp only
    rw [dite_eq_left (show (i.castLE le).val < (cube m).length from i.isLt)]
    exact h

def ExactAnswer (P : Fin w × Fin m → Prop) (Y : Fin m → Prop) :=
  ∃ j : Fin w, ∀ i, P (j,i) ↔ Y i

theorem exact_success (P : Fin w × Fin m → Prop) (Y : Fin m → Prop) :
    (¬¬Success sameWord P Y) ↔ ¬¬ExactAnswer P Y := by
  constructor
  · intro h no
    apply (test_reading index_pairs _ _ _).mp ((menu_equiv ..).mpr h)
    rintro ⟨v,y,rows,out,e⟩
    obtain ⟨j,eq⟩ := (contest_success _ _).mp e
    have same := (same_word_iff ..).mp eq
    apply no
    refine ⟨j, fun i => (rows _).trans ?_⟩
    rw [← same] at out
    exact (out i).symm
  · intro h no
    apply h
    rintro ⟨j,agree⟩
    apply no
    refine ⟨j, fun v y a d => (same_word_iff ..).mpr ?_⟩
    exact Presents.unique a (fun i => (agree i).trans (d i))

theorem exact_width (b : Bool) (k m w : Nat) (p : Predicate) :
    (∃ P : Menu w m, (∀ i, Slice b k baseScope (P i)) ∧
      ∀ x, ¬¬ExactAnswer (bitsAt P p x) (batch b k m p x)) ↔ 2^m ≤ w := by
  rw [← exact_cardinality, ← cover_exact b k p]
  simp only [MenuWorks, exact_success]

end OathKernel
