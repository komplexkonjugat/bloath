import OathKernel.Rounds

/- A presentation of the ordinals below omega^omega by decreasing lists
   of natural exponents. Repetitions encode finite coefficients. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {u v w : List Nat} {i j k m n : Nat} {F G : Operator}

theorem Desc.ascending (p : Desc w) : Asc w.reverse := by
  have snoc {w : List Nat} (h : Asc w) {i : Nat} (bound : ∀ j ∈ w, j ≤ i) :
      Asc (w++[i]) := by
    induction h with
    | nil => exact .cons (fun _ m => by contradiction) .nil
    | @cons j w e _ ih =>
      refine .cons ?_ (ih (fun _ m => bound _ (.tail _ m)))
      intro a m
      rcases List.mem_append.mp m with l|r
      · exact e a l
      rw [List.mem_singleton.mp r]
      exact bound _ List.mem_cons_self
  induction p with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons]
    exact snoc ih (fun _ m => h _ (List.mem_reverse.mp m))

theorem rank_forms (v : List Nat) : Desc v ↔ ∃ w, rankWord w = v := by
  constructor
  · intro h
    exact ⟨v.reverse,by rw [rankWord,h.ascending.fixed,List.reverse_reverse]⟩
  rintro ⟨w,rfl⟩
  exact (normal_asc w).desc

def predWord (u v : List Nat) := Desc u ∧ earlier u v

theorem cons_accessible (small : ∀ w, Desc w → (∀ j ∈ w, j < i) → Acc predWord w)
    (tail : Acc predWord v) : Acc predWord (i::v) := by
  induction tail with
  | intro v _ ih =>
    apply Acc.intro
    rintro w ⟨h,lt⟩
    cases h with
    | nil => exact small _ .nil (by simp)
    | @cons j w bound rest =>
      rw [earlier] at lt
      split at lt
      next eq =>
        subst j
        exact ih _ ⟨rest,lt⟩
      next _ =>
        have b := of_decide_eq_true lt
        apply small _ (.cons bound rest)
        intro k e
        rcases List.mem_cons.mp e with rfl|m
        · exact b
        exact Nat.lt_of_le_of_lt (bound k m) b

theorem rank_accessible (h : Desc w) : Acc predWord w := by
  have empty : Acc predWord [] := by
    apply Acc.intro
    intro w e
    have a := e.2
    cases w <;> contradiction
  have bounded : ∀ i w, Desc w → (∀ j ∈ w, j < i) → Acc predWord w := by
    intro i
    induction i with
    | zero =>
      intro w _ b
      cases w with
      | nil => exact empty
      | cons => exact False.elim (Nat.not_lt_zero _ (b _ List.mem_cons_self))
    | succ i ih =>
      intro w d b
      induction d with
      | nil => exact empty
      | @cons j u _ _ t =>
        have le := Nat.le_of_lt_succ (b j List.mem_cons_self)
        exact cons_accessible (fun w h l => ih w h (fun k m => Nat.lt_of_lt_of_le (l k m) le))
          (t (fun _ m => b _ (.tail _ m)))
  cases h with
  | nil => exact bounded 0 _ .nil (by simp)
  | @cons i w e h =>
    apply bounded (i+1) _ (.cons e h)
    intro j m
    rcases List.mem_cons.mp m with rfl|u
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_le (e j u)

theorem word_well_founded : WellFounded lowerWord := by
  have lift (w : List Nat) (a : Acc predWord w) : ∀ u, rankWord u = w → Acc lowerWord u := by
    induction a with
    | intro w _ ih =>
      rintro u rfl
      apply Acc.intro
      exact fun v e => ih _ ⟨(normal_asc v).desc,e⟩ _ rfl
  exact ⟨fun u => lift _ (rank_accessible (normal_asc u).desc) u rfl⟩

theorem strict_iff (u v : List Nat) : lowerWord u v ↔ Incl u v ∧ ¬Incl v u := by
  constructor
  · exact fun h => ⟨(strict_word h).1,no_reverse h⟩
  rintro ⟨p,q⟩
  exact ((inclusion_order ..).mp p).resolve_left (fun e => q ((same_level ..).mpr e).2)

theorem level_cases (u v : List Nat) : Incl u v ∨ Incl v u := by
  rcases earlier_cases (rankWord u) (rankWord v) with e|a|a
  · exact .inl ((same_level ..).mpr e).1
  · exact .inl (strict_word a).1
  exact .inr (strict_word a).1

theorem Level.after (p : Level w F) (q : Describes 0 G) : Level w (G ∘ F) :=
  (Level.zero.mpr q).compose p

theorem principal_level (u v : List Nat) : Incl u v ↔ Level v (tower u) := by
  refine ⟨fun inc => inc _ (Level.tower u),?_⟩
  intro h F p
  obtain ⟨_,q,rfl⟩ := (Level.factor ..).mp p
  exact h.after q

theorem principal_separation (lt : lowerWord u v) (p : Level u F) (z : Predicate) :
    F z ≠ tower v z := by
  obtain ⟨G,q,e⟩ := (Level.factor ..).mp (strict_word lt).2.1
  intro same
  apply separates_lower (p.after q) z
  rw [e]
  intro x; simp only [Function.comp_apply,same]

theorem strict_step (k : Nat) (w : List Nat) : lowerWord w (k::w) := by
  apply (strict_iff ..).mpr
  refine ⟨pad_outer [k] w,?_⟩
  intro p
  have s : Incl (0::w) (k::w) := (raise_stage (Nat.zero_le k)).append (Incl.identity w)
  exact separates_lower (p _ (s _ (separates_next w))) zeroPred (fun _ => .rfl)

theorem rounds_rise (le : m ≤ n) : Incl (rounds k m) (rounds k n) := by
  induction le with
  | refl => exact Incl.identity _
  | step _ ih => exact ih.trans (pad_outer [k] _)

theorem rounds_sharp (k m : Nat) :
    visitClass k (m+1) (tower (rounds k (m+1))) ∧
      ∀ F, visitClass k m F → ∀ p, F p ≠ tower (rounds k (m+1)) p := by
  refine ⟨(visits_exact ..).mpr (Level.tower _),?_⟩
  exact fun _ h => principal_separation (strict_step k (rounds k m)) (visits_upper h)

theorem visits_add (k m n : Nat) (F : Operator) :
    visitClass k (m+n) F ↔ ∃ G H, visitClass k m G ∧ visitClass k n H ∧ F = G ∘ H := by
  simp only [visits_exact,rounds,← List.replicate_append_replicate]
  exact factor_word ..

theorem height_closure (p : Height k F) (q : Height k G) : Height k (F ∘ G) := by
  cases k with
  | zero => exact (p.flat.post q.flat).height
  | succ k =>
    obtain ⟨m,f⟩ := (height_union ..).mp p
    obtain ⟨n,g⟩ := (height_union ..).mp q
    have v := f.compose g
    rw [rounds,rounds,List.replicate_append_replicate] at v
    exact (height_union ..).mpr ⟨m+n,v⟩

theorem below_height (k : Nat) (F : Operator) :
    Height k F ↔ ∃ w, (∀ i ∈ w, i < k) ∧ Level w F := by
  constructor
  · intro h
    cases k with
    | zero => exact ⟨[],by simp,Level.zero.mpr h.flat⟩
    | succ k =>
      obtain ⟨m,e⟩ := (height_union ..).mp h
      refine ⟨rounds k m,?_,e⟩
      intro j a
      rw [(List.mem_replicate.mp a).2]
      exact Nat.lt_succ_self _
  rintro ⟨w,small,h⟩
  induction w generalizing F with
  | nil => exact ((Level.zero.mp h).weaken (Nat.zero_le _)).height
  | cons i w ih =>
    obtain ⟨_,_,p,q,rfl⟩ := (factor_stage ..).mp h
    exact height_closure (p.weaken (small i List.mem_cons_self)).height
      (ih _ (fun _ u => small _ (.tail _ u)) q)

end OathKernel
