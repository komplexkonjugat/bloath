import OathKernel.Jump

/- The complete inclusion order of finite interface compositions.
   Compare the normalized words from the inside out. Equivalently,
   sum powers of omega in execution order and compare Cantor forms. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def Incl (u v : List Nat) := ∀ F, Level u F → Level v F

variable {u v w a d : List Nat} {i j : Nat} {F G : Operator}

theorem Incl.identity (u : List Nat) : Incl u u := fun _ h => h

theorem Incl.trans (h : Incl u v) (q : Incl v w) : Incl u w :=
  fun _ x => q _ (h _ x)

theorem Incl.append (h : Incl u v) (g : Incl a d) : Incl (u++a) (v++d) := by
  intro F p
  obtain ⟨_,_,f,e,rfl⟩ := (factor_word ..).mp p
  exact (h _ f).compose (g _ e)

theorem Incl.cons (h : Incl u v) (i : Nat) : Incl (i::u) (i::v) :=
  (identity [i]).append h

theorem Level.id (w : List Nat) : Level w (id : Operator) := by
  induction w with
  | nil => exact zero.mpr .read
  | cons i w ih => exact (factor_stage ..).mpr ⟨_,_,.read,ih,rfl⟩

theorem pad_outer (u v : List Nat) : Incl v (u++v) :=
  fun _ p => (Level.id u).compose p

theorem pad_inner (u v : List Nat) : Incl u (u++v) :=
  fun _ p => p.compose (Level.id v)

theorem raise_stage (h : i ≤ j) : Incl [i] [j] :=
  fun _ p => (single_level ..).mpr (((single_level ..).mp p).weaken (Nat.succ_le_succ h))

theorem absorb (h : j < i) (w : List Nat) : Incl (i::j::w) (i::w) := by
  intro F p
  obtain ⟨f,g,a,e,rfl⟩ := (factor_stage ..).mp p
  obtain ⟨u,v,c,b,rfl⟩ := (factor_stage ..).mp e
  have lt := Nat.succ_lt_succ h
  exact (factor_stage ..).mpr
    ⟨_,_,substitute a c (Nat.le_refl _) (Nat.le_of_lt lt) (.inr lt),b,rfl⟩

theorem below_stage (h : ∀ j ∈ w, j < i) : Incl w [i] := by
  have e : Incl (i::w) [i] := by
    induction w with
    | nil => exact Incl.identity _
    | cons j w ih =>
      exact (absorb (h j List.mem_cons_self) w).trans (ih (fun _ m => h _ (.tail _ m)))
  exact (pad_outer [i] w).trans e

def insertDepth (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::w => if j < i then insertDepth i w else i::j::w

def normal : List Nat → List Nat
  | [] => []
  | i::w => insertDepth i (normal w)

inductive Asc : List Nat → Prop where
  | nil : Asc []
  | cons {i : Nat} {w : List Nat} : (∀ j ∈ w, i ≤ j) → Asc w → Asc (i::w)

inductive Desc : List Nat → Prop where
  | nil : Desc []
  | cons {i : Nat} {w : List Nat} : (∀ j ∈ w, j ≤ i) → Desc w → Desc (i::w)

theorem insert_equiv (i : Nat) (w : List Nat) :
    Incl (i::w) (insertDepth i w) ∧ Incl (insertDepth i w) (i::w) := by
  induction w with
  | nil => exact ⟨Incl.identity _,Incl.identity _⟩
  | cons j w ih =>
    rw [insertDepth]
    split
    next lt => exact ⟨(absorb lt w).trans ih.1, ih.2.trans ((pad_outer [j] w).cons i)⟩
    exact ⟨Incl.identity _,Incl.identity _⟩

theorem normal_equiv (w : List Nat) : Incl w (normal w) ∧ Incl (normal w) w := by
  induction w with
  | nil => exact ⟨Incl.identity _,Incl.identity _⟩
  | cons i w ih =>
    have p := insert_equiv i (normal w)
    exact ⟨(ih.1.cons i).trans p.1,p.2.trans (ih.2.cons i)⟩

theorem Asc.insert (h : Asc w) (i : Nat) : Asc (insertDepth i w) := by
  induction h with
  | nil => exact .cons (fun _ e => by contradiction) .nil
  | @cons j w small tail ih =>
    rw [insertDepth]
    split
    · exact ih
    next ge =>
      have p := Nat.le_of_not_gt ge
      refine .cons ?_ (.cons small tail)
      intro k e
      rcases List.mem_cons.mp e with rfl | m
      · exact p
      exact Nat.le_trans p (small _ m)

theorem Asc.fixed (h : Asc w) : normal w = w := by
  induction h with
  | nil => rfl
  | @cons i w small _ ih =>
    rw [normal,ih]
    cases w with
    | nil => rfl
    | cons => rw [insertDepth,ite_eq_right (Nat.not_lt_of_le (small _ List.mem_cons_self))]

theorem normal_asc (w : List Nat) : Asc (normal w) := by
  induction w with
  | nil => exact .nil
  | cons i w ih => exact ih.insert i

theorem Desc.snoc (h : Desc w) (small : ∀ j ∈ w, i ≤ j) : Desc (w++[i]) := by
  induction h with
  | nil => exact .cons (fun _ e => by contradiction) .nil
  | @cons j w h _ ih =>
    refine .cons ?_ (ih (fun _ m => small _ (.tail _ m)))
    intro a m
    rcases List.mem_append.mp m with l|r
    · exact h a l
    rw [List.mem_singleton.mp r]
    exact small _ List.mem_cons_self

theorem Asc.desc (p : Asc w) : Desc w.reverse := by
  induction p with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.reverse_cons]
    exact ih.snoc (fun _ m => h _ (List.mem_reverse.mp m))

def earlier : List Nat → List Nat → Bool
  | _, [] => false
  | [], _::_ => true
  | i::u, j::v => if i = j then earlier u v else decide (i < j)

def rankWord (w : List Nat) := (normal w).reverse
def lowerWord (u v : List Nat) := earlier (rankWord u) (rankWord v) = true

theorem earlier_cases (u v : List Nat) : u = v ∨ earlier u v ∨ earlier v u := by
  induction u generalizing v with
  | nil =>
    cases v
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | cons i u ih =>
    cases v with
    | nil => exact .inr (.inr rfl)
    | cons j v =>
      rcases Nat.lt_trichotomy i j with l|rfl|r
      · exact .inr (.inl (by rw [earlier,ite_eq_right (Nat.ne_of_lt l)]; exact decide_eq_true l))
      · rcases ih v with rfl|a|a
        · exact .inl rfl
        · exact .inr (.inl (by rw [earlier,ite_eq_left rfl]; exact a))
        exact .inr (.inr (by rw [earlier,ite_eq_left rfl]; exact a))
      exact .inr (.inr (by rw [earlier,ite_eq_right (Nat.ne_of_lt r)]; exact decide_eq_true r))

theorem earlier_succ (a : Desc u) (lt : earlier u v) :
    Incl (0::u.reverse) v.reverse := by
  induction a generalizing v with
  | nil =>
    cases v with
    | nil => contradiction
    | cons j v =>
      rw [List.reverse_cons]
      exact (raise_stage (Nat.zero_le j)).trans (pad_outer v.reverse [j])
  | @cons i u small _ ih =>
    cases v with
    | nil => contradiction
    | cons j v =>
      rw [earlier] at lt
      split at lt
      next e =>
        subst j
        rw [List.reverse_cons,List.reverse_cons]
        exact (ih lt).append (Incl.identity [i])
      next _ =>
        have b := of_decide_eq_true lt
        rw [show (j::v).reverse = v.reverse ++ [j] from List.reverse_cons]
        refine (below_stage (i := j) ?_).trans (pad_outer v.reverse [j])
        intro k mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.lt_of_le_of_lt (Nat.zero_le _) b
        rcases List.mem_cons.mp (List.mem_reverse.mp m) with rfl|t
        · exact b
        exact Nat.lt_of_le_of_lt (small k t) b

theorem successor_inclusion (h : lowerWord u v) : Incl (0::u) v := by
  have p := earlier_succ (normal_asc u).desc (v := rankWord v) h
  rw [rankWord,List.reverse_reverse,List.reverse_reverse] at p
  exact ((normal_equiv u).1.cons 0).trans (p.trans (normal_equiv v).2)

def separates (u : List Nat) := publicQuery false 0 ∘ tower u

theorem separates_next (u : List Nat) : Level (0::u) (separates u) :=
  (Level.step ..).mpr ⟨_,represent_at false 0 .input .input,rfl⟩

theorem separates_lower (p : Level u F) (z : Predicate) :
    ¬∀ x, F z x ↔ separates u z x := by
  obtain ⟨G,h,rfl⟩ := (Level.factor ..).mp p
  intro e
  apply diagonal_limit (tower u z) h
  intro x
  rw [← public_false]
  exact e x

theorem strict_word (h : lowerWord u v) :
    Incl u v ∧ Level v (separates u) ∧
      ∀ F, Level u F → ∀ z, ¬∀ x, F z x ↔ separates u z x :=
  ⟨(pad_outer [0] u).trans (successor_inclusion h),
    successor_inclusion h _ (separates_next _),fun _ p => separates_lower p⟩

theorem no_reverse (h : lowerWord u v) : ¬Incl v u :=
  fun e => separates_lower (e _ (strict_word h).2.1) zeroPred (fun _ => .rfl)

theorem inclusion_order (u v : List Nat) :
    Incl u v ↔ rankWord u = rankWord v ∨ lowerWord u v := by
  constructor
  · intro inc
    rcases earlier_cases (rankWord u) (rankWord v) with e|a|b
    · exact .inl e
    · exact .inr a
    exact False.elim (no_reverse b inc)
  rintro (e|lt)
  · have eq := congrArg List.reverse e
    simp only [rankWord,List.reverse_reverse] at eq
    have a := (normal_equiv u).1
    rw [eq] at a
    exact a.trans (normal_equiv v).2
  exact (strict_word lt).1

theorem same_level (u v : List Nat) : (Incl u v ∧ Incl v u) ↔ rankWord u = rankWord v := by
  constructor
  · intro h
    exact ((inclusion_order ..).mp h.1).resolve_right (fun l => no_reverse l h.2)
  exact fun e => ⟨(inclusion_order ..).mpr (.inl e),(inclusion_order ..).mpr (.inl e.symm)⟩

theorem order_matters {i j : Nat} (lt : i < j) : Incl [j,i] [j] ∧ ¬Incl [i,j] [j] := by
  refine ⟨absorb lt [],no_reverse ?_⟩
  simp [lowerWord,rankWord,normal,insertDepth, Nat.not_lt_of_ge (Nat.le_of_lt lt),earlier]

end OathKernel
