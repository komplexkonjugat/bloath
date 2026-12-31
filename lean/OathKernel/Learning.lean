import OathKernel.Revisions

/- The observable constraints at time t depend only on tests before t.
   Keep the same matrix while any of its rows is possible. Recompute
   only when all rows have been ruled out. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

def possible (f : Signals) (i : Nat) (b : Bool) (t : Nat) :=
  (List.range t).all (f i b)

def observed (m : Nat) (f : Signals) (t : Nat) : Face m := fun i =>
  if possible f i.val false t then
    if possible f i.val true t then none else some false
  else some true

variable {m w k n t j : Nat} {f g : Signals} {i : Fin m}
  {p q : Face m} {M : Matrix w m} {A : Type}

theorem possible_iff (f : Signals) (i : Nat) (b : Bool) (t : Nat) :
    possible f i b t = true ↔ ∀ j, j < t → f i b j = true := by
  simp only [possible,List.all_eq_true,List.mem_range]

theorem observed_iff (h : OpenRows f) (i : Fin m) (b : Bool) (t : Nat) :
    observed m f t i = some b ↔ possible f i.val (!b) t = false := by
  have pair : possible f i.val false t = true ∨ possible f i.val true t = true := by
    obtain ⟨a,u⟩ := h i.val t
    cases a
    · exact .inl ((possible_iff ..).mpr u)
    exact .inr ((possible_iff ..).mpr u)
  unfold observed
  cases a : possible f i.val false t <;> cases v : possible f i.val true t <;>
    rw [a,v] at pair <;> cases b <;> simp only [Bool.not_true,Bool.not_false,a,v] <;>
    first | decide | exact (pair.elim Bool.false_ne_true Bool.false_ne_true).elim

theorem observed_narrows (h : OpenRows f) (e : t ≤ j) :
    Narrows (observed m f t) (observed m f j) := by
  intro i b u
  rw [observed_iff h,Bool.eq_false_iff,Ne,possible_iff] at u ⊢
  exact fun a => u (fun _ l => a _ (Nat.lt_of_lt_of_le l e))

theorem observed_seen (h : Seen f g n) (m : Nat) (l : t ≤ n) :
    observed m f t = observed m g t := by
  funext i
  have a (b : Bool) : possible f i.val b t = possible g i.val b t := by
    rw [Bool.eq_iff_iff,possible_iff,possible_iff]
    exact ⟨fun y j e => (h _ _ _ (Nat.le_of_lt (Nat.lt_of_lt_of_le e l))).symm.trans (y j e),
      fun y j e => (h _ _ _ (Nat.le_of_lt (Nat.lt_of_lt_of_le e l))).trans (y j e)⟩
  simp only [observed,a]

theorem possible_of_match (h : OpenRows f) {u : Word m} (a : Matches (observed m f t) u)
    (i : Fin m) : possible f i.val (u i) t = true := by
  cases e : possible f i.val (u i) t with
  | true => rfl
  | false =>
    have p := a i (!(u i)) ((observed_iff h ..).mpr (by rwa [Bool.not_not]))
    exact ((Bool.eq_not_self _).mp p).elim

def Stationary (F : Nat → A) (t : Nat) := ∀ j, t ≤ j → F j = F t

theorem Stationary.selects (h : InputRows m f) (s : Stationary (observed m f) t)
    {u : Word m} (e : Matches (observed m f t) u) : Selects f (onWord u) := by
  intro i j
  rcases Nat.lt_or_ge i m with a|a
  · let z := max t (j+1)
    have r := possible_of_match (t := z) h.1 (u := u) (by rwa [s z (Nat.le_max_left ..)]) ⟨i,a⟩
    rw [show onWord u i = u ⟨i,a⟩ from onWord_read u ⟨i,a⟩]
    exact (possible_iff ..).mp r _ (Nat.le_max_right ..)
  exact h.2 i a _ _

def LPO := ∀ f : Nat → Bool, (∃ n, f n = true) ∨ ∀ n, f n = false

def FixedEventually (P : Nat → Face m) (i : Fin m) := ∃ n, (P n i).isSome = true

theorem stationary_face {P : Nat → Face m} (d : ∀ i j, i ≤ j → Narrows (P i) (P j))
    (cases : ∀ i, FixedEventually P i ∨ ¬FixedEventually P i) : ∃ t, Stationary P t := by
  have one (i : Fin m) : ∃ t, ∀ j, t ≤ j → P j i = P t i := by
    rcases cases i with ⟨n,e⟩|u
    · refine ⟨n,fun j l => ?_⟩
      cases r : P n i with
      | some b => exact d n j l i b r
      | none => rw [r] at e; contradiction
    have a (n : Nat) : P n i = none := by
      cases e : P n i
      · rfl
      exact (u ⟨n,by rw [e]; rfl⟩).elim
    exact ⟨0,fun j _ => (a j).trans (a 0).symm⟩
  have many (l : List (Fin m)) : ∃ t, ∀ j, t ≤ j → ∀ i ∈ l, P j i = P t i := by
    induction l with
    | nil => exact ⟨0,fun _ _ _ h => by contradiction⟩
    | cons i l ih =>
      obtain ⟨n,h⟩ := one i
      obtain ⟨k,u⟩ := ih
      refine ⟨max n k,fun j e a w => ?_⟩
      rcases List.mem_cons.mp w with rfl|b
      · exact (h j (Nat.le_trans (Nat.le_max_left ..) e)).trans (h _ (Nat.le_max_left ..)).symm
      exact (u j (Nat.le_trans (Nat.le_max_right ..) e) a b).trans (u _ (Nat.le_max_right ..) a b).symm
  obtain ⟨n,e⟩ := many (List.finRange m)
  exact ⟨n,fun j l => funext (fun i => e j l i (List.mem_finRange _))⟩

theorem observed_stable (h : OpenRows f) (m : Nat) : ¬¬∃ t, Stationary (observed m f) t := by
  intro no
  apply double_present List.mem_finRange (FixedEventually (observed m f))
  rintro ⟨v,e⟩
  refine no (stationary_face (fun _ _ l => observed_narrows h l) ?_)
  intro i
  rw [e i]
  exact Decidable.em _

theorem LPO.stationary (l : LPO) (h : OpenRows f) (m : Nat) : ∃ t, Stationary (observed m f) t := by
  apply stationary_face (fun _ _ e => observed_narrows h e)
  intro i
  rcases l (fun n => (observed m f n i).isSome) with e|v
  · exact .inl e
  exact .inr (fun ⟨n,p⟩ => Bool.false_ne_true ((v n).symm.trans p))

def revise (q : Face m) (v : Nat × Matrix w m) : Nat × Matrix w m :=
  if hitsBit q v.2 then v else (v.1-1,recommend w (v.1-1) q)

theorem revise_good (a : Robust k p M) (e : Narrows p q) :
    let v := revise q (k,M)
    Robust v.1 q v.2 ∧ (v = (k,M) ∨ v.1 < k) := by
  dsimp only [revise]
  split
  next h => exact ⟨a.keep e ((hits_bit ..).mp h),.inl rfl⟩
  next h =>
    have u := a.2 _ e (fun t => h ((hits_bit ..).mpr t))
    cases k with
    | zero => exact u.elim
    | succ k => exact ⟨recommend_good u,.inr (Nat.lt_succ_self _)⟩

def plan (m w k : Nat) (f : Signals) : Nat → Nat × Matrix w m
  | 0 => (k,recommend w k (blank m))
  | n+1 => revise (observed m f (n+1)) (plan m w k f n)

def family (M : Matrix w m) : Fin w → ReplyTree := fun i => withChoices (onWord (M i))
def learning (m w k : Nat) : Learner w := fun f n => family (plan m w k f n).2

theorem learning_causal (m w k : Nat) : Causal (learning m w k) := by
  intro f g t h
  have a : plan m w k f t = plan m w k g t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [plan,plan,observed_seen h m (Nat.le_refl _),ih (fun _ _ _ l => h _ _ _ (Nat.le_succ_of_le l))]
  rw [learning,learning,a]

theorem plan_good (h : OpenRows f) (a : Enough w (k+1) (blank m)) (n : Nat) :
    Robust (plan m w k f n).1 (observed m f n) (plan m w k f n).2 := by
  induction n with
  | zero =>
    have z : observed m f 0 = blank m := by funext i; rfl
    rw [z]
    exact recommend_good a
  | succ n ih => exact (revise_good ih (observed_narrows h (Nat.le_succ _))).1

theorem plan_descends (h : OpenRows f) (a : Enough w (k+1) (blank m)) (l : n ≤ j) :
    plan m w k f j = plan m w k f n ∨ (plan m w k f j).1 < (plan m w k f n).1 := by
  induction l with
  | refl => exact .inl rfl
  | @step j _ ih =>
    have d : plan m w k f (j+1) = plan m w k f j ∨
        (plan m w k f (j+1)).1 < (plan m w k f j).1 :=
      (revise_good (plan_good h a j) (observed_narrows h (Nat.le_succ _))).2
    rcases d with d|d
    · rwa [d]
    right
    rcases ih with r|r
    · rwa [← r]
    exact Nat.lt_trans d r

theorem rank_budget {F : Nat → A} {r : Nat → Nat}
    (d : ∀ i j, i ≤ j → F j = F i ∧ r j = r i ∨ r j < r i)
    (l : r n < k) : Budget F k n := by
  induction k generalizing n with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ k ih =>
    intro i j ni ij diff
    have lt := (d _ _ ij).resolve_left (fun e => diff e.1.symm)
    have le := (d _ _ ni).elim (fun e => Nat.le_of_eq e.2) Nat.le_of_lt
    exact ih (Nat.lt_of_lt_of_le lt (Nat.le_trans le (Nat.le_of_lt_succ l)))

theorem learning_budget (h : OpenRows f) (a : Enough w (k+1) (blank m)) :
    Budget (learning m w k f) (k+1) 0 := by
  apply rank_budget (r := fun i => (plan m w k f i).1) _ (Nat.lt_succ_self k)
  intro i j l
  exact (plan_descends h a l).imp_left (fun e =>
    ⟨congrArg (fun x : Nat × Matrix w m => family x.2) e,congrArg Prod.fst e⟩)

theorem learning_settles (h : InputRows m f) (a : Enough w (k+1) (blank m))
    (s : Stationary (observed m f) t) : Settles (learning m w k) f := by
  have hit := (plan_good h.1 a t).1
  obtain ⟨i,u⟩ := hit
  refine ⟨t,i,withChoices_correct (s.selects h u),fun j l => ?_⟩
  have same : plan m w k f j = plan m w k f t := by
    induction l with
    | refl => rfl
    | @step j l ih =>
      rw [plan,s _ (Nat.le_succ_of_le l),ih,revise,ite_eq_left ((hits_bit ..).mpr ⟨i,u⟩)]
  rw [learning,learning,same]

theorem Enough.online (a : Enough w k (blank m)) : Online m w k := by
  cases k with
  | zero => exact a.elim
  | succ k =>
    refine ⟨learning m w k,learning_causal m w k,fun f h => ⟨learning_budget h.1 a,?_⟩⟩
    exact fun no => observed_stable h.1 m (fun ⟨_,s⟩ => no (learning_settles h a s))

theorem revision_exact (m w k : Nat) :
    (Learns m w k ↔ Enough w k (blank m)) ∧ (Online m w k ↔ enoughBit w k (blank m) = true) :=
  ⟨⟨Learns.enough,fun e => e.online.learns⟩,
   ⟨fun e => (enough_bit ..).mpr e.learns.enough,fun h => ((enough_bit ..).mp h).online⟩⟩

end OathKernel
