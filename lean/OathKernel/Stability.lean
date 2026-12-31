import OathKernel.Learning

/- A finite bound on the number of changes does not supply a stage
   of stabilization. Removing the double negation yields a second
   boundary, determined by whether a constant matrix can suffice. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {m w k n : Nat} {f : Signals} {L : Learner w}

theorem one_matrix (m w : Nat) : Enough w 1 (blank m) ↔ 2^m ≤ w := by
  rw [← exact_cardinality]
  constructor
  · rintro ⟨M,_,u⟩
    refine ⟨M,fun y => ?_⟩
    rcases Hit.cases (point y) M with ⟨i,e⟩|bad
    · exact ⟨i,(same_word_iff ..).mpr ((matches_point ..).mp e)⟩
    exact (u _ (Narrows.start _) bad).elim
  rintro ⟨M,u⟩
  have hit (p : Face m) : Hit p M := by
    obtain ⟨i,e⟩ := u (fill p false)
    exact ⟨i,by rw [(same_word_iff ..).mp e]; exact fill_matches p false⟩
  exact ⟨M,hit _,fun p _ no => (no (hit p)).elim⟩

theorem static_width (m w : Nat) : Learns m w 1 ↔ 2^m ≤ w :=
  (revision_exact m w 1).1.trans (one_matrix ..)

theorem missed_point (d : w < 2^m) (M : Matrix w m) : ∃ u, ¬Hit (point u) M := by
  cases e : (cube m).any (fun u => !hitsBit (point u) M) with
  | true =>
    obtain ⟨u,_,h⟩ := List.any_eq_true.mp e
    exact ⟨u,fun t => Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp h) ((hits_bit ..).mpr t)⟩
  | false =>
    apply (Nat.not_le_of_lt d _).elim
    apply (exact_cardinality ..).mp
    refine ⟨M,fun y => ?_⟩
    rcases Hit.cases (point y) M with ⟨i,a⟩|u
    · exact ⟨i,(same_word_iff ..).mpr ((matches_point ..).mp a)⟩
    have t : (cube m).any (fun u => !hitsBit (point u) M) = true :=
      List.any_eq_true.mpr ⟨y,cube_all _ _,(Bool.not_eq_true' _).mpr
        (Bool.eq_false_iff.mpr (fun z => u ((hits_bit ..).mp z)))⟩
    rw [e] at t
    contradiction

def Positive (m w k : Nat) := ∃ L : Learner w, FiniteUse m L ∧ ∀ f, InputRows m f →
  Budget (fun t => extractBits m (L f t)) k 0 ∧ Settles L f

def PositiveOnline (m w k : Nat) := ∃ L : Learner w, Causal L ∧ ∀ f, InputRows m f →
  Budget (L f) k 0 ∧ Settles L f

theorem PositiveOnline.positive (h : PositiveOnline m w k) : Positive m w k := by
  obtain ⟨L,h,t⟩ := h
  exact ⟨L,h.finiteUse _,fun f a => ⟨(t f a).1.map _,(t f a).2⟩⟩

theorem Positive.enough (h : Positive m w k) : Enough w k (blank m) := by
  obtain ⟨L,h,t⟩ := h
  exact Learns.enough ⟨L,h,fun f a => ⟨(t f a).1,fun e => e (t f a).2⟩⟩

theorem Positive.llpo (h : Positive m w k) (p : 0 < m) : LLPO := by
  obtain ⟨L,_,s⟩ := h
  apply binary_limit.mp
  intro t P a
  let g : Signals := fun i b n => if i = 0 then t b n else true
  have h : InputRows m g := by
    constructor
    · intro i n
      obtain ⟨b,e⟩ := (fork_finite P).mp a n
      refine ⟨b,fun j l => ?_⟩
      unfold g
      split
      · exact e j l
      rfl
    exact fun _ l _ _ => ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le p l))
  obtain ⟨_,_,u,_⟩ := (s g h).2
  exact (fork_full P).mpr ⟨_,fun j => u.selects 0 j⟩

def trigger (u : Word m) (r : Nat → Bool) : Signals :=
  fun i b n => if r n then permit (point u) i b else true

theorem trigger_input (u : Word m) (r : Nat → Bool) : InputRows m (trigger u r) := by
  have e (i : Nat) : permit (point u) i (onWord u i) = true := by
    by_cases small : i < m
    · exact (permit_read _ ⟨i,small⟩ _).mpr (by
        rw [show onWord u i = u ⟨i,small⟩ from onWord_read u ⟨i,small⟩]
        exact (matches_point u u).mpr rfl _)
    rw [permit,dite_eq_right small]
  refine ⟨fun i _ => ⟨onWord u i,fun j _ => ?_⟩,fun i l b j => ?_⟩
  · rw [trigger,e,ite_self]
  rw [trigger,permit,dite_eq_right (Nat.not_lt.mpr l),ite_self]

theorem trigger_forces (u : Word m) {r : Nat → Bool} (e : r n = true) {G : Fin w → ReplyTree}
    {i : Fin w} (t : CorrectTree (trigger u r) (G i)) : Hit (point u) (extractBits m G) := by
  refine ⟨i,fun j => (permit_read _ j _).mp ?_⟩
  have y := t.selects j.val n
  rwa [trigger,ite_eq_left e] at y

/- Only the two stabilization witnesses and continuity at the
   unrestricted input are needed. No bound on changes is used. -/
theorem stability_lpo (d : w < 2^m) (h : FiniteUse m L)
    (s : ∀ f, InputRows m f → Settles L f) : LPO := by
  intro r
  have a := (Fixed.initial m).input
  obtain ⟨b,_,_,same⟩ := s unrestricted a
  obtain ⟨u,bad⟩ := missed_point d (extractBits m (L unrestricted b))
  have input := trigger_input u r
  obtain ⟨t,i,yes,still⟩ := s _ input
  obtain ⟨j,seen⟩ := h _ a (max t b)
  rcases through_cases r j with all|hit
  · right
    have e := seen _ input (fun _ _ _ l => (ite_eq_right (Bool.eq_false_iff.mp (all _ l))).symm)
    rw [same _ (Nat.le_max_right ..),still _ (Nat.le_max_left ..)] at e
    intro n
    exact Bool.eq_false_iff.mpr (fun q => bad (e.symm ▸ trigger_forces u q yes))
  exact .inl hit

theorem positive_small (d : w < 2^m) :
    (Positive m w k ↔ Enough w k (blank m) ∧ LPO) ∧ (PositiveOnline m w k ↔ Positive m w k) := by
  have lower (h : Positive m w k) : Enough w k (blank m) ∧ LPO := by
    refine ⟨h.enough,?_⟩
    obtain ⟨_,u,a⟩ := h
    exact stability_lpo d u (fun f e => (a f e).2)
  have upper (h : Enough w k (blank m) ∧ LPO) : PositiveOnline m w k := by
    cases k with
    | zero => exact h.1.elim
    | succ k =>
      refine ⟨learning m w k,learning_causal _ _ _,fun f t => ⟨learning_budget t.1 h.1,?_⟩⟩
      obtain ⟨_,a⟩ := h.2.stationary t.1 m
      exact learning_settles t h.1 a
  exact ⟨⟨lower,fun e => (upper e).positive⟩,⟨PositiveOnline.positive,fun e => upper (lower e)⟩⟩

theorem finite_choices {F : Fin m → Bool → Prop} (h : ∀ i, ∃ b, F i b) :
    ∃ u : Word m, ∀ i, F i (u i) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨b,e⟩ := h 0
    obtain ⟨u,a⟩ := ih (F := fun i => F i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases b u,fun i => ?_⟩
    cases i using Fin.cases
    · exact e
    exact a _

theorem select_finite (h : InputRows m f) (p : m = 0 ∨ LLPO) :
    ∃ u : Word m, Selects f (onWord u) := by
  have every (i : Fin m) : ∃ b, soundChoice f i.val b := by
    rcases p with rfl|a
    · exact Fin.elim0 i
    let P := rowTest f i.val
    exact (fork_full P).mp ((binary_limit.mpr a) (f i.val) ((fork_finite P).mpr (h.1 i.val)))
  obtain ⟨u,e⟩ := finite_choices (F := fun i : Fin m => soundChoice f i.val) every
  refine ⟨u,fun i => ?_⟩
  rcases Nat.lt_or_ge i m with a|a
  · rw [show onWord u i = u ⟨i,a⟩ from onWord_read u ⟨i,a⟩]
    exact e ⟨i,a⟩
  exact h.2 i a _

theorem positive_large (d : 2^m ≤ w) :
    (Positive m w k ↔ 0 < k ∧ (m = 0 ∨ LLPO)) ∧ (PositiveOnline m w k ↔ Positive m w k) := by
  have lower (h : Positive m w k) : 0 < k ∧ (m = 0 ∨ LLPO) := by
    constructor
    · cases k
      · exact h.enough.elim
      exact Nat.zero_lt_succ _
    rcases Nat.eq_zero_or_pos m with e|e
    · exact .inl e
    exact .inr (h.llpo e)
  have upper (h : 0 < k ∧ (m = 0 ∨ LLPO)) : PositiveOnline m w k := by
    obtain ⟨M,e⟩ := (exact_cardinality ..).mpr d
    refine ⟨fun _ _ => family M,fun _ _ _ _ => rfl,fun f a => ⟨?_,?_⟩⟩
    · cases k
      · exact (Nat.lt_irrefl _ h.1).elim
      exact fun _ _ _ _ ne => (ne rfl).elim
    obtain ⟨u,t⟩ := select_finite a h.2
    obtain ⟨i,p⟩ := e u
    rw [← (same_word_iff ..).mp p] at t
    exact ⟨0,i,withChoices_correct t,fun _ _ => rfl⟩
  exact ⟨⟨lower,fun e => (upper e).positive⟩,⟨PositiveOnline.positive,fun e => upper (lower e)⟩⟩

end OathKernel
