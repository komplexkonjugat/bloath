import OathKernel.Bounds

/- A single indexed binary source asks row i after i zeros. Its reply
   remembers the successful test, including across trailing silent moves.
   The proof constructs no simultaneous waiting bounds. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

namespace Waiting

abbrev Rows := Nat → Nat → Bool
abbrev Place := Bool × Nat
abbrev State := Place × Nat
def start : State := ((false,0),0)
def index : Indexing State := (indexBool.prod indexNat).prod indexNat

def turn (a : Rows) : Place → Nat → Bool
  | _,0 => true
  | (false,i),n+1 => !(a i n)
  | (true,_),_+1 => false

def response (a : Rows) : Place → Nat → Option (Bool × Place)
  | (false,i),0 => some (false,false,i+1)
  | (false,i),n+1 => if a i n then some (true,true,n) else none
  | (true,n),0 => some (false,true,n)
  | (true,n),1 => some (true,true,n)
  | (true,_),_+2 => none

def enabled (a : Rows) (u : Place) (n : Nat) :=
  (List.range n).all (turn a u)

theorem enabled_iff (a : Rows) (u : Place) (n : Nat) :
    enabled a u n = true ↔ ∀ j, j < n → turn a u j = true := by
  simp only [enabled,List.all_eq_true,List.mem_range]

def queue (a : Rows) : Schedule Place where
  rotate u n := turn a u n = true
  offer u n b v := enabled a u n = true ∧ response a u n = some (b,v)
  reaches h := (enabled_iff ..).mp h.1
  unique h k := Prod.mk.inj (Option.some.inj (h.2.symm.trans k.2))

def source (a : Rows) := (queue a).raw

variable {a : Rows} {n i j : Nat}

def immediate (a : Rows) (z : State) : Option Bool → List State
  | none => if turn a z.1 z.2 then [(z.1,z.2+1)] else []
  | some b =>
    match response a z.1 z.2 with
    | none => []
    | some (c,v) => if enabled a z.1 z.2 ∧ b = c then [(v,0)] else []

theorem listed (a : Rows) : Listed (source a) := by
  have mem (A : Prop) [Decidable A] (y z : State) :
      y ∈ (if A then [z] else []) ↔ A ∧ y = z := by
    by_cases h : A <;> simp [h]
  refine ⟨immediate a,?_⟩
  rintro ⟨u,n⟩ (_|b) ⟨v,j⟩
  · exact mem _ _ _
  simp only [immediate,source,Schedule.raw,queue]
  cases response a u n with
  | none => simp
  | some r =>
    obtain ⟨c,w⟩ := r
    simp only [mem,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun ⟨⟨h,e⟩,s,t⟩ => ⟨⟨h,e.symm,s.symm⟩,t⟩,
      fun ⟨⟨h,e,s⟩,t⟩ => ⟨⟨h,e.symm⟩,s.symm,t⟩⟩

theorem stopsAt (u : Place) (p : turn a u n = false) (le : j ≤ n) :
    Acc (SilentOrder (source a)) (u,j) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at e
    subst j
    apply Acc.intro
    rintro y ⟨t,_⟩
    exact (Bool.noConfusion (p.symm.trans t))
  | succ k ih =>
    apply Acc.intro
    rintro y ⟨_,rfl⟩
    exact ih (j := j+1) (by rw [e,Nat.succ_add,Nat.add_succ])

theorem accessible (r : Rising a) (h : ∀ i, ∃ n, a i n = true) :
    AccessibleSilent (source a) := by
  constructor
  rintro ⟨⟨_|_,i⟩,m⟩
  · obtain ⟨n,t⟩ := h i
    have last : turn a (false,i) (max n m + 1) = false := by
      rw [turn,r i n _ (Nat.le_max_left ..) t]; rfl
    exact stopsAt _ last (Nat.le_succ_of_le (Nat.le_max_right ..))
  exact stopsAt _ (n := m+1) rfl (Nat.le_succ _)

theorem first_success (t : a i n = true) :
    ∃ k, a i k = true ∧ enabled a (false,i) (k+1) = true := by
  suffices ∀ m, m ≤ n → enabled a (false,i) (m+1) = true →
      ∃ k, a i k = true ∧ enabled a (false,i) (k+1) = true from
    this 0 (Nat.zero_le _) rfl
  intro m le
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d generalizing m with
  | zero =>
    rw [Nat.add_zero] at e
    subst m
    exact fun h => ⟨n,t,h⟩
  | succ d ih =>
    intro p
    cases u : a i m with
    | true => exact ⟨m,u,p⟩
    | false =>
      apply ih (m+1) (by rw [e,Nat.succ_add,Nat.add_succ])
      apply (enabled_iff ..).mpr
      intro j lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with q|rfl
      · exact (enabled_iff ..).mp p _ q
      rw [turn,u]; rfl

theorem available (h : ∀ i, ∃ n, a i n = true) (u : Place) (b : Bool) :
    ∃ j v, (queue a).offer u j b v := by
  rcases u with ⟨_|_,i⟩ <;> cases b
  · exact ⟨0,(false,i+1),rfl,rfl⟩
  · obtain ⟨_,t⟩ := h i
    obtain ⟨k,q,v⟩ := first_success t
    exact ⟨k+1,(true,k),v,by rw [response,q]; rfl⟩
  · exact ⟨0,(true,i),rfl,rfl⟩
  exact ⟨1,(true,i),rfl,rfl⟩

theorem observations (h : ∀ i, ∃ n, a i n = true) :
    AllObservations (source a) start := by
  have ans : Answers (source a) start := by
    refine answers_by (P := fun z => z.2 = 0) (fun _ => True.intro) ?_ rfl
    rintro ⟨u,j⟩ hj b
    change j = 0 at hj
    subst j
    obtain ⟨n,v,t⟩ := available h u b
    exact ⟨(v,0),n+1,(Schedule.seek ((queue a).reaches t)).join
      (Path.one (e := some b) ⟨t,rfl⟩),rfl⟩
  exact ⟨Schedule.binary _,fun _ => True.intro,Pass.behavior ans,Pass.finite ans⟩

theorem read_row {g : List Bool → State}
    (init : g [] = start) (step : ∀ w b, EmitsOne (source a) (g w) b (g (b::w))) (i : Nat) :
    a i (g (true :: List.replicate i false)).1.2 = true := by
  have atRow : (g (List.replicate i false)).1 = (false,i) := by
    induction i with
    | zero => rw [List.replicate_zero,init]; rfl
    | succ i ih =>
      rw [List.replicate_succ]
      obtain ⟨_,p⟩ := step (List.replicate i false) false
      obtain ⟨j,_,e⟩ := Schedule.visible (D := queue a) p
      rw [ih] at e
      cases j with
      | zero => exact (Prod.mk.inj (Option.some.inj e)).2.symm
      | succ j => simp [response] at e
  obtain ⟨_,p⟩ := step (List.replicate i false) true
  obtain ⟨j,_,e⟩ := Schedule.visible (D := queue a) p
  rw [atRow] at e
  cases j with
  | zero => simp [response] at e
  | succ j =>
    rw [response] at e
    split at e
    next t =>
      rw [← (Prod.mk.inj (Option.some.inj e)).2]
      exact t
    contradiction

end Waiting

theorem AccessibleHistory.bounds (p : AccessibleHistory) : Bounds Nat := by
  intro a r h
  obtain ⟨g,e,t⟩ := p Waiting.index _ _ (Waiting.listed a)
    (Waiting.accessible r h) (Waiting.observations h)
  exact ⟨fun i => (g (true :: List.replicate i false)).1.2,Waiting.read_row e t⟩

theorem UniformReplies.bounds (p : UniformReplies) : Bounds Nat := AccessibleHistory.bounds p.history

theorem uniform_cost : UniformReplies ↔ WKL ∧ Bounds Nat :=
  ⟨fun p => ⟨single_iff_wkl.mp p.single,p.bounds⟩,fun p => p.1.uniform p.2⟩

theorem history_uniform : AccessibleHistory ↔ UniformReplies :=
  ⟨fun p => (single_iff_wkl.mp p.single).uniform p.bounds,UniformReplies.history⟩

theorem history_cost : AccessibleHistory ↔ WKL ∧ Bounds Nat :=
  history_uniform.trans uniform_cost

theorem resolver_cost :
    (SingleReplies ↔ WKL) ∧ (BoundedUniformReplies ↔ WKL) ∧
    (AccessibleHistory ↔ UniformReplies) ∧ (UniformReplies ↔ WKL ∧ Bounds Nat) :=
  ⟨single_iff_wkl,bounded_iff_wkl,history_uniform,uniform_cost⟩

/-- Neither side of this equivalence is asserted. -/
theorem exact_extra : (WKL → UniformReplies) ↔ (WKL → Bounds Nat) :=
  ⟨fun p w => UniformReplies.bounds (p w),fun p w => w.uniform (p w)⟩

end OathKernel
