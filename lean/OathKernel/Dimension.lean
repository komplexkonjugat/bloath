import OathKernel.Stability

/- A restriction of the Boolean cube is equivalent, for the revision
   problem, to a new cube on just the still free coordinates. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {m n w k : Nat} {p : Face m} {q : Face n} {a : Bool} {A : Type}

def front (x : A) (v : Fin m → A) : Fin (m+1) → A := Fin.cases x v
def omitFront (v : Fin (m+1) → A) : Fin m → A := fun i => v i.succ

theorem front_rest (v : Fin (m+1) → A) : front (v 0) (omitFront v) = v := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Narrows.rest {p q : Face (m+1)} (e : Narrows p q) :
    Narrows (omitFront p) (omitFront q) := fun i => e i.succ

theorem Narrows.front {p q : Face m} {x y : Option Bool} (e : Narrows p q)
    (h : ∀ b, x = some b → y = some b) : Narrows (OathKernel.front x p) (OathKernel.front y q) := by
  intro i
  cases i using Fin.cases
  · exact h
  exact e _

def dimension : {m : Nat} → Face m → Nat
  | 0, _ => 0
  | _+1, p => match p 0 with
    | none => dimension (omitFront p) + 1
    | some _ => dimension (omitFront p)

theorem dimension_le (p : Face m) : dimension p ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [dimension]
    cases p 0
    · exact Nat.succ_le_succ (ih _)
    exact Nat.le_succ_of_le (ih _)

theorem dimension_blank (m : Nat) : dimension (blank m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem blank_succ (m : Nat) : front none (blank m) = blank (m+1) :=
  front_rest (blank (m+1))

theorem dimension_full (p : Face m) (h : m ≤ dimension p) : p = blank m := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    rw [dimension] at h
    have a := front_rest p
    cases e : p 0 with
    | some b =>
      rw [e] at h
      exact (Nat.not_succ_le_self _ (Nat.le_trans h (dimension_le _))).elim
    | none =>
      rw [e] at h
      rw [e,ih _ (Nat.le_of_succ_le_succ h),blank_succ] at a
      exact a.symm

/- An instance map pulls back restrictions and sends answers forward. -/
structure FaceMap (p : Face m) (q : Face n) where
  pull : Face n → Face m
  row : Word m → Word n
  start : pull q = p
  mono : ∀ {r s}, Narrows r s → Narrows (pull r) (pull s)
  correct : ∀ {r v}, Narrows q r → Matches (pull r) v → Matches r (row v)

theorem FaceMap.enough (f : FaceMap p q) (e : Enough w k p) : Enough w k q := by
  suffices ∀ r, Narrows q r → Enough w k (f.pull r) → Enough w k r from
    this q (.refl _) (by rwa [f.start])
  clear e
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    rintro r sub ⟨M,⟨i,u⟩,h⟩
    refine ⟨fun i => f.row (M i),⟨i,f.correct sub u⟩,fun s t bad => ?_⟩
    apply ih _ (sub.trans t)
    apply h _ (f.mono t)
    exact fun ⟨j,a⟩ => bad ⟨j,f.correct (sub.trans t) a⟩

def FaceMap.both (f : FaceMap p q) :
    FaceMap (front none p) (front none q) where
  pull s := front (s 0) (f.pull (omitFront s))
  row v := front (v 0) (f.row (omitFront v))
  start := congrArg (front none) f.start
  mono e := (f.mono (Narrows.rest e)).front (e 0)
  correct := by
    intro r v t e i
    cases i using Fin.cases
    · exact e 0
    exact f.correct (Narrows.rest t) (v := omitFront v) (fun j => e j.succ) _

def FaceMap.left (f : FaceMap p q) (b : Option Bool) :
    FaceMap (front b p) q where
  pull r := front b (f.pull r)
  row v := f.row (omitFront v)
  start := congrArg (front b) f.start
  mono t := (f.mono t).front (fun _ => id)
  correct := fun t e => f.correct t (fun j => e j.succ)

def FaceMap.right (f : FaceMap p q) (b : Bool) :
    FaceMap p (front (some b) q) where
  pull r := f.pull (omitFront r)
  row v := front b (f.row v)
  start := f.start
  mono t := f.mono (Narrows.rest t)
  correct := by
    intro r v t e i
    cases i using Fin.cases
    · exact fun _ u => Option.some.inj ((t 0 b rfl).symm.trans u)
    exact f.correct (Narrows.rest t) e _

def FaceMap.identity (p : Face m) : FaceMap p p :=
  ⟨id,id,rfl,fun t => t,fun _ e => e⟩

def FaceMap.cube {m : Nat} (p : Face m) :
    FaceMap p (blank (dimension p)) × FaceMap (blank (dimension p)) p := by
  induction m with
  | zero =>
    have same : p = blank 0 := funext (fun i => Fin.elim0 i)
    rw [same]
    exact ⟨identity _,identity _⟩
  | succ m ih =>
    obtain ⟨f,g⟩ := ih (omitFront p)
    rw [dimension]
    have e := front_rest p
    cases a : p 0 with
    | none =>
      rw [a] at e
      have u := f.both
      have v := g.both
      rw [e,blank_succ] at u v
      exact ⟨u,v⟩
    | some b =>
      rw [a] at e
      have u := f.left (some b)
      have v := g.right b
      rw [e] at u v
      exact ⟨u,v⟩

theorem dimension_exact (p : Face m) (w k : Nat) :
    Enough w k p ↔ Enough w k (blank (dimension p)) :=
  ⟨(FaceMap.cube p).1.enough,(FaceMap.cube p).2.enough⟩

theorem Enough.fewer (e : Enough w k (blank m)) (l : n ≤ m) : Enough w k (blank n) := by
  induction l with
  | refl => exact e
  | @step i _ ih =>
    rw [← blank_succ] at e
    exact ih (((FaceMap.identity (blank i)).left none).enough e)

theorem Enough.more (e : Enough w k p) : Enough w (k+1) p := by
  induction k generalizing p with
  | zero => exact e.elim
  | succ k ih =>
    obtain ⟨M,h,t⟩ := e
    exact ⟨M,h,fun _ v u => ih (t _ v u)⟩

theorem Enough.width (e : Enough w k p) : 0 < w := by
  cases k
  · exact e.elim
  obtain ⟨_,⟨i,_⟩,_⟩ := e
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt

theorem zero_cube (e : 0 < w) (k : Nat) : Enough w (k+1) (blank 0) := by
  induction k with
  | zero => exact (one_matrix ..).mpr e
  | succ _ h => exact h.more

theorem max_dimension (u : 0 < w) (k m : Nat) :
    ∃ d, d ≤ m ∧ Enough w (k+1) (blank d) ∧
      ∀ n, n ≤ m → Enough w (k+1) (blank n) → n ≤ d := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,zero_cube u _,fun _ l _ => l⟩
  | succ m ih =>
    have cases : Enough w (k+1) (blank (m+1)) ∨ ¬Enough w (k+1) (blank (m+1)) := by
      rw [← enough_bit]
      exact Decidable.em _
    rcases cases with a|a
    · exact ⟨m+1,Nat.le_refl _,a,fun _ l _ => l⟩
    obtain ⟨d,l,v,h⟩ := ih
    refine ⟨d,Nat.le_succ_of_le l,v,fun n e t => ?_⟩
    rcases Nat.lt_or_eq_of_le e with s|rfl
    · exact h n (Nat.le_of_lt_succ s) t
    exact (a t).elim

/- Strength s requires every assignment on at most s columns. -/
def CoveringArray (m w s : Nat) :=
  ∃ M : Matrix w m, ∀ q, m ≤ dimension q + s → Hit q M

theorem array_step (m w k : Nat) :
    Enough w (k+2) (blank m) ↔
      ∃ s, s ≤ m ∧ CoveringArray m w s ∧ Enough w (k+1) (blank (m-(s+1))) := by
  constructor
  · intro a
    obtain ⟨d,l,e,bound⟩ := max_dimension a.width k m
    obtain ⟨M,h,t⟩ := a
    let s := m-(d+1)
    have r : m ≤ d+(s+1) := by
      rw [Nat.add_comm s 1,← Nat.add_assoc]
      exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_refl (m-(d+1))))
        (Nat.le_of_eq (Nat.add_comm s (d+1)))
    refine ⟨s,Nat.sub_le ..,⟨M,fun q v => ?_⟩,e.fewer (Nat.sub_le_iff_le_add.mpr r)⟩
    rcases Hit.cases q M with g|g
    · exact g
    have le := bound _ (dimension_le q) ((dimension_exact ..).mp (t q (Narrows.start _) g))
    have high := Nat.le_trans v (Nat.add_le_add_right le s)
    rcases Nat.lt_or_eq_of_le l with small|eq
    · have low : d + s < m := by
        change d + (m-(d+1)) + 1 ≤ m
        rw [Nat.add_comm d, Nat.add_assoc,Nat.sub_add_cancel small]
        exact Nat.le_refl _
      exact (Nat.not_le_of_lt low high).elim
    have z : s = 0 := Nat.sub_eq_zero_of_le (by rw [eq]; exact Nat.le_succ _)
    rw [z,Nat.add_zero] at v
    rwa [dimension_full q v]
  rintro ⟨s,_,⟨M,t⟩,e⟩
  refine ⟨M,t _ (by rw [dimension_blank]; exact Nat.le_add_right ..),fun q _ miss => ?_⟩
  apply (dimension_exact ..).mpr
  have lt := Nat.lt_of_not_ge (fun l => miss (t q l))
  apply e.fewer
  exact Nat.le_sub_of_add_le (by rw [← Nat.add_assoc]; exact lt)

end OathKernel
