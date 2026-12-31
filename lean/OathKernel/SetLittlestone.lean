import OathKernel.Arrays

/- Raman, Subedi and Tewari (COLT 2024), Definition 7, on a singleton
   instance space. A label is a whole matrix. Feedback can be any face,
   including a face incomparable with the current one. The hypothesis
   list contains precisely the constant labels of points still possible. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

namespace Feedback

variable {m w k n : Nat} {p q r : Face m} {M : Matrix w m}

def repeatWord (w : Nat) (u : Word m) : Matrix w m := fun _ => u

def hypotheses (w : Nat) (p : Face m) :=
  ((cube m).filter (matchesBit p)).map (repeatWord w)

def retain (H : List (Matrix w m)) (q : Face m) := H.filter (hitsBit q)
def Models (H : List (Matrix w m)) (p : Face m) :=
  ∀ M, M ∈ H ↔ ∃ u, Matches p u ∧ M = repeatWord w u

variable {H : List (Matrix w m)}

theorem initial (w : Nat) (p : Face m) : Models (hypotheses w p) p := by
  intro M
  simp only [hypotheses,List.mem_map,List.mem_filter,matches_bit]
  exact ⟨fun ⟨u,⟨_,h⟩,e⟩ => ⟨u,h,e.symm⟩,fun ⟨u,h,e⟩ => ⟨u,⟨cube_all _ _,h⟩,e.symm⟩⟩

theorem Models.nonempty (h : Models H p) : ∃ M, M ∈ H :=
  ⟨_,(h _).mpr ⟨_,fill_matches p false,rfl⟩⟩

theorem Models.update (h : Models H p) (pos : 0 < w) (q : Face m) (M) :
    M ∈ retain H q ↔ ∃ u, Matches p u ∧ Matches q u ∧ M = repeatWord w u := by
  rw [retain,List.mem_filter,h,hits_bit]
  constructor
  · rintro ⟨⟨u,t,rfl⟩,_,e⟩
    exact ⟨u,t,e,rfl⟩
  rintro ⟨u,t,e,rfl⟩
  exact ⟨⟨u,t,rfl⟩,⟨0,pos⟩,e⟩

theorem Models.subface (h : Models H p) (pos : 0 < w) (l : Narrows p q) :
    Models (retain H q) q := by
  intro M
  rw [h.update pos]
  exact ⟨fun ⟨u,_,e,t⟩ => ⟨u,e,t⟩,fun ⟨u,e,t⟩ => ⟨u,e.undo l,e,t⟩⟩

def meet (p q : Face m) : Face m := fun i => (p i).or (q i)

theorem meet_left (p q : Face m) : Narrows p (meet p q) := by
  intro i a h
  rw [meet,h]; rfl

theorem meet_right {u : Word m} (a : Matches p u) (b : Matches q u) :
    Narrows q (meet p q) := by
  intro i v h
  rw [meet,h]
  cases e : p i with
  | none => rfl
  | some t => rw [← a _ _ e,b _ _ h]; rfl

theorem meet_both {u : Word m} (a : Matches p u) (b : Matches q u) :
    Matches (meet p q) u := by
  intro i v h
  rw [meet] at h
  cases e : p i with
  | none => rw [e] at h; exact b _ _ h
  | some t =>
    rw [e] at h
    exact (a _ _ e).trans (Option.some.inj h)

theorem Models.intersection (h : Models H p) (pos : 0 < w) (e : ∃ M, M ∈ retain H q) :
    Narrows q (meet p q) ∧ Models (retain H q) (meet p q) := by
  obtain ⟨M,t⟩ := e
  obtain ⟨u,a,b,_⟩ := (h.update pos _ _).mp t
  have r := meet_right a b
  refine ⟨r,fun z => ?_⟩
  rw [h.update pos]
  exact ⟨fun ⟨v,f,g,e⟩ => ⟨v,meet_both f g,e⟩,
    fun ⟨v,l,e⟩ => ⟨v,l.undo (meet_left p q),l.undo r,e⟩⟩

def project (p : Face m) (M : Matrix w m) : Matrix w m :=
  fun i j => (p j).getD (M i j)

theorem projects (pos : 0 < w) (p : Face m) (M : Matrix w m) : Hit p (project p M) := by
  refine ⟨⟨0,pos⟩,fun i b h => ?_⟩
  rw [project,h]; rfl

theorem keeps (l : Narrows p q) (e : Hit q M) : Hit q (project p M) := by
  obtain ⟨i,u⟩ := e
  refine ⟨i,fun j b h => ?_⟩
  rw [project,u _ _ h]
  cases f : p j with
  | none => rfl
  | some a => rw [Option.some.inj ((l j a f).symm.trans h)]; rfl

theorem narrower (e : Enough w k p) (l : Narrows p q) : Enough w k q := by
  have pos := e.width
  cases k with
  | zero => exact e.elim
  | succ k =>
    obtain ⟨M,_,u⟩ := e
    exact ⟨_,projects pos q M,fun r h t => u _ (l.trans h) (fun v => t (keeps h v))⟩

/- Full prediction branching: each matrix labels an outgoing edge.
   At each leaf one hypothesis must have survived the entire path. -/
inductive MistakeTree (w m : Nat) where
  | leaf
  | node (edge : Matrix w m → Face m) (child : Matrix w m → MistakeTree w m)

def Legal (H : List (Matrix w m)) : Nat → MistakeTree w m → Prop
  | 0,.leaf => ∃ M, M ∈ H
  | k+1,.node edge child => ∀ M, ¬Hit (edge M) M ∧ Legal (retain H (edge M)) k (child M)
  | _,_ => False

def Shattered (H : List (Matrix w m)) (k : Nat) := ∃ t, Legal H k t

theorem Legal.nonempty {t : MistakeTree w m} (h : Legal H k t) : ∃ M, M ∈ H := by
  induction k generalizing H t with
  | zero => cases t <;> first | exact h | exact False.elim h
  | succ k ih =>
    cases t with
    | leaf => exact False.elim h
    | node edge child =>
      obtain ⟨M,a⟩ := ih (h (fun _ _ => false)).2
      exact ⟨M,(List.mem_filter.mp a).1⟩

/- A decision procedure derived from the tree definition itself. -/
def shatterBit (H : List (Matrix w m)) : Nat → Bool
  | 0 => !H.isEmpty
  | k+1 => (matrices m w).all fun M => (faces m).any fun q =>
      !hitsBit q M && shatterBit (retain H q) k

theorem shatter_step (H : List (Matrix w m)) (k : Nat) :
    shatterBit H (k+1) = true ↔ ∀ M : Matrix w m, ∃ q, ¬Hit q M ∧ shatterBit (retain H q) k = true := by
  simp only [shatterBit,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,hits_bit]
  constructor
  · intro h M
    obtain ⟨q,_,u⟩ := h M (matrices_all ..)
    exact ⟨q,u⟩
  intro h M _
  obtain ⟨q,u⟩ := h M
  exact ⟨q,faces_all ..,u⟩

def feedback (H : List (Matrix w m)) (k : Nat) (M : Matrix w m) :=
  ((faces m).find? fun q => !hitsBit q M && shatterBit (retain H q) k).getD (blank m)

def realize (H : List (Matrix w m)) : Nat → MistakeTree w m
  | 0 => .leaf
  | k+1 => .node (feedback H k) (fun M => realize (retain H (feedback H k M)) k)

theorem realize_legal (h : shatterBit H k = true) : Legal H k (realize H k) := by
  induction k generalizing H with
  | zero =>
    cases H with
    | nil => contradiction
    | cons => exact ⟨_,List.mem_cons_self⟩
  | succ k ih =>
    rw [realize,Legal]
    intro M
    have t : ¬Hit (feedback H k M) M ∧ shatterBit (retain H (feedback H k M)) k = true := by
      unfold feedback
      cases e : (faces m).find? (fun q => !hitsBit q M && shatterBit (retain H q) k) with
      | none =>
        obtain ⟨q,v,u⟩ := (shatter_step ..).mp h M
        have a := List.find?_eq_none.mp e q (faces_all ..)
        simp only [u,Bool.and_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,hits_bit] at a
        exact (a v).elim
      | some q =>
        have a := List.find?_some e
        simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,hits_bit] at a
        exact a
    exact ⟨t.1,ih t.2⟩

theorem shatter_exact (H : List (Matrix w m)) (k : Nat) :
    shatterBit H k = true ↔ Shattered H k := by
  refine ⟨fun h => ⟨_,realize_legal h⟩,?_⟩
  rintro ⟨t,h⟩
  induction k generalizing H t with
  | zero =>
    obtain ⟨_,e⟩ := Legal.nonempty h
    cases H
    · contradiction
    rfl
  | succ k ih =>
    cases t with
    | leaf => exact False.elim h
    | node edge child =>
      exact (shatter_step ..).mpr (fun M => ⟨edge M,(h M).1,ih _ _ (h M).2⟩)

theorem losing_face (pos : 0 < w) (e : ¬Enough w (k+1) p) (M : Matrix w m) :
    ∃ q, Narrows p q ∧ ¬Hit q M ∧ ¬Enough w k q := by
  let t (q : Face m) := narrowsBit p q && !hitsBit q M && !enoughBit w k q
  have spec (q) : t q = true ↔ Narrows p q ∧ ¬Hit q M ∧ ¬Enough w k q := by
    simp only [t,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,hits_bit,
      narrows_bit,enough_bit,and_assoc]
  cases a : (faces m).find? t with
  | some q => exact ⟨q,(spec _).mp (List.find?_some a)⟩
  | none =>
    apply False.elim
    apply e
    refine ⟨_,projects pos p M,fun q l u => ?_⟩
    rw [← enough_bit]
    apply Decidable.not_not.mp
    intro no
    exact List.find?_eq_none.mp a q (faces_all ..)
      ((spec _).mpr ⟨l,fun v => u (keeps l v),fun t => no ((enough_bit ..).mpr t)⟩)

theorem shatter_face (h : Models H p) (pos : 0 < w) (k : Nat) :
    shatterBit H k = true ↔ ¬Enough w k p := by
  induction k generalizing H p with
  | zero => exact ⟨fun _ e => e,(fun _ => (shatter_exact ..).mpr ⟨.leaf,h.nonempty⟩)⟩
  | succ k ih =>
    rw [shatter_step]
    constructor
    · rintro t ⟨M,_,u⟩
      obtain ⟨q,miss,s⟩ := t M
      have ex := Legal.nonempty (realize_legal s)
      obtain ⟨right,models⟩ := h.intersection pos ex
      exact (ih models).mp s (u _ (meet_left p q) (fun v => miss (v.undo right)))
    intro lose M
    obtain ⟨q,b,miss,e⟩ := losing_face pos lose M
    exact ⟨q,miss,(ih (h.subface pos b)).mpr e⟩

theorem no_tree (h : Models H p) (pos : 0 < w) (k : Nat) :
    Enough w k p ↔ ¬Shattered H k := by
  rw [← shatter_exact,shatter_face h pos,← enough_bit]
  exact ⟨fun t e => e t,Decidable.not_not.mp⟩

theorem full_budget (p : Face m) (pos : 0 < w) : Enough w (m+1) p := by
  apply narrower _ (Narrows.start p)
  clear p
  induction m with
  | zero => exact zero_cube pos 0
  | succ m ih => exact (array_step ..).mpr ⟨0,Nat.zero_le _,array_zero _ pos,ih⟩

def highest (H : List (Matrix w m)) : Nat → Nat
  | 0 => 0
  | n+1 => if shatterBit H (n+1) then n+1 else highest H n

def SetLittlestoneDim (H : List (Matrix w m)) := highest H m

theorem highest_exact (h : Models H p) (pos : 0 < w)
    (e : Enough w (n+1) p) : ¬Enough w (highest H n) p ∧ Enough w (highest H n + 1) p := by
  induction n with
  | zero => exact ⟨fun a => a,e⟩
  | succ n ih =>
    rw [highest]
    split
    next t => exact ⟨(shatter_face h pos _).mp t,e⟩
    next t =>
      apply ih
      rw [shatter_face h pos,← enough_bit] at t
      exact (enough_bit ..).mp (Decidable.not_not.mp t)

theorem monotone (h : Enough w k p) (l : k ≤ n) : Enough w n p := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.more

theorem dimension_spec (h : Models H p) (pos : 0 < w) (k : Nat) :
    Enough w k p ↔ SetLittlestoneDim H < k := by
  obtain ⟨lower,upper⟩ := highest_exact h pos (full_budget p pos)
  exact ⟨fun e => Nat.lt_of_not_ge (fun l => lower (monotone e l)),monotone upper⟩

theorem greatest_depth (h : Models H p) (pos : 0 < w) (k : Nat) :
    Shattered H k ↔ k ≤ SetLittlestoneDim H := by
  rw [← shatter_exact,shatter_face h pos,dimension_spec h pos]
  exact Nat.not_lt

end Feedback

open Feedback in
theorem set_littlestone {m w : Nat} (pos : 0 < w) (k : Nat) (p : Face m) :
    Enough w k p ↔ SetLittlestoneDim (hypotheses w p) < k :=
  dimension_spec (initial w p) pos k

end OathKernel
