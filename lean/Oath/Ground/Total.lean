import Oath.Ground.Bridge

namespace Oath.Ground

variable {T S : Type} {a : T → T → Prop} {b : S → S → Prop}

/-- Inductive termination for a predicate transformer. Each step proves
    a postcondition and continues from every state satisfying it. -/
inductive Eventually (move : T → (T → Prop) → Prop) (goal : T → Prop) : T → Prop where
  | done (x : T) : goal x → Eventually move goal x
  | step (x : T) (post : T → Prop) : move x post →
      (∀ y, post y → Eventually move goal y) → Eventually move goal x

def must (r : T → T → Prop) (x : T) (p : T → Prop) :=
  (∃ y, r x y) ∧ ∀ y, r x y → p y

/-- A terminating region must be enabled until its exit. Retain the
    safety invariant at every intermediate state, including the exit. -/
theorem block (safe done : T → Prop) (rank : T → Nat)
    (step : ∀ x, safe x → done x ∨ must a x (fun y => safe y ∧ rank y < rank x))
    (t : T) (h : safe t) :
    Eventually (must a) (fun y => safe y ∧ done y) t ∧
    ∀ n y, Path (fun x z => ¬done x ∧ a x z) t n y → safe y := by
  constructor
  · suffices ∀ n x, safe x → rank x < n →
        Eventually (must a) (fun y => safe y ∧ done y) x from
      this (rank t + 1) t h (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => exact fun _ _ z => False.elim (Nat.not_lt_zero _ z)
    | succ n ih =>
      intro x ok bound
      rcases step x ok with d | next
      · exact .done _ ⟨ok,d⟩
      · exact .step _ _ next fun y p =>
          ih y p.1 (Nat.lt_of_lt_of_le p.2 (Nat.le_of_lt_succ bound))
  · intro n y w
    induction w with
    | nil => exact h
    | more _ e ih => exact (((step _ ih).resolve_left e.1).2 _ e.2).1

/-- Induct on the source termination proof, using the rank for target
    edges that stay at the same source state. The target must separately
    establish enabledness and handle terminal source states. -/
theorem transfer (l : Link a b) (p : S → Prop) (q : T → Prop)
    (terminal : ∀ {i j}, p i → b i j → False)
    (finish : ∀ {x i}, l.rel x i → p i → Eventually (must a) q x)
    (live : ∀ {x i}, l.rel x i → (∃ j, b i j) → q x ∨ ∃ y, a x y)
    {t : T} {s : S} (h : l.rel t s) (e : Eventually (must b) p s) :
    Eventually (must a) q t := by
  suffices ∀ {n i x}, Path b s n i → l.rel x i → Eventually (must a) q x from
    this .nil h
  clear h
  induction e with
  | done _ ok =>
    intro n i x path r
    rcases first path with ⟨_,rfl⟩ | ⟨_,_,edge,_⟩
    · exact finish r ok
    · exact False.elim (terminal ok edge)
  | step s mid step _ ih =>
    have later : ∀ {v m j y}, b s v → Path b v m j → l.rel y j → Eventually (must a) q y :=
      fun edge => ih _ (step.2 _ edge)
    intro n i x path r
    rcases first path with ⟨_,rfl⟩ | ⟨_,_,edge,rest⟩
    · suffices ∀ k x, l.rel x s → l.rank x s < k → Eventually (must a) q x from
        this _ x r (Nat.lt_succ_self _)
      intro k
      induction k with
      | zero => exact fun _ _ z => False.elim (Nat.not_lt_zero _ z)
      | succ k rec =>
        intro x rx bound
        rcases live rx step.1 with ok | enabled
        · exact .done _ ok
        refine .step x (a x) ⟨enabled,fun _ f => f⟩ ?_
        intro y f
        obtain ⟨_,_,w,g,drop⟩ := l.next rx f
        rcases first w with ⟨z,rfl⟩ | ⟨_,_,edge,rest⟩
        · exact rec y g (Nat.lt_of_lt_of_le (drop z) (Nat.le_of_lt_succ bound))
        · exact later edge rest g
    · exact later edge rest r

theorem noStall (t : T) (p : T → Prop) (loop : a t t) (miss : ¬p t) :
    ¬Eventually (must a) p t := by
  intro h
  induction h with
  | done _ h => exact miss h
  | step t _ h _ ih => exact ih t (h.2 _ loop) loop miss

theorem branches :
    Eventually (must (fun x y : Bool => x = false ∧ y = true)) (· = true) false ∧
    ¬Eventually (must (fun x _ : Bool => x = false)) (· = true) false :=
  ⟨.step _ (· = true) ⟨⟨true,rfl,rfl⟩,fun _ e => e.2⟩ (fun _ h => .done _ h),
   noStall false _ rfl Bool.false_ne_true⟩

-- A successful exit can hide an intermediate state outside both endpoints.
theorem endpoints :
    Eventually (must (fun x y : Nat => y = x+1)) (· = 2) 0 ∧
    Path (fun x y : Nat => y = x+1) 0 1 1 ∧ (1 : Nat) ≠ 0 ∧ (1 : Nat) ≠ 2 :=
  ⟨.step _ (· = 1) ⟨⟨1,rfl⟩,fun _ => id⟩ (by
     rintro _ rfl
     exact .step _ (· = 2) ⟨⟨2,rfl⟩,fun _ => id⟩ fun _ h => .done _ h),
   .more .nil rfl,by decide,by decide⟩

theorem vacuity :
    Eventually (fun _ p => ∀ y : Unit, False → p y) (fun _ => False) () ∧
    ¬Eventually (must (fun _ _ : Unit => False)) (fun _ => False) () := by
  refine ⟨.step _ (fun _ => False) (fun _ => id) (fun _ h => .done _ h),?_⟩
  intro h
  cases h with
  | done _ f => exact f
  | step _ _ h _ => exact h.1.elim fun _ e => e

end Oath.Ground
