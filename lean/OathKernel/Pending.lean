import OathKernel.Silent

/- Local repair: Test the immediate transitions;
   a silent step consumes one test step and keeps the requested bit. -/
namespace OathKernel

set_option backward.match.sparseCases false
variable {X : Type} {S : System X Bool Unit} {x y : X} {b : Bool} {n m k : Nat}

namespace Pending

abbrev MovesList (X : Type) := X → Option Bool → List X
variable {f : MovesList X}

def choices (f : MovesList X) (x : X) (b : Bool) : List (Bool × X) :=
  (f x none).map (fun y => (false,y)) ++ (f x (some b)).map (fun y => (true,y))

theorem pending (r : ListsTurns S f) : (false,y) ∈ choices f x b ↔ S.turn x none y := by
  unfold ListsTurns at r
  simp [choices,r]
theorem answered (r : ListsTurns S f) : (true,y) ∈ choices f x b ↔ S.turn x (some b) y := by
  unfold ListsTurns at r
  simp [choices,r]

def keep (u : X → Bool → Bool) (b : Bool) (p : Bool × X) : Bool :=
  if p.1 then u p.2 false && u p.2 true else u p.2 b

theorem keep_mono {u v : X → Bool → Bool}
    (h : ∀ x b, u x b = true → v x b = true) (b : Bool) (p : Bool × X) :
    keep u b p = true → keep v b p = true := by
  rcases p with ⟨c,z⟩
  cases c with
  | false => exact h z b
  | true =>
    intro a
    have t : u z false = true ∧ u z true = true := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨h _ _ t.1,h _ _ t.2⟩

def test (f : MovesList X) : Nat → X → Bool → Bool
  | 0, _, _ => true
  | n+1, x, b => (choices f x b).any (keep (test f n) b)

def cont (f : MovesList X) (b : Bool) (p : Bool × X) (n : Nat) :=
  keep (test f n) b p = true
theorem test_step : test f (n+1) x b = true ↔ offered (choices f x b) (cont f b) n := by
  rw [test]
  exact List.any_eq_true

theorem shorter (h : n ≤ m) (x : X) (b : Bool) :
    test f m x b = true → test f n x b = true := by
  induction n generalizing m x b with
  | zero => exact fun _ => rfl
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ m =>
      intro t
      obtain ⟨p,v,a⟩ := test_step.mp t
      exact test_step.mpr ⟨p,v,keep_mono (ih (Nat.le_of_succ_le_succ h)) b p a⟩

theorem enough (r : ListsTurns S f) (d : ∀ x, S.done x ()) (p : Path S x k [b] y)
    (h : Tried S n y) : test f n x b = true := by
  induction n generalizing x y b k with
  | zero => rfl
  | succ n ih =>
    apply test_step.mpr
    generalize e : [b] = w at p
    cases p with
    | nil => contradiction
    | @cons _ z _ a _ ws mv tail =>
      cases a with
      | none =>
        change [b] = ws at e
        subst ws
        refine ⟨(false,z),(pending r).mpr mv,?_⟩
        exact ih tail (Horizon.shorten (Nat.le_succ _) h)
      | some c =>
        change [b] = c :: ws at e
        cases e
        refine ⟨(true,z),(answered r).mpr mv,?_⟩
        have pass (a : Bool) : test f n z a = true := by
          obtain ⟨t,l,v,q⟩ := (tried_step (d y)).mp h a
          exact ih (b:=a) (tail.join v) q
        exact Bool.and_eq_true_iff.mpr ⟨pass false,pass true⟩

theorem persists (l : LLPO) (r : ListsTurns S f) (a : Acc (SilentOrder S) x)
    (ok : ∀ n, test f n x b = true) :
    ∃ y k, Path S x k [b] y ∧ ∀ n c, test f n y c = true := by
  induction a with
  | intro z _ ih =>
    have every (n : Nat) : offered (choices f z b) (cont f b) n := test_step.mp (ok (n+1))
    have falls (p : Bool × X) : Falls (cont f b p) :=
      fun _ _ h => keep_mono (shorter (f:=f) h) b p
    have compute (p : Bool × X) : Detachable (cont f b p) :=
      ⟨fun n => keep (test f n) b p,fun _ => Iff.rfl⟩
    obtain ⟨⟨flag,t⟩,m,q⟩ := select_list detachable_class (binary_omniscience.mpr l)
      (fun p _ => compute p) falls every
    cases flag with
    | false =>
      have s := (pending r).mp m
      obtain ⟨v,k,w,g⟩ := ih _ s q
      exact ⟨v,k+1,Path.cons s w,g⟩
    | true =>
      refine ⟨t,1,Path.one ((answered r).mp m),fun n c => ?_⟩
      have u : test f n t false = true ∧ test f n t true = true := Bool.and_eq_true_iff.mp (q n)
      cases c
      · exact u.1
      exact u.2

end Pending

open Pending in
theorem finite_silent {f : X → Option Bool → List X} (l : LLPO) (raw : ListsTurns S f)
    (done : ∀ x, S.done x ()) (stop : WellFounded (SilentOrder S))
    (u : FinitePass S broadcast Eq 1 x ()) : Answers S x := by
  refine answers_by (P := fun y => ∀ n b, test f n y b = true) done ?_ ?_
  · intro y h b
    exact persists l raw (stop.apply y) (b:=b) (fun n => h n b)
  intro n b
  obtain ⟨y,k,p,w⟩ := (tried_step (done x)).mp (u (n+1)) b
  exact enough raw done p w

end OathKernel
