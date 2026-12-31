import OathKernel.Simulation

/- A position in the simulation includes its residual credit. A question
   fixes a target move. Alternative replies with the same endpoint and
   credit are indistinguishable to the next round. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

structure Trial (Z A : Type) where
  localOK : Z → Prop
  ask : Z → A → Prop
  reply : Z → A → Z → Prop

variable {Z A : Type} {G : Trial Z A} {P Q : Z → Prop} {z z' : Z} {n m : Nat}

def Trial.step (G : Trial Z A) (P : Z → Prop) (z : Z) :=
  G.localOK z ∧ ∀ a, G.ask z a → ∃ w, G.reply z a w ∧ P w

def Invariant (G : Trial Z A) (P : Z → Prop) := ∀ z, P z → G.step P z
def Viable (G : Trial Z A) (z : Z) := ∃ P, Invariant G P ∧ P z

def Horizon (G : Trial Z A) : Nat → Z → Prop
  | 0 => fun _ => True
  | n+1 => G.step (Horizon G n)

def Unbounded (G : Trial Z A) (z : Z) := ∀ n, Horizon G n z

theorem Trial.stepMono (s : G.step P z) (le : ∀ w, P w → Q w) : G.step Q z := by
  refine ⟨s.1,fun a q => ?_⟩
  obtain ⟨w,r,h⟩ := s.2 a q
  exact ⟨w,r,le _ h⟩

theorem union_invariant (G : Trial Z A) : Invariant G (Viable G) := by
  rintro z ⟨P,h,b⟩
  exact Trial.stepMono (h z b) (fun _ f => ⟨_,h,f⟩)

theorem viable_step (G : Trial Z A) (z : Z) : Viable G z ↔ G.step (Viable G) z := by
  refine ⟨union_invariant G z,fun h => ⟨G.step (Viable G),?_,h⟩⟩
  exact fun _ s => Trial.stepMono s (union_invariant G)

theorem Viable.all (h : Viable G z) : Unbounded G z := by
  intro n
  induction n generalizing z with
  | zero => exact True.intro
  | succ n ih => exact Trial.stepMono (union_invariant G z h) fun _ a => ih a

theorem Horizon.drop (h : Horizon G (n+1) z) : Horizon G n z := by
  induction n generalizing z with
  | zero => exact True.intro
  | succ n ih => exact Trial.stepMono h fun _ a => ih a

theorem Horizon.shorten (le : m ≤ n) (h : Horizon G n z) : Horizon G m z := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.drop

def ExactLimit (G : Trial Z A) := ∀ z, Unbounded G z → Viable G z
def PersistentAnswers (G : Trial Z A) :=
  ∀ z, Unbounded G z → ∀ a, G.ask z a → ∃ w, G.reply z a w ∧ Unbounded G w

theorem exact_limit (G : Trial Z A) :
    ExactLimit G ↔ PersistentAnswers G := by
  constructor
  · intro h z u a q
    obtain ⟨w,b,g⟩ := (union_invariant G z (h z u)).2 a q
    exact ⟨w,b,g.all⟩
  intro h z u
  refine ⟨Unbounded G,?_,u⟩
  intro w v
  exact ⟨(show G.step _ w from v 1).1,h w v⟩

def Dominant (G : Trial Z A) :=
  ∀ z a, G.ask z a → (∃ w, G.reply z a w) →
    ∃ w, G.reply z a w ∧ ∀ v, G.reply z a v → ∀ n, Horizon G n v → Horizon G n w

theorem dominant_limit (h : Dominant G) : ExactLimit G := by
  apply (exact_limit G).mpr
  intro z u a q
  have each (n : Nat) : ∃ w, G.reply z a w ∧ Horizon G n w :=
    (show G.step _ z from u (n+1)).2 a q
  obtain ⟨v,e,_⟩ := each 0
  obtain ⟨w,b,d⟩ := h _ _ q ⟨_,e⟩
  refine ⟨w,b,fun n => ?_⟩
  obtain ⟨x,c,t⟩ := each n
  exact d x c n t

theorem unique_limit (h : ∀ z a v w, G.ask z a → G.reply z a v → G.reply z a w → v = w) :
    ExactLimit G := by
  apply dominant_limit
  rintro z a q ⟨v,b⟩
  exact ⟨v,b,fun w t _ f => h z a w v q t b ▸ f⟩

structure Position (X Y : Type) where
  src : X
  dst : Y
  credit : Nat

variable {X Y E O : Type} {S : System X E O} {T : System Y E O}
  {C : O → O → Prop} {k i j : Nat} {x : X} {y : Y} {R : Coupling X Y}

def trial (S : System X E O) (T : System Y E O) (C : O → O → Prop) (k : Nat) :
    Trial (Position X Y) (Option E × Y) where
  localOK u := u.credit < k ∧ (Live S u.src → Live T u.dst) ∧
    ∀ v, T.done u.dst v → ∃ t, Returns S u.src [] t ∧ C t v
  ask u a := T.turn u.dst a.1 a.2
  reply u a v := v.dst = a.2 ∧ v.credit < k ∧
    ∃ n, Path S u.src n (event a.1) v.src ∧ 1 + v.credit ≤ n*k + u.credit

theorem sim_invariant (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (k : Nat) (R : Coupling X Y) :
    Sim S T C k R ↔ Invariant (trial S T C k) (fun u => R u.src u.dst u.credit) := by
  constructor
  · rintro a ⟨x,y,i⟩ r
    refine ⟨⟨a.bound r,a.live r,fun _ => a.done r⟩,?_⟩
    rintro ⟨e,z⟩ q
    obtain ⟨u,n,j,p,h,b⟩ := a.turn r q
    exact ⟨⟨u,z,j⟩,⟨rfl,a.bound h,n,p,b⟩,h⟩
  intro a
  constructor
  · exact fun {x y i} q => (a ⟨x,y,i⟩ q).1.1
  · intro x y i e z r h
    obtain ⟨⟨x',y',j⟩,⟨eq,_,n,p,b⟩,g⟩ := (a ⟨x,y,i⟩ r).2 (e,z) h
    change y' = z at eq
    subst y'
    exact ⟨x',n,j,p,g,b⟩
  · exact fun {x y i v} r => (a ⟨x,y,i⟩ r).1.2.2 v
  · exact fun {x y i} r => (a ⟨x,y,i⟩ r).1.2.1

def Best (S : System X E O) (T : System Y E O) (C : O → O → Prop) (k : Nat) :
    Coupling X Y := fun x y i => Viable (trial S T C k) ⟨x,y,i⟩

theorem best_sim (S : System X E O) (T : System Y E O) (C : O → O → Prop) (k : Nat) :
    Sim S T C k (Best S T C k) :=
  (sim_invariant ..).mpr (union_invariant _)

theorem Sim.best (h : Sim S T C k R) (r : R x y i) : Best S T C k x y i :=
  ⟨_,(sim_invariant ..).mp h,r⟩

theorem step_credit {P : Position X Y → Prop}
    (s : (trial S T C k).step P ⟨x,y,i⟩) (le : i ≤ j) (lt : j < k) :
    (trial S T C k).step P ⟨x,y,j⟩ := by
  refine ⟨⟨lt,s.1.2⟩,fun a q => ?_⟩
  obtain ⟨w,⟨b,h,n,e,c⟩,g⟩ := s.2 a q
  exact ⟨w,⟨b,h,n,e,Nat.le_trans c (Nat.add_le_add_left le _)⟩,g⟩

theorem Best.raise (u : Best S T C k x y i) (le : i ≤ j) (lt : j < k) :
    Best S T C k x y j :=
  (viable_step ..).mpr (step_credit ((viable_step ..).mp u) le lt)

theorem pass_best (S : System X E O) (T : System Y E O) (C : O → O → Prop) (k : Nat)
    (x : X) (y : Y) : Pass S T C k x y ↔ Best S T C k x y (k-1) := by
  constructor
  · rintro ⟨R,i,a,p⟩
    have b := a.bound p
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ b)
    | succ k => exact (a.best p).raise (Nat.le_of_lt_succ b) (Nat.lt_succ_self _)
  exact fun h => ⟨_,_,best_sim ..,h⟩

theorem uniform_sim (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (k : Nat) (D : X → Y → Prop) :
    (∀ x y, D x y → Pass S T C k x y) ↔
      ∃ R, Sim S T C k R ∧ ∀ x y, D x y → R x y (k-1) :=
  ⟨fun h => ⟨_,best_sim ..,fun _ _ d => (pass_best ..).mp (h _ _ d)⟩,
    fun ⟨_,a,s⟩ x y d => ⟨_,_,a,s x y d⟩⟩

def FinitePass (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (k : Nat) (x : X) (y : Y) := Unbounded (trial S T C k) ⟨x,y,k-1⟩

theorem horizon_pass (S : System X E O) (T : System Y E O) (C : O → O → Prop)
    (k : Nat) (x : X) (y : Y) :
    FinitePass S T C k x y ↔ ∀ n, ∃ i, Horizon (trial S T C k) n ⟨x,y,i⟩ := by
  refine ⟨fun h n => ⟨_,h n⟩,?_⟩
  intro h n
  cases n with
  | zero => exact True.intro
  | succ n =>
    obtain ⟨i,r⟩ := h (n+1)
    have lt : i < k := (show (trial S T C k).step _ _ from r).1.1
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ k => exact step_credit r (Nat.le_of_lt_succ lt) (Nat.lt_succ_self _)

theorem Pass.finite (h : Pass S T C k x y) : FinitePass S T C k x y :=
  Viable.all ((pass_best ..).mp h)

theorem FinitePass.complete (h : FinitePass S T C k x y) (lim : ExactLimit (trial S T C k)) :
    Pass S T C k x y := (pass_best ..).mpr (lim _ h)

end OathKernel
