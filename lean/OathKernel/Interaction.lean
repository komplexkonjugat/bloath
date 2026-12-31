import OathKernel.Simulation

/- A first-order specification of two interactive transducers. It is
   independent of the state representation and each device's update function.
   The suspended implementation takes one internal transition before each
   decision. No hypothesis about the availability of any reply is required. -/
namespace OathKernel

set_option backward.match.sparseCases false

structure Device (X E O : Type) where
  permit : X → E → Prop
  advance : X → E → X
  view : X → O

variable {X Y E O : Type} {S : Device X E O} {T : Device Y E O}
  {R : X → Y → Prop} {init : X → Y}

def Device.immediate (A : Device X E O) : System X E O where
  turn := fun x e z => ∃ r, e = some r ∧ A.permit x r ∧ z = A.advance x r
  done := fun x o => o = A.view x

def Device.suspended (A : Device X E O) : System (Bool × X) E O where
  turn := fun t e t' =>
    (t.1 = false ∧ e = none ∧ t' = (true, t.2)) ∨
    (t.1 = true ∧ ∃ r, e = some r ∧ A.permit t.2 r ∧ t' = (false, A.advance t.2 r))
  done := fun t o => t.1 = true ∧ o = A.view t.2

def Local (S : Device X E O) (T : Device Y E O) (init : X → Y) (R : X → Y → Prop)
    (r : E) (x : X) (y : Y) :=
  R x (init x) ∧ (R x y →
    S.view x = T.view y ∧
    (T.permit y r → S.permit x r ∧ R (S.advance x r) (T.advance y r)) ∧
    (S.permit x r → T.permit y r ∧ R (S.advance x r) (T.advance y r)))

def waiting (R : X → Y → Prop) (s : X) (t : Bool × Y) (i : Nat) :=
  R s t.2 ∧ i = if t.1 then 0 else 1

def backTo (R : X → Y → Prop) (t : Bool × Y) (s : X) (i : Nat) := R s t.2 ∧ i = 0

theorem suspend_forward (label : E) (h : ∀ r x y, Local S T init R r x y) :
    Sim S.immediate T.suspended Eq 2 (waiting R) := by
  constructor
  · rintro x ⟨b,t⟩ i ⟨_, rfl⟩
    change (if b then 0 else 1) < 2
    cases b <;> decide
  · rintro s t i e t' ⟨rel, rfl⟩ (⟨b, rfl, rfl⟩ | ⟨b, r, rfl, ok, rfl⟩)
    · exact ⟨s, 0, 0, .nil, ⟨rel, rfl⟩, by rw [b]; decide⟩
    · obtain ⟨permit, same⟩ := ((h r s t.2).2 rel).2.1 ok
      exact ⟨S.advance s r, 1, 1, Path.one ⟨r, rfl, permit, rfl⟩, ⟨same, rfl⟩, by rw [b]; decide⟩
  · rintro s t i o ⟨rel, _⟩ ⟨_, rfl⟩
    exact ⟨S.view s, ⟨s, 0, .nil, rfl⟩, ((h label s t.2).2 rel).1⟩
  · intro s t _ _ _
    cases b : t.1 with
    | false => exact .inr ⟨none, (true, t.2), .inl ⟨b, rfl, rfl⟩⟩
    | true => exact .inl ⟨_, b, rfl⟩

theorem ready (A : Device Y E O) (t : Bool × Y) :
    ∃ n, Path A.suspended t n [] (true, t.2) := by
  rcases t with ⟨b, t⟩
  cases b with
  | true => exact ⟨0, .nil⟩
  | false => exact ⟨1, .cons (e := none) (x' := (true, t)) (.inl ⟨rfl, rfl, rfl⟩) .nil⟩

theorem suspend_backward (label : E) (h : ∀ r x y, Local S T init R r x y) :
    Sim T.suspended S.immediate Eq 1 (backTo R) := by
  constructor
  · rintro _ _ _ ⟨_, rfl⟩; decide
  · rintro t s i e s' ⟨rel, rfl⟩ ⟨r, rfl, ok, rfl⟩
    obtain ⟨permit, same⟩ := ((h r s t.2).2 rel).2.2 ok
    obtain ⟨n, wait⟩ := ready T t
    have last : T.suspended.turn (true, t.2) (some r) (false, T.advance t.2 r) :=
      .inr ⟨rfl, r, rfl, permit, rfl⟩
    refine ⟨(false, T.advance t.2 r), n+1, 0, wait.join (Path.one last), ⟨same, rfl⟩, ?_⟩
    rw [Nat.mul_one]
    exact Nat.le_add_left _ _
  · rintro t s i o ⟨rel, _⟩ exit
    obtain ⟨n, wait⟩ := ready T t
    exact ⟨T.view t.2, ⟨_, n, wait, rfl, rfl⟩,
      (((h label s t.2).2 rel).1.symm.trans (Eq.symm exit))⟩
  · intro _ _ _ _ _
    exact .inl ⟨_, rfl⟩

theorem local_equivalence (label : E) (h : ∀ r x y, Local S T init R r x y) (x : X) :
    Pass S.immediate T.suspended Eq 2 x (false, init x) ∧
    Pass T.suspended S.immediate Eq 1 (false, init x) x := by
  have entry := (h label x (init x)).1
  exact ⟨⟨_, 1, suspend_forward label h, entry, rfl⟩,
    ⟨_, 0, suspend_backward label h, entry, rfl⟩⟩

end OathKernel
