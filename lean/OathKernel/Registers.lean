import OathKernel.Form

/- A code is compiled in an environment of predicate slots. For ordinary
   depth, only the most recent slot is needed after the extension test.
   For a return, a distinct older slot has to survive the introduction. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def StackOrder (r n : Nat) : List Nat → Prop
  | [] => n = r
  | i::vs => i = n ∧ StackOrder r (n+1) vs

structure Slots (b : Bool) (r n : Nat) (vs : List Nat) : Prop where
  cap : r ≤ 64
  small : ∀ i ∈ vs, i < r
  live : b = true → StackOrder r n vs
  reuse : b = false → r = 2

def available (b : Bool) (vs : List Nat) (j : Nat) :=
  if b then j ∉ vs else vs.head? ≠ some j

def lookup (ω v : Relations) : List Nat → Predicate
  | [] => ω 0
  | j::_ => v j

def localScope (b : Bool) (ω v : Relations) : List Nat → Scope
  | [] => baseScope (ω 0)
  | j::vs => (localScope b ω v vs).enter b (v j)

variable {b : Bool} {r n j : Nat} {vs : List Nat} {ω u v : Relations}

theorem StackOrder.bound (h : StackOrder r n vs) : n ≤ r ∧ ∀ i ∈ vs, n ≤ i := by
  induction vs generalizing n with
  | nil => exact ⟨Nat.le_of_eq h,fun _ e => by contradiction⟩
  | cons i vs ih =>
    obtain ⟨rfl,d⟩ := h
    obtain ⟨le,k⟩ := ih d
    refine ⟨Nat.le_of_succ_le le,fun x e => ?_⟩
    rcases List.mem_cons.mp e with rfl | m
    · exact Nat.le_refl _
    exact Nat.le_of_succ_le (k x m)

theorem Slots.next (s : Slots b r (n+1) vs) :
    ∃ j, j < r ∧ available b vs j ∧ Slots b r n (j::vs) := by
  cases b
  · have f := s.reuse rfl
    let j := if vs.head? = some 0 then 1 else 0
    have a : j < r := by rw [f]; unfold j; split <;> decide
    have e : vs.head? ≠ some j := by
      unfold j; split
      next h => rw [h]; decide
      next h => exact h
    refine ⟨j,a,e,s.cap,?_,by intro; contradiction,s.reuse⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact a
    exact s.small i m
  obtain ⟨a,e⟩ := (s.live rfl).bound
  have f : n ∉ vs := fun m => Nat.not_lt_of_ge (Nat.le_refl _) (e n m)
  refine ⟨n,a,f,s.cap,?_,fun _ => ⟨rfl,s.live rfl⟩,s.reuse⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|m
  · exact a
  exact s.small i m

theorem Slots.prev (s : Slots true r n (j::vs)) :
    j ∉ vs ∧ Slots true r (n+1) vs := by
  obtain ⟨e,h⟩ := s.live rfl
  subst j
  exact ⟨fun m => Nat.not_lt_of_ge (Nat.le_refl _) (h.bound.2 n m),
    s.cap,fun _ m => s.small _ (.tail _ m),fun _ => h,s.reuse⟩

theorem scope_current (b : Bool) (ω v : Relations) (vs : List Nat) :
    (localScope b ω v vs).current = lookup ω v vs := by
  cases vs with
  | nil => rfl
  | cons => rw [localScope,enter_current]; rfl

theorem scope_free (ω v : Relations) (fresh : j ∉ vs) (q : Predicate) :
    localScope true ω (updateVar v j q) vs = localScope true ω v vs := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    have ne : i ≠ j := fun e => fresh (e ▸ List.mem_cons_self)
    rw [localScope, localScope, ih (fun m => fresh (.tail _ m))]
    simp only [updateVar,ite_eq_right ne]

theorem lookup_free (ω v : Relations) (a : available b vs j) (q : Predicate) :
    lookup ω (updateVar v j q) vs = lookup ω v vs := by
  cases vs with
  | nil => rfl
  | cons i vs =>
    have ne : i ≠ j := by
      intro eq; subst j
      cases b
      · exact a rfl
      exact a List.mem_cons_self
    simp only [lookup, updateVar, ite_eq_right ne]

theorem scope_add (ω v : Relations) (a : available b vs j) (q : Predicate) :
    localScope b ω (updateVar v j q) (j::vs) = (localScope b ω v vs).enter b q := by
  rw [localScope]
  have own : updateVar v j q j = q := by simp [updateVar]
  rw [own]
  cases b
  · rfl
  rw [scope_free _ _ a]

abbrev Relative := Relations → Relations → Predicate
def Compiles (b : Bool) (r n : Nat) (vs : List Nat) (P : Relative) :=
  ∀ i : Bool, Form r b vs n (fun ω ρ => P ω ρ.2 (reg i ρ))

variable {P Q : Relative}

theorem Compiles.congr (p : Compiles b r n vs P)
    (e : ∀ ω v x, P ω v x ↔ Q ω v x) : Compiles b r n vs Q :=
  fun i => (p i).congr (fun _ _ => e _ _ _)

theorem Compiles.bot : Compiles b r n vs (fun _ _ _ => False) := fun _ => .bot

theorem Compiles.test (c d : Tree) : Compiles b r n vs (fun _ _ _ => c = d) :=
  fun _ => .eq (.constant c) (.constant d)

theorem Compiles.equal : Compiles b r n vs (fun _ _ x => x.left = x.right) :=
  fun i => .eq (Val.reg i).left (Val.reg i).right

theorem Form.read (s : Slots b r n vs) {f : Env → Tree} (p : Val r f) :
    Form r b vs n (fun ω ρ => lookup ω ρ.2 vs (f ρ)) := by
  cases vs with
  | nil => exact .external p
  | cons j vs => exact .probe p List.mem_cons_self (s.small _ List.mem_cons_self) s.cap

theorem Compiles.read (s : Slots b r n vs) :
    Compiles b r n vs (fun ω v => lookup ω v vs) := fun i => Form.read s (.reg i)

theorem Compiles.and (p : Compiles b r n vs P) (q : Compiles b r n vs Q) :
    Compiles b r n vs (fun ω v x => P ω v x ∧ Q ω v x) := fun i => (p i).and (q i)

theorem Compiles.or (p : Compiles b r n vs P) (q : Compiles b r n vs Q) :
    Compiles b r n vs (fun ω v x => P ω v x ∨ Q ω v x) := fun i => (p i).or (q i)

theorem Compiles.imp (p : Compiles b r n vs P) (q : Compiles b r n vs Q) :
    Compiles b r n vs (fun ω v x => P ω v x → Q ω v x) := fun i => (p i).imp (q i)

/- A single new data name ranges over the whole extended environment.
   The test on the right component keeps the old input in scope. -/
theorem Compiles.all (p : Compiles b r n vs P) :
    Compiles b r n vs (fun ω v x => ∀ y, P ω v (.fork y x)) := by
  intro i
  have u := Val.reg (r := r) (!i)
  apply ((Form.eq u (u.left.pair (.reg i))).imp (p (!i)) |>.all (!i)).congr
  intro ω ρ
  simp only [reg_self,reg_other]
  constructor
  · exact fun h y => h (.fork y (reg i ρ)) rfl
  intro h y e
  change P ω ρ.2 y
  rw [e]; exact h _

theorem Compiles.ex (p : Compiles b r n vs P) :
    Compiles b r n vs (fun ω v x => ∃ y, P ω v (.fork y x)) := by
  intro i
  have u := Val.reg (r := r) (!i)
  apply ((Form.eq u (u.left.pair (.reg i))).and (p (!i)) |>.ex (!i)).congr
  intro ω ρ
  simp only [reg_self,reg_other]
  constructor
  · rintro ⟨y,e,h⟩
    change P ω ρ.2 y at h
    exact ⟨y.left, e ▸ h⟩
  exact fun ⟨y,h⟩ => ⟨.fork y (reg i ρ),rfl,h⟩

theorem Compiles.pull (p : Compiles b r n vs P) (c : Tree) :
    Compiles b r n vs (fun ω v x => P ω v (route c x)) := by
  intro i
  apply ((Form.eq (.reg (!i)) ((Val.constant c).route i)).and (p (!i)) |>.ex (!i)).congr
  intro ω ρ
  simp only [reg_self,reg_other]
  exact ⟨fun ⟨y,e,h⟩ => e ▸ (show P ω ρ.2 y from h),fun h => ⟨_,rfl,h⟩⟩

end OathKernel
