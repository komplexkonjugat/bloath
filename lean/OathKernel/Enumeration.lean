import OathKernel.Pairing
import OathKernel.Forecast
import OathKernel.Tree

namespace OathKernel

set_option backward.match.sparseCases false

variable {X A : Type}
def Listing.entries (e : Listing X) : Listing (Entry X) where
  atIndex n := match n with
    | 0 => .free
    | 1 => .guess false
    | 2 => .guess true
    | k+3 => match diagPair k with
      | (0,i) => .count i
      | (1,i) => .start (e.atIndex i)
      | (_,i) => .play (e.atIndex i)
  covers := by
    intro x
    cases x with
    | free => exact ⟨0,rfl⟩
    | guess b => cases b; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩
    | count i =>
      obtain ⟨n,h⟩ := diag_covers _ 0 i rfl
      exact ⟨n+3,by simp only [h]⟩
    | start v =>
      obtain ⟨i,rfl⟩ := e.covers v
      obtain ⟨n,h⟩ := diag_covers _ 1 i rfl
      exact ⟨n+3,by simp only [h]⟩
    | play v =>
      obtain ⟨i,rfl⟩ := e.covers v
      obtain ⟨n,h⟩ := diag_covers _ 2 i rfl
      exact ⟨n+3,by simp only [h]⟩

def treeAt : Nat → Nat → Tree
  | 0, _ => .nil
  | _+1, 0 => .nil
  | n+1, i+1 => .fork (treeAt n (diagPair i).1) (treeAt n (diagPair i).2)

theorem treeAt_all (t : Tree) : ∃ k, ∀ n, k ≤ n → ∃ i, treeAt n i = t := by
  induction t with
  | nil => exact ⟨0,fun n _ => ⟨0,by cases n <;> rfl⟩⟩
  | fork a b u v =>
    obtain ⟨k,u⟩ := u
    obtain ⟨m,v⟩ := v
    refine ⟨max k m + 1,?_⟩
    intro n le
    cases n with
    | zero => exact (Nat.not_lt_zero _ le).elim
    | succ n =>
      obtain ⟨l,r⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ le)
      obtain ⟨i,p⟩ := u n l
      obtain ⟨j,q⟩ := v n r
      obtain ⟨f,h⟩ := diag_covers _ i j rfl
      exact ⟨f+1,by simp only [treeAt,h,p,q]⟩

def trees : Listing Tree where
  atIndex n := treeAt (diagPair n).1 (diagPair n).2
  covers := by
    intro t
    obtain ⟨n,h⟩ := treeAt_all t
    obtain ⟨i,p⟩ := h n (Nat.le_refl _)
    obtain ⟨j,q⟩ := diag_covers _ n i rfl
    exact ⟨j,by rw [q]; exact p⟩

/- A run of `false` symbols selects the question. A `true` symbol
   commits the question and demands a reply. The result allows the
   opponent to choose a different natural number on every turn. -/
def serialize (r : Board X A) (q : Listing A) : Board (X × Nat) Bool
  | (x,i), false, y => y = (x,i+1)
  | (x,i), true, y => r x (q.atIndex i) y.1 ∧ y.2 = 0

theorem serialize_exact (r : Board X A) (q : Listing A) (x : X) :
    Win (serialize r q) (x,0) ↔ Win r x := by
  constructor
  · intro h
    refine win_by (P := fun y => Win (serialize r q) (y,0)) ?_ h
    intro y p a
    obtain ⟨n,rfl⟩ := q.covers a
    have all (i : Nat) : Win (serialize r q) (y,i) := by
      induction i with
      | zero => exact p
      | succ i ih =>
        obtain ⟨_,rfl,u⟩ := win_step.mp ih false
        exact u
    obtain ⟨⟨z,j⟩,⟨u,e⟩,g⟩ := win_step.mp (all n) true
    change j = 0 at e
    subst j
    exact ⟨z,u,g⟩
  intro h
  refine win_by (P := fun y => Win r y.1) ?_ h
  rintro ⟨y,i⟩ p b
  cases b with
  | false => exact ⟨_,rfl,p⟩
  | true =>
    obtain ⟨z,u,v⟩ := win_step.mp p (q.atIndex i)
    exact ⟨(z,0),⟨u,rfl⟩,v⟩

def unboundedSchedule (s : Board X Bool) (e : Listing X) : Schedule X where
  rotate _ _ := True
  offer x i b y := (b,y) = (booleans.times e).atIndex i ∧ s x b y
  reaches _ _ _ := True.intro
  unique a b := Prod.mk.inj (a.1.trans b.1.symm)

theorem unbounded_presents (s : Board X Bool) (e : Listing X) :
    (unboundedSchedule s e).presents s := by
  intro x a y
  constructor
  · exact fun ⟨_,p⟩ => p.2
  intro h
  obtain ⟨i,k⟩ := (booleans.times e).covers (a,y)
  exact ⟨i,k.symm,h⟩

abbrev Location (X : Type) := Entry (X × Nat) × Nat
def entryPoint (x : X) : Location X := (.start (x,0),0)
def enumeratedSystem (r : Board X A) (e : Listing X) (q : Listing A) : System (Location X) Bool Unit :=
  (unboundedSchedule (wrapper (serialize r q) (fun _ => True)) (e.times naturals).entries).raw

theorem binary_universal (r : Board X A) (e : Listing X) (q : Listing A) (x : X) :
    AllObservations (enumeratedSystem r e q) (entryPoint x) ∧
      (Answers (enumeratedSystem r e q) (entryPoint x) ↔ Win r x) := by
  have p := unbounded_presents (wrapper (serialize r q) (fun _ => True))
    (e.times naturals).entries
  refine ⟨⟨Schedule.binary _,fun _ => True.intro,p.behavior _,?_⟩,?_⟩
  · exact fun n => (p.tried n _).mpr (all_rounds ..)
  exact (p.exact _).trans ((wrapper_exact ..).trans (serialize_exact ..))

theorem binary_failure :
    ∃ (S : System (Location Unit) Bool Unit) (x : Location Unit), AllObservations S x ∧ ¬Answers S x := by
  let e : Listing Unit := ⟨fun _ => (),fun ⟨⟩ => ⟨0,rfl⟩⟩
  have h := binary_universal (fun _ _ _ => False) e e ()
  refine ⟨_,_,h.1,fun p => ?_⟩
  obtain ⟨_,f,_⟩ := win_step.mp (h.2.mp p) ()
  contradiction

end OathKernel
