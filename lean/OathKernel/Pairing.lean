import OathKernel.Schedules

/- Concrete surjections, with no search for an inverse and no assumption
   of decidable equality on the enumerated type. A function for the nth
   candidate suffices to build the machine. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

structure Listing (X : Type) where
  atIndex : Nat → X
  covers : ∀ x, ∃ n, atIndex n = x

def nextPair : Nat × Nat → Nat × Nat
  | (0,j) => (j+1,0)
  | (i+1,j) => (i,j+1)

def diagPair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => nextPair (diagPair n)

theorem diag_covers (m : Nat) : ∀ i j, i+j = m → ∃ n, diagPair n = (i,j) := by
  induction m with
  | zero =>
    intro i j h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    exact ⟨0,rfl⟩
  | succ m ih =>
    intro i j
    induction j generalizing i with
    | zero =>
      intro e
      rw [Nat.add_zero] at e
      subst i
      obtain ⟨n,h⟩ := ih 0 m (Nat.zero_add _)
      exact ⟨n+1,by rw [diagPair,h]; rfl⟩
    | succ j tail =>
      intro e
      obtain ⟨n,h⟩ := tail (i+1) (by rw [Nat.succ_add]; exact e)
      exact ⟨n+1,by rw [diagPair,h]; rfl⟩

def diagonals : Listing (Nat × Nat) :=
  ⟨diagPair,fun ⟨i,j⟩ => diag_covers _ i j rfl⟩

def naturals : Listing Nat := ⟨id,fun n => ⟨n,rfl⟩⟩
def booleans : Listing Bool :=
  ⟨fun n => decide (n = 0),by intro b; cases b; exact ⟨1,rfl⟩; exact ⟨0,rfl⟩⟩

variable {X A : Type}

def Listing.times (e : Listing X) (f : Listing A) : Listing (X × A) where
  atIndex n := (e.atIndex (diagPair n).1,f.atIndex (diagPair n).2)
  covers := by
    rintro ⟨x,a⟩
    obtain ⟨i,rfl⟩ := e.covers x
    obtain ⟨j,rfl⟩ := f.covers a
    obtain ⟨n,h⟩ := diag_covers _ i j rfl
    exact ⟨n,by rw [h]⟩

structure AllObservations (S : System X Bool Unit) (x : X) : Prop where
  binary : BinaryTurns S
  done : ∀ y, S.done y ()
  behavior : Behavior S broadcast Eq x ()
  finite : FinitePass S broadcast Eq 1 x ()


end OathKernel
