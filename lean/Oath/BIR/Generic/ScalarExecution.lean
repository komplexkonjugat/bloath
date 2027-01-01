import Oath.BIR.Generic.Helpers

/- The decoded entry, its input representation and the possible outcomes
   of a closed execution are shared by all consumers of a scalar path. -/
namespace Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

structure Link where
  image : V31.Module
  signature : Layout
  path : Path

def recover (bytes name : List Nat) (fuel : Nat) : Option Link := do
  let image ← V31.decodeModule bytes
  let signature ← layout image name
  return ⟨image,signature,← reconstruct image signature fuel⟩

theorem linked (ok : (recover bytes name fuel).any test = true) :
    ∃ p l t, V31.decodeModule bytes = some p ∧ layout p name = some l ∧
      reconstruct p l fuel = some t ∧ test ⟨p,l,t⟩ = true := by
  unfold recover at ok
  cases a : V31.decodeModule bytes with
  | none => rw [a] at ok; contradiction
  | some p =>
    simp only [a,Option.bind_eq_bind,Option.bind_some] at ok
    cases b : layout p name with
    | none => rw [b] at ok; contradiction
    | some l =>
      simp only [b,Option.bind_some] at ok
      cases r : reconstruct p l fuel with
      | none => rw [r] at ok; contradiction
      | some t => rw [r] at ok; exact ⟨p,l,t,rfl,b,r,ok⟩

def NormalOrDenied : Exit → Prop
  | .returned (.word _) | .denied => True
  | _ => False

def Total (p : Code) (entry : Config) := ∃ e, Execution p entry e ∧ NormalOrDenied e

theorem Answer.returns {r : Answer} (h : r.normal = true) :
    Answers r (.returned (.word r.value)) := by cases r <;> first | rfl | contradiction

theorem Answer.denies {r : Answer} (h : r.excluded = true) :
    Answers r .denied := by cases r <;> first | rfl | contradiction

theorem Total.refuse (h : Total p i) (bad : ¬ NormalOrDenied e)
    (stop : Reachable p i (.stop s e,w)) : False := by
  obtain ⟨_,fin,ok⟩ := h
  exact bad ((fin.unique stop).symm ▸ ok)

theorem Total.closed (h : Total p i) (visit : Reachable p i (.run s,w)) :
    ∃ c m, dispatch p (.run s,w) = Packets.Op.tick c m := by
  obtain ⟨_,fin,_⟩ := h
  exact fin.closed visit

def Bounded.inputs (n : Nat) : Inputs := fun i => if i = 0 then n else 0

def values (xs : List Nat) : Inputs := fun i => (V31.nth xs i).getD 0

def Represents (ts : List Ty) (x : Inputs) :=
  InBounds ts x ∧ ∀ i, ts.length ≤ i → x i = 0

-- Check the actual number of witness components and each individual
-- width. No padding or truncation can change the admission witness.
def witnessOk : List Ty → List Nat → Bool
  | [],[] => true
  | t::ts,n::ns => decide (n < 2^t.bits) && witnessOk ts ns
  | _,_ => false

theorem witness_represents (ok : witnessOk ts ns = true) : Represents ts (values ns) := by
  induction ts generalizing ns with
  | nil =>
    cases ns with
    | nil => exact ⟨fun _ _ h => (nomatch h),fun _ _ => rfl⟩
    | cons => contradiction
  | cons t ts ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨bound,pad⟩ := ih rest
      constructor
      · intro i u get
        cases i with
        | zero => cases get; exact of_decide_eq_true small
        | succ i => exact bound i u get
      · intro i outside
        cases i with
        | zero => exact False.elim (Nat.not_succ_le_zero _ outside)
        | succ i => exact pad i (Nat.le_of_succ_le_succ outside)

end Oath.BIR.Generic.Scalar
