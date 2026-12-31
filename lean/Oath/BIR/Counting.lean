import Oath.BIR.Claims

/- Bounded search and counting by a Boolean predicate. The domain, entry
   name, admission witness and implementations are consumer parameters.
   The arithmetic instance uses two finite searches for a factorization. -/
namespace Oath.BIR.Counting
open Oath.Term

private def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => f i || anyBelow f i

private theorem any_true (f : Nat → Bool) (k : Nat) :
    anyBelow f k = true ↔ ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => simp [anyBelow]
  | succ k ih =>
    rw [anyBelow,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k,Nat.lt_succ_self k,h⟩
      · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact .inl h
      · exact .inr ⟨i,lt,h⟩

def count (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if test k then count test k + 1 else count test k

theorem recurrence (test : Nat → Bool) (P : Nat → Prop)
    (spec : ∀ k, test k = true ↔ P (k+1)) :
    count test 0 = 0 ∧ ∀ k, (P (k+1) → count test (k+1) = count test k + 1) ∧
      (¬P (k+1) → count test (k+1) = count test k) := by
  refine ⟨rfl,fun k => ?_⟩
  rw [count,← spec]
  exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩

def step (test : Term) :=
  lam N (lam N (glob 11 ⋆ N ⋆ test ⋆ (S ⋆ ♯0) ⋆ ♯0))

def Represents (test : Term) (f : Nat → Bool) :=
  ∀ {D}, Signed D → ∀ k prev, Truth D (sub (pushMany [prev,numeral k]) test) (f k)

theorem count_denotes (spec : Represents test f) (l : Signed D) (n : Nat) :
    Denotes D (inductionN N Z (step test) (numeral n)) (count f n) := by
  induction n with
  | zero => exact .root .nz
  | succ k ih =>
    let tail := inductionN N Z (step test) (numeral k)
    have h : Conv D (inductionN N Z (step test) (numeral (k+1))) (step test ⋆ numeral k ⋆ tail) := .root .ns
    refine h.trans ((two (Red.refl (a := step test)) (numeral k) tail).conv.trans ?_)
    refine (l.base.choose N (spec l k tail) (S ⋆ tail) tail).trans ?_
    rw [count]
    split
    · exact .arg S ih
    · exact ih

def Composite (t : Nat) : Prop :=
  ∃ a b, 2 ≤ a ∧ a ≤ t ∧ 2 ≤ b ∧ b ≤ t ∧ t = a*b

def Prime (t : Nat) := 2 ≤ t ∧ ¬Composite t

private def pairs (k : Nat) :=
  anyBelow (fun i => anyBelow (fun j => decide (k+1 = (i+2)*(j+2))) k) k

theorem pairs_iff (k : Nat) : pairs k = true ↔ Composite (k+1) := by
  simp only [pairs,any_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i+2,j+2,Nat.le_add_left ..,Nat.succ_le_succ hi,
      Nat.le_add_left ..,Nat.succ_le_succ hj,h⟩
  · rintro ⟨a,b,ha,ua,hb,ub,h⟩
    refine ⟨a-2,Nat.sub_lt_right_of_lt_add ha (Nat.lt_succ_of_le ua),
      b-2,Nat.sub_lt_right_of_lt_add hb (Nat.lt_succ_of_le ub),?_⟩
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,h]

def primeSucc (k : Nat) := decide (2 ≤ k+1) && !pairs k

theorem primeSucc_iff (k : Nat) : primeSucc k = true ↔ Prime (k+1) := by
  simp only [primeSucc,Prime,Bool.and_eq_true,decide_eq_true_eq,← pairs_iff]
  cases pairs k <;> simp

-- Each existential is a Nat fold. Inside its test, #0 is the Boolean
-- accumulated so far and #1 is the zero-based factor index.
private def search (test n : Term) :=
  inductionN B F (lam N (lam B (glob 11 ⋆ B ⋆ test ⋆ Y ⋆ ♯0))) n

private def equation (k i j : Term) :=
  glob 37 ⋆ (S ⋆ k) ⋆ (glob 127 ⋆ (S ⋆ (S ⋆ i)) ⋆ (S ⋆ (S ⋆ j)))

def noFactors :=
  let composite := search (search (equation ♯5 ♯3 ♯1) ♯3) ♯1
  glob 16 ⋆ lessEq (numeral 2) (S ⋆ ♯1) ⋆ (glob 82 ⋆ composite)

private theorem search_denotes (l : Library D) (test : Term) (f : Nat → Bool)
    (meaning : ∀ i prev, Truth D (sub (pushMany [prev,numeral i]) test) (f i)) (n : Nat) :
    Truth D (search test (numeral n)) (anyBelow f n) := by
  induction n with
  | zero => exact .root .nz
  | succ n ih =>
    let tail := search test (numeral n)
    let next := lam N (lam B (glob 11 ⋆ B ⋆ test ⋆ Y ⋆ ♯0))
    have h : Conv D (search test (numeral (n+1))) (next ⋆ numeral n ⋆ tail) := .root .ns
    refine h.trans ((two (Red.refl (a := next)) (numeral n) tail).conv.trans ?_)
    refine (l.choose B (meaning n tail) Y tail).trans ?_
    rw [anyBelow]
    cases f n
    · exact ih
    · exact .refl _

private theorem lift_num (n : Nat) : shift 1 (numeral n) = numeral n :=
  (numeral_closed n).rename _

private theorem pairs_denote (l : Signed D) (k : Nat) :
    Truth D (search (search (equation (numeral k) ♯3 ♯1) (numeral k)) (numeral k)) (pairs k) := by
  refine search_denotes l.base _ _ (fun i seen => ?_) k
  simp only [search,inductionN,equation,N,B,F,Y,S,sub,up,pushMany,push,sub_numeral,lift_num]
  refine search_denotes l.base (equation (numeral k) (numeral i) ♯1) _ (fun j found => ?_) k
  simp only [equation,S,sub,sub_numeral]
  exact l.base.same (m := k+1) (.refl _) (l.product (m := i+2) (n := j+2) (.refl _) (.refl _))

theorem factor_test : Represents noFactors primeSucc := by
  intro D l k prev
  simp only [noFactors,search,inductionN,equation,N,B,F,Y,S,sub,up,pushMany,push,sub_numeral,lift_num]
  exact l.base.both (l.base.le (m := 2) (n := k+1) (.refl _) (.refl _))
    (l.base.neg (pairs_denote l k))

def bounded (name : List Nat) (limit witness : Nat) : Generic.Scalar.Bounded :=
  ⟨name,lam N (lessEq ♯0 (compact limit)),lam N (inductionN N Z (step noFactors) ♯0),witness⟩

theorem bounded_spec (name : List Nat) (limit witness : Nat) :
    (bounded name limit witness).Interprets (fun n => decide (n ≤ limit)) (count primeSucc) := by
  intro D l n
  constructor
  · refine (Conv.root .beta).trans ?_
    simp only [inst,sub,sub_compact]
    exact l.base.le (.refl _) (Generic.Scalar.compact_denotes l.base l.bit0 l.bit1 limit)
  · exact (Conv.root .beta).trans (count_denotes factor_test l n)

theorem substitution (a b : List Nat) (limit left right : Nat) (ok : checkGraph fuel g = true)
    (valid : validateRecursivePair ⟨bounded a limit left,b,right⟩ first second budget g = true) :
    ∃ p q l r, Generic.V31.decodeModule first = some p ∧ Generic.V31.decodeModule second = some q ∧
      Generic.Recursion.Side.Linked p a budget l ∧ Generic.Recursion.Side.Linked q b budget r ∧
      (Generic.Recursion.Comparison.mk (bounded a limit left) b right).Adequate
        p q l.signature r.signature (fun n => decide (n ≤ limit)) (count primeSucc) :=
  checked_recursive_equiv (c := ⟨bounded a limit left,b,right⟩) (bounded_spec a limit left) ok valid

theorem point_refusal (name : List Nat) (limit witness : Nat) (ok : checkGraph fuel g = true)
    (valid : (bounded name limit witness).counter x (.mismatch expected got) bytes g steps budget = true) :
    (∃ p l, Generic.V31.decodeModule bytes = some p ∧ Generic.Recursion.Side.signatureAt p name = some l ∧
      decide (x ≤ limit) = true ∧ Generic.Counter.Observed p l (Generic.Scalar.Bounded.inputs x) .frozen (.normal got) ∧
      Outcome.normal got ≠ .normal (count primeSucc x) ∧
      ¬ (bounded name limit witness).Adequate (fun n => decide (n ≤ limit)) (count primeSucc) p l) ∧
    ∀ k candidate b, checkGraph k candidate = true → (bounded name limit witness).verify bytes candidate b = false := by
  obtain ⟨_,_,_,_,d⟩ := checkGraph_sound _ _ ok
  obtain ⟨bad,reject⟩ := (bounded name limit witness).refuted (bounded_spec name limit witness)
    (g := g) (budget := budget) (x := x) (bad := .mismatch expected got) (steps := steps)
    (checked_interface d) valid
  refine ⟨bad,?_⟩
  intro k candidate b pass
  obtain ⟨_,_,_,_,e⟩ := checkGraph_sound _ _ pass
  exact reject _ _ candidate b (checked_interface e)

theorem small_counts : count primeSucc 6 = 3 ∧ count primeSucc 9 = 4 := by decide +kernel

end Oath.BIR.Counting
