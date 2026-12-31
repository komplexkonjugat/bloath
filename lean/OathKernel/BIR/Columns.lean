import OathKernel.BIR.Visits

/- A public bit comparison consists of a select from the reference,
   an equation against the candidate and a conjunction with the prefix.
   The distinguished first comparison of each word requires two normal,
   in-range returns. Even two exhausted visits cannot prove an equality. -/
namespace OathKernel.BIR.Visits
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

abbrev Tests := List (Bool × Bool)
def Agrees (xs : Tests) := ∀ p ∈ xs, p.1 = p.2

def digits : Nat → Nat → Nat → Tests
  | 0,_,_ => []
  | k+1,x,y => (decide (x%2 = 1),decide (y%2 = 1)) :: digits k (x/2) (y/2)

theorem half_lt (lt : x < 2*n) : x/2 < n := by
  apply Nat.lt_of_not_ge
  intro ge
  exact Nat.not_le.mpr lt (Nat.le_trans (Nat.mul_le_mul_left 2 ge) (Nat.mul_div_le x 2))

theorem digits_exact (a : x < 2^k) (b : y < 2^k) (same : Agrees (digits k x y)) : x = y := by
  induction k generalizing x y with
  | zero => exact (Nat.lt_one_iff.mp a).trans (Nat.lt_one_iff.mp b).symm
  | succ k ih =>
    have bit := same _ List.mem_cons_self
    change decide (x%2 = 1) = decide (y%2 = 1) at bit
    have lo : x%2 = y%2 := by
      by_cases z : x%2 = 1
      · exact z.trans (of_decide_eq_true (bit.symm.trans (decide_eq_true z))).symm
      have w : y%2 ≠ 1 := fun e => z (of_decide_eq_true (bit.trans (decide_eq_true e)))
      exact ((Nat.mod_two_eq_zero_or_one x).resolve_right z).trans
        ((Nat.mod_two_eq_zero_or_one y).resolve_right w).symm
    rw [Nat.pow_succ,Nat.mul_comm] at a b
    have hi := ih (x := x/2) (y := y/2) (half_lt a) (half_lt b)
      (fun p h => same p (List.mem_cons_of_mem _ h))
    exact (Nat.div_add_mod x 2).symm.trans (by rw [hi,lo,Nat.div_add_mod])

def compareWord (k : Nat) : Option Nat → Option Nat → Tests
  | some x,some y => (true,true) :: digits k x y
  | _,_ => [(false,true)]

theorem compare_exact {x y : Option Nat} (a : ∀ n, x = some n → n < 2^k)
    (b : ∀ n, y = some n → n < 2^k) (ok : Agrees (compareWord k x y)) :
    ∃ n, x = some n ∧ y = some n := by
  cases x <;> cases y <;> try exact False.elim (Bool.false_ne_true (ok _ List.mem_cons_self))
  exact ⟨_,rfl,congrArg some (digits_exact (a _ rfl) (b _ rfl)
    (fun p h => ok p (List.mem_cons_of_mem _ h))).symm⟩

def digit (b : Bool) : Nat := if b then 1 else 0

def suffixRows : Tests → Nat → List Row
  | [],k => [{op:=17,a:=2,b:=k,c:=1}]
  | (x,y)::xs,k =>
    {op:=5,a:=digit x,c:=1} :: {op:=9,a:=k+1,b:=digit y} ::
    {op:=10,a:=k,b:=k+2} :: suffixRows xs (k+3)

def rows (xs : Tests) : List Row :=
  {op:=0} :: {op:=2} :: {op:=7} :: suffixRows xs 2

theorem suffix_last (xs : Tests) (k : Nat) :
    (suffixRows xs k).getLast? = some {op:=17,a:=2,b:=k+3*xs.length,c:=1} := by
  induction xs generalizing k with
  | nil => simp [suffixRows]
  | cons p xs ih =>
    have pos := ih (k+3)
    rw [suffixRows,List.length_cons,Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm k]
    cases eq : suffixRows xs (k+3) <;> rw [eq] at pos <;> first | contradiction | exact pos

def Anchors (d : Den) (ρ : Env) :=
  (d 0 ρ).1 = .nil ∧ (d 1 ρ).1 = .fork .nil .nil ∧ (d 2 ρ).2

theorem suffix_read (xs : Tests) (k : Nat) (lo : 2 ≤ k) (init : Anchors d ρ) (η : Relations) :
    let f := interpret η (suffixRows xs k) (k+1) d
    Anchors f ρ ∧ ((f (k+3*xs.length) ρ).2 → (d k ρ).2 ∧ Agrees xs) := by
  induction xs generalizing k d with
  | nil =>
    simp only [suffixRows,interpret,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨init,fun h => ⟨h,fun _ bad => nomatch bad⟩⟩
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    let a := extend η d (k+1) (.sel (digit x) 0 1)
    let b := extend η a (k+2) (.eq (k+1) (digit y))
    let c := extend η b (k+3) (.conj k (k+2))
    have small (i : Nat) (lt : i ≤ k) : c i = d i := by
      have h := Nat.lt_succ_of_le lt
      have j := Nat.lt_succ_of_lt h
      simp only [c,b,a,extend,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt j)),
        ite_eq_right (Nat.ne_of_lt j),ite_eq_right (Nat.ne_of_lt h)]
    have anchors : Anchors c ρ := by
      unfold Anchors
      rw [small 0 (Nat.zero_le _),small 1 (Nat.le_trans (by decide) lo),small 2 lo]
      exact init
    have step := ih (k+3) (Nat.le_trans lo (Nat.le_add_right ..)) anchors
    dsimp only at step
    rw [suffixRows,List.length_cons,Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm k]
    refine ⟨step.1,fun ok => ?_⟩
    obtain ⟨pair,tail⟩ := step.2 ok
    have pair' : (b k ρ).2 ∧ (b (k+2) ρ).2 := by
      simpa only [c,extend,ite_true,meaning] using pair
    have prefixOk : (d k ρ).2 := by
      simpa only [b,a,extend,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self k))),
        ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self k))] using pair'.1
    have bit : (d (digit x) ρ).1.select (d 0 ρ).1 (d 1 ρ).1 = (d (digit y) ρ).1 := by
      have lt : digit y ≠ k+1 :=
        Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_trans (by cases y <;> decide) lo))
      simpa only [b,a,extend,ite_true,meaning,ite_eq_right lt] using pair'.2
    refine ⟨prefixOk,fun p mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|rest
    · cases x <;> cases y <;> simp [digit,init.1,init.2.1,Tree.select] at bit <;> rfl
    exact tail _ rest

theorem rows_read (xs : Tests) (ρ : Env) (η : Relations) :
    Premise (rows xs) η ρ ∧ (Conclusion (rows xs) η ρ → Agrees xs) := by
  let d := extend η (extend η (extend η emptyDen 0 .nil) 1 (.fork 0 0)) 2 .top
  have init : Anchors d ρ := ⟨rfl,rfl,True.intro⟩
  have result := suffix_read xs 2 (Nat.le_refl _) init η
  have last : (rows xs).getLast? = some {op:=17,a:=2,b:=2+3*xs.length,c:=1} := by
    have h := suffix_last xs 2
    unfold rows
    cases eq : suffixRows xs 2 <;> rw [eq] at h <;> first | contradiction | exact h
  unfold Premise Conclusion
  rw [last]
  exact ⟨result.1.2.2,fun ok => (result.2 ok).2⟩

end OathKernel.BIR.Visits
