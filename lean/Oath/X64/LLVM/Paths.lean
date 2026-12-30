import Oath.X64.LLVM.Terms

/- Explore both successors before accepting a data-dependent edge. Fuel
   exhaustion, a missing instruction and an unsupported operation all give
   none. Only a constant predicate may avoid checking a successor. -/
namespace Oath.X64.LLVM
set_option backward.match.sparseCases false
variable {σ : Type}

inductive Node (σ : Type) where
  | run (s : σ)
  | stop (a : Answer)

inductive Move (σ : Type) where
  | go (next : Node σ)
  | test (c : Expr) (yes no : Node σ)

def Move.pick (ρ : Inputs) : Move σ → Node σ
  | .go s => s
  | .test c y n => if c.eval ρ = 1 then y else n

def Move.branch (c : Expr) (y n : Node σ) : Move σ :=
  match c with
  | .lit v => .go (if v = 1 then y else n)
  | _ => .test c y n

theorem branch_pick {y n : Node σ} (ρ : Inputs) : (Move.branch c y n).pick ρ =
    if c.eval ρ = 1 then y else n := by cases c <;> rfl

abbrev Issue (σ : Type) := σ → Option (Move σ)

def explore (issue : Issue σ) : Nat → Node σ → Option Tree
  | _,.stop a => some (.leaf a)
  | 0,.run _ => none
  | k+1,.run s => do
    match ← issue s with
    | .go next => explore issue k next
    | .test c y n => return splitOn c (← explore issue k y) (← explore issue k n)

theorem explored {issue : Issue σ} (ok : explore issue (k+1) (.run s) = some t) (ρ : Inputs) :
    ∃ move u, issue s = some move ∧ explore issue k (move.pick ρ) = some u ∧
      u.eval ρ = t.eval ρ := by
  rw [explore] at ok
  obtain ⟨step,hit,h⟩ := Option.bind_eq_some_iff.mp ok
  cases step with
  | go => exact ⟨_,_,hit,h,rfl⟩
  | test c y n =>
    obtain ⟨a,yes,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,no,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    by_cases cond : c.eval ρ = 1
    · exact ⟨_,a,hit,by rw [Move.pick,ite_eq_left cond]; exact yes,
        by rw [split_eval,ite_eq_left cond]⟩
    · exact ⟨_,b,hit,by rw [Move.pick,ite_eq_right cond]; exact no,
        by rw [split_eval,ite_eq_right cond]⟩

end Oath.X64.LLVM
