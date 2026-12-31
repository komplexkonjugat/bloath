import Init

/- A total lookup by structural recursion on the list. -/
namespace OathKernel

set_option backward.match.sparseCases false

variable {A : Type} {x : A} {xs : List A} {i : Nat}

def position : List A → Nat → Option A
  | [],_ => none
  | a::_,0 => some a
  | _::as,n+1 => position as n

theorem position_mem (e : position xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero => cases e; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih (i := i) e)

theorem position_lt (e : position xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih (i := i) e)

theorem position_some (h : i < xs.length) : ∃ a, position xs i = some a := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a xs ih =>
    cases i with
    | zero => exact ⟨a,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

end OathKernel
