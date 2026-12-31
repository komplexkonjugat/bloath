import OathKernel.Numerical

/- Unary specialization of the product calculus. Cumulative sums remove
   any monotonicity assumption on a proposed resource bound. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Numeric (f : Nat → Nat) := Primitive (a := .num) (b := .num) f
abbrev Update (f : Nat × (Nat × Nat) → Nat) :=
  Primitive (a := .pair .num (.pair .num .num)) (b := .num) f

variable {f g : Nat → Nat} {s : Nat × (Nat × Nat) → Nat} {m n : Nat}

theorem numeric_id : Numeric id := .ident
theorem numeric_zero : Numeric (fun _ => 0) := .zero

theorem update_state : Update (fun x => x.2.2) :=
  Primitive.compose (Primitive.second (a := .num) (b := .pair .num .num))
    (Primitive.second (a := .num) (b := .num))

theorem update_index : Update (fun x => x.1) :=
  Primitive.first (a := .num) (b := .pair .num .num)

theorem numeric_loop (base : Numeric f) (step : Update s) :
    Numeric (fun n => iteration f s n n) :=
  (numeric_id.both numeric_id).compose (base.loop step)

theorem numeric_addition :
    Primitive (a := .pair .num .num) (b := .num) (fun x : Nat × Nat => x.2 + x.1) := by
  have same (a n : Nat) : iteration id (fun x => x.2.2 + 1) a n = a+n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  have eq : (fun x : Nat × Nat => iteration id (fun a => a.2.2 + 1) x.2 x.1) =
      (fun x => x.2+x.1) := funext (fun x => same x.2 x.1)
  rw [← eq]
  exact numeric_id.loop (update_state.compose .next)

theorem numeric_twice : Numeric (fun x => x+x) :=
  (numeric_id.both numeric_id).compose numeric_addition

theorem numeric_power : Numeric (fun n => 2^n) := by
  let step := fun x : Nat × (Nat × Nat) => x.2.2+x.2.2
  have e (x n : Nat) : iteration (fun _ => 1) step x n = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteration,Nat.pow_succ,Nat.mul_two,ih]
  have eq : (fun x => iteration (fun _ => 1) step x x) = (fun x => 2^x) :=
    funext (fun _ => e _ _)
  rw [← eq]
  exact numeric_loop (numeric_zero.compose .next) (update_state.compose numeric_twice)

def cumulative (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cumulative f n + f n

theorem cumulative_above (f : Nat → Nat) (h : m < n) : f m ≤ cumulative f n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [cumulative]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | rfl
    · exact Nat.le_trans (ih l) (Nat.le_add_right ..)
    exact Nat.le_add_left ..

theorem numeric_sum (h : Numeric f) : Numeric (cumulative f) := by
  let step := fun x : Nat × (Nat × Nat) => x.2.2 + f x.1
  have e (x n : Nat) : iteration (fun _ => 0) step x n = cumulative f n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iteration,cumulative,ih]
  have eq : (fun x => iteration (fun _ => 0) step x x) = cumulative f := funext (fun _ => e _ _)
  rw [← eq]
  exact numeric_loop numeric_zero (((update_index.compose h).both update_state).compose numeric_addition)

def envelope (f : Nat → Nat) (n : Nat) := 2 ^ cumulative f (n+n+1)

theorem numeric_envelope (h : Numeric f) : Numeric (envelope f) :=
  ((numeric_twice.compose .next).compose (numeric_sum h)).compose numeric_power

theorem envelope_dominates (f : Nat → Nat) (h : m ≤ n) : 2^f (n+m) ≤ envelope f n :=
  Nat.pow_le_pow_right (by decide)
    (cumulative_above f (Nat.lt_succ_of_le (Nat.add_le_add_left h n)))

end OathKernel
