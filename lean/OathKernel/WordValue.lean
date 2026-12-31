import OathKernel.MarkedHistory

namespace OathKernel

set_option backward.match.sparseCases false

/- Interpret the right spine most significant bit first. -/

def bit : Tree → Nat
  | .nil => 0
  | .fork .. => 1

def unsigned : Tree → Nat
  | .nil => 0
  | .fork h t => unsigned t + bit h * 2^width t

def signed (x : Tree) : Int :=
  (unsigned x : Int) - (bit x.left : Int) * ((2^width x : Nat) : Int)

theorem unsigned_bound (x : Tree) : unsigned x < 2 ^ width x := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | fork a b _ ih =>
    rw [width, unsigned, Nat.pow_succ, Nat.mul_two]
    have small : bit a ≤ 1 := by cases a <;> simp only [bit] <;> decide
    have h := Nat.mul_le_mul_right (2^width b) small
    rw [Nat.one_mul] at h
    exact Nat.add_lt_add_of_lt_of_le ih h

end OathKernel
