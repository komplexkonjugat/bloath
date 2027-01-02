import Oath.BIR.Generic.Simulation
import Oath.BIR.Generic.Arrays

/- A scalar operation uses exactly the two operand positions from the
   scalar bridge. Their arguments can now read the current product or a
   persistent byte array. A store captures all three operands before the
   slot changes, even when the value itself contains an indexed load. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

def args (a b : α) : Nat → α := fun i => if i = 0 then a else b

mutual
inductive Word where
  | input (i : Nat)
  | field (i : Nat)
  | lit (n : Nat)
  | scalar (op : Scalar.Num) (a b : Word)
  | load (data : Bytes) (index : Word)

inductive Bytes where
  | buffer (i : Nat)
  | fill (value : Word)
  | put (data : Bytes) (index value : Word)
end

inductive Cond where
  | clause (op : Pred)
  | field (i : Nat)
  | scalar (op : Pred) (a b : Word)
  | neg (c : Cond)

mutual
def Word.eval (x : Inputs) (s : BIR.Values) : Word → Nat
  | .input i => x i
  | .field i => (s i).num
  | .lit n => n
  | .scalar op a b => op.eval (args (a.eval x s) (b.eval x s))
  | .load data index => data.eval x s (index.eval x s)

def Bytes.eval (x : Inputs) (s : BIR.Values) : Bytes → Nat → Nat
  | .buffer i => (s i).bytes
  | .fill v => fun _ => v.eval x s
  | .put a i v => storeByte (a.eval x s) (i.eval x s) (v.eval x s)
end

def Cond.eval (x : Inputs) (s : BIR.Values) : Cond → Bool
  | .clause op => op.eval x
  | .field i => (s i).bit
  | .scalar op a b => op.eval (args (a.eval x s) (b.eval x s))
  | .neg c => !c.eval x s

def Cond.invert : Cond → Cond
  | .clause op => .clause op.invert
  | .neg c => c
  | .scalar op a b => .scalar op.invert a b
  | .field i => .neg (.field i)

theorem Cond.invert_eval (c : Cond) : c.invert.eval x s = !c.eval x s := by
  cases c <;> simp only [invert,eval,Pred.invert_eval,Bool.not_not]

-- Only a literal divisor of two enables the unsigned half operation.
def Word.rhs : Word → Scalar.Num
  | .lit n => .lit n
  | _ => .input 1

theorem Word.rhs_eval (a b : Word) :
    b.rhs.eval (args (a.eval x s) (b.eval x s)) = b.eval x s := by cases b <;> rfl

-- Write each argument to its own index. This uses exactly the persistent
-- array expressions used by ordinary stores, including the default word.
def inputWords (i : Nat) : Nat → Bytes
  | 0 => .fill (.lit 0)
  | n+1 => .put (inputWords (i+1) n) (.lit i) (.input i)

def words (x : Inputs) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x i :: words x (i+1) n

theorem inputWords_read (n : Nat) :
    (inputWords i n).eval x s (i+j) = sliceWord (words x i n) j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => simp [inputWords,Bytes.eval,Word.eval,storeByte,words,sliceWord,Wire.itemAt]
    | succ j =>
      have ne : i+j.succ ≠ i := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j))
      rw [inputWords,Bytes.eval,storeByte,Word.eval,Word.eval,ite_eq_right ne,← Nat.add_assoc,Nat.add_right_comm i j 1]
      exact ih (i := i+1) (j := j)

theorem inputWords_eval (x : Inputs) (s : BIR.Values) (n : Nat) :
    (inputWords 0 n).eval x s = sliceWord (words x 0 n) := by
  funext j
  simpa only [Nat.zero_add] using inputWords_read (x := x) (s := s) (i := 0) (j := j) n

theorem words_read (inside : j < n) :
    sliceWord (words x i n) j = x (i+j) := by
  induction n generalizing i j with
  | zero => exact False.elim (Nat.not_lt_zero _ inside)
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change sliceWord (words x (i+1) n) j = _
      rw [ih (Nat.lt_of_succ_lt_succ inside),Nat.add_right_comm,Nat.add_assoc]

inductive Item where
  | num (ty : Ty) (a : Word)
  | bit (b : Cond)
  | bytes (size : Nat) (a : Bytes)
  | flags (size : Nat)

def Item.lift (a b : Word) : Register → Item
  | .num t v => .num t (.scalar v a b)
  | .bit op => .bit (.scalar op a b)

def Item.datum (x : Inputs) (s : BIR.Values) : Item → Datum
  | .num _ e => .word (e.eval x s)
  | .bit c => .word (c.eval x s).toNat
  | .bytes n a => .owned 8 n (a.eval x s)
  | .flags n => .owned 1 n (sliceWord (words x 0 n))

def Item.Valid (x : Inputs) (s : BIR.Values) : Item → Prop
  | .num t e => e.eval x s < 2^t.bits
  | .bit _ => True
  | .bytes n a => n < 2^64 ∧ ∀ i, i < n → a.eval x s i < 2^8
  | .flags n => n < 2^64 ∧ ∀ i, i < n → x i < 2^1

theorem Item.lift_valid (v : Register) (valid : v.Valid (args (a.eval x s) (b.eval x s))) :
    (lift a b v).Valid x s := by cases v <;> exact valid

theorem Item.lift_datum (v : Register) :
    (lift a b v).datum x s = .word (v.eval (args (a.eval x s) (b.eval x s))) := by
  cases v <;> rfl

def indexGuard (i : Word) (n : Nat) (b : Bounds) : Cond :=
  let valid := Pred.lt (.input 0) (.lit n)
  let test := match b with
    | .indexMax max => Pred.both (.le (.input 0) (.lit max)) valid
    | _ => valid
  .scalar test i (.lit 0)

theorem indexGuard_iff (i : Word) (n : Nat) (b : Bounds) :
    (indexGuard i n b).eval x s = true ↔ permits (i.eval x s) b = true ∧ i.eval x s < n := by
  cases b <;> simp [indexGuard,Cond.eval,Pred.eval,Num.eval,args,permits]

-- Neither an array nor an entire loop state can be a scalar result.
abbrev Output := Return Cond Word

def Output.eval (x : Inputs) (s : BIR.Values) : Output → Nat
  | .num a => a.eval x s
  | .bit c => (c.eval x s).toNat

end Oath.BIR.Generic.Loops
