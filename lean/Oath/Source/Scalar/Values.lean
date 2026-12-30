import Oath.BIR.Generic.Scalar

/- Source operands are immutable. They have no BIR sites, register
   numbers, bounds annotations, or access to compiler type tables.
   The two languages share the mathematical fixed-width word laws. -/
namespace Oath.Source.Scalar
open Oath.BIR.Generic (Integer Arithmetic bits)
set_option backward.match.sparseCases false

inductive TypeOf where
  | unit | boolean | number (t : Integer)
  deriving DecidableEq

def TypeOf.width : TypeOf → Nat
  | .unit => 0
  | .boolean => 1
  | .number t => t.bits

inductive Pure where
  | wrapAdd | wrapSub | wrapMul | land | lor | xor
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def Pure.comparison : Pure → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | .wrapAdd | .wrapSub | .wrapMul | .land | .lor | .xor => false

def Pure.apply (op : Pure) (t : Integer) (a b : Nat) : Nat :=
  let x := t.value a
  let y := t.value b
  match op with
  | .wrapAdd => t.encode (x+y)
  | .wrapSub => t.encode (x-y)
  | .wrapMul => t.encode (x*y)
  | .land => bits (· && ·) t.bits a b
  | .lor => bits (· || ·) t.bits a b
  | .xor => bits (· != ·) t.bits a b
  | .eq => (decide (x = y)).toNat
  | .ne => (decide (x ≠ y)).toNat
  | .lt => (decide (x < y)).toNat
  | .le => (decide (x ≤ y)).toNat
  | .gt => (decide (x > y)).toNat
  | .ge => (decide (x ≥ y)).toNat

inductive Op where
  | checked (t : Integer) (op : Arithmetic)
  | binary (t : Integer) (op : Pure)
  | complement (t : TypeOf)
  | cast (src dst : Integer)
  deriving DecidableEq

def Op.input : Op → TypeOf
  | .checked t _ | .binary t _ | .cast t _ => .number t
  | .complement ty => ty

def Op.output : Op → TypeOf
  | .checked t _ | .cast _ t => .number t
  | .binary t op => if op.comparison then .boolean else .number t
  | .complement ty => ty

-- A zero divisor takes priority over signed overflow. Division and
-- remainder truncate toward zero; signed right shift rounds down.
def arithmetic (t : Integer) (op : Arithmetic) (a b : Nat) : Except Nat Nat :=
  let x := t.value a
  let y := t.value b
  let fit := fun z => if t.fits z then Except.ok (t.encode z) else .error 0
  match op with
  | .add => fit (x+y)
  | .sub => fit (x-y)
  | .mul => fit (x*y)
  | .neg => fit (-x)
  | .div | .rem =>
    if b = 0 then .error 1
    else if t.signed = true ∧ a = t.modulus / 2 ∧ b = t.modulus - 1 then .error 0
    else .ok (t.encode (if op = .div then x.tdiv y else x.tmod y))
  | .shl => if b < t.bits then .ok ((a <<< b) % t.modulus) else .error 2
  | .shr => if b < t.bits then .ok (t.encode (x / (2^b))) else .error 2

def Op.run (op : Op) (a b : Nat) : Except Nat Nat :=
  match op with
  | .checked t k => arithmetic t k a b
  | .binary t k => .ok (k.apply t a b)
  | .cast t u => .ok (u.encode (t.value a))
  | .complement t => .ok (2^t.width - 1 - a)

abbrev Inputs := Nat → Nat

inductive Value where
  | arg (ty : TypeOf) (index : Nat)
  | lit (ty : TypeOf) (n : Nat)
  | app (op : Op) (a b : Value)
  deriving DecidableEq

def Value.ty : Value → TypeOf
  | .arg t _ | .lit t _ => t
  | .app op .. => op.output

-- Only successful reductions can bind an application. The default on
-- error is unreachable: Tree.eval stops at the corresponding operation.
def Value.eval (x : Inputs) : Value → Nat
  | .arg t i => x i % 2^t.width
  | .lit t n => n % 2^t.width
  | .app op a b => ((op.run (a.eval x) (b.eval x)).toOption.getD 0) % 2^op.output.width

theorem Value.bound (v : Value) (x : Inputs) : v.eval x < 2^v.ty.width := by
  cases v <;> exact Nat.mod_lt _ (Nat.two_pow_pos _)

inductive Outcome where
  | returned (bits : Nat)
  | denied
  | trap (kind : Nat)
  deriving DecidableEq, Repr

def fault (mode : BIR.Mode) (k : Nat) : Outcome :=
  if k = 4 ∧ mode = .contract then .denied else .trap k

-- A suspended continuation avoids building the unselected subtree
-- during concrete evaluation. Each operation is sequenced even when
-- its value is dead. An assertion or a contract is an ordinary test
-- with a distinct failure arm.
inductive Tree where
  | perform (op : Op) (a b : Value) (next : Unit → Tree)
  | branch (c : Value) (yes no : Unit → Tree)
  | ret (v : Value)
  | fail (kind : Nat)
  | outside

def Tree.eval (mode : BIR.Mode) (x : Inputs) : Tree → Option Outcome
  | .perform op a b k =>
    match op.run (a.eval x) (b.eval x) with
    | .error e => some (.trap e)
    | .ok _ => (k ()).eval mode x
  | .branch c y n => if c.eval x = 1 then (y ()).eval mode x else (n ()).eval mode x
  | .ret v => some (.returned (v.eval x))
  | .fail e => some (fault mode e)
  | .outside => none

def firstFault (a b : Option Outcome) := a.or b

theorem permutation (a b : Option Outcome) :
    firstFault a b = firstFault b a ↔ ∀ u v, a = some u → b = some v → u = v := by
  cases a <;> cases b <;> simp [firstFault,Option.or]

theorem first_error (h : op.run (a.eval x) (b.eval x) = .error e) (k : Unit → Tree) (m) :
    (Tree.perform op a b k).eval m x = some (.trap e) := by
  simp only [Tree.eval,h]

end Oath.Source.Scalar
