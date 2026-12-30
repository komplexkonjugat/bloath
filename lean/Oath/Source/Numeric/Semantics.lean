import Oath.Source.Control.Refinement

/- Source computations name results by expression number. A new
   arithmetic expression makes a fresh choice, even with identical
   operands. Reading a let binding reuses its chosen bits. Neither
   expression numbers nor operands come from the linked program. -/
namespace Oath.Source.Numeric
open BIR.Generic (FP Integer Simd Datum Exit Produced Paired)
set_option backward.match.sparseCases false

inductive Ty where
  | word (ty : Scalar.TypeOf)
  | float (f : FP)
  | vector (t : Simd)
  | array (t : Simd)
  | mask (count : Nat)
  deriving DecidableEq

def Ty.width : Ty → Nat
  | .word t => t.width
  | .float f => f.width
  | .vector t | .array t => t.format.width
  | .mask _ => 1

def Ty.scalar : Ty → Bool
  | .word _ | .float _ => true
  | _ => false

abbrev Inputs := Nat → Nat → Nat

def Ty.input (t : Ty) (x : Nat → Nat) : Datum :=
  let atLane := fun i => x i % 2^t.width
  match t with
  | .word _ | .float _ => .word (atLane 0)
  | .vector v => .lanes v.format ((List.range v.count).map atLane)
  | .array v => .owned v.format.width v.count atLane
  | .mask n => .owned 1 n atLane

inductive Value where
  | arg (ty : Ty) (index : Nat)
  | lit (ty : Ty) (bits : Nat)
  | result (ty : Ty) (origin : Nat)
  deriving DecidableEq

def Value.ty : Value → Ty
  | .arg t _ | .lit t _ | .result t _ => t

structure Env where
  inputs : Inputs
  results : Nat → Datum := fun _ => .word 0

def Env.put (x : Env) (o : Nat) (v : Datum) : Env :=
  {x with results := fun j => if j = o then v else x.results j}

def Value.read (x : Env) : Value → Datum
  | .arg t i => t.input (x.inputs i)
  | .lit _ n => .word n
  | .result _ i => x.results i

-- Only well-typed operand lists reach the source operations below.
-- An owned array is read once in order, never by its machine address.
def number : Datum → Nat
  | .word n => n
  | _ => 0

def elements : Datum → List Nat
  | .lanes _ xs => xs
  | .owned _ n atLane => (List.range n).map atLane
  | _ => []

inductive Real where
  | bits (f : FP) (toBits : Bool)
  | neg (f : FP)
  | binary (f : FP) (tag : Nat)
  | math (f : FP) (tag : Nat)
  | fromInt (f : FP) (t : Integer)
  | toInt (f : FP) (t : Integer)
  | convert (f g : FP)
  deriving DecidableEq

def Real.input : Real → Ty
  | .bits f false => .word (.number ⟨f.width,false⟩)
  | .fromInt _ t => .word (.number t)
  | .bits f true | .neg f | .binary f _ | .math f _ | .toInt f _ | .convert f _ => .float f

def Real.output : Real → Ty
  | .bits f true => .word (.number ⟨f.width,false⟩)
  | .toInt _ t => .word (.number t)
  | .binary f tag => if 21 ≤ tag then .word .boolean else .float f
  | .bits f false | .neg f | .math f _ | .fromInt f _ | .convert _ f => .float f

def Real.valid : Real → Bool
  | .binary _ tag => FP.binaryTag tag
  | .math _ tag => tag < 5
  | .convert f g => decide (f ≠ g)
  | .bits .. | .neg .. | .fromInt .. | .toInt .. => true

def Real.eval (a b : Nat) : Real → Nat
  | .bits .. => a
  | .neg f => f.negate a
  | .binary f tag => f.binary tag a b
  | .math f tag => f.math tag a
  | .fromInt f t => f.fromInt (t.value a)
  | .toInt f t => f.toInt t.bits t.signed a
  | .convert f g => f.convert g a

def Real.arithmetic : Real → Option FP
  | .binary f tag => if 16 ≤ tag ∧ tag ≤ 19 then some f else none
  | .math f tag => if tag ≠ 1 then some f else none
  | .convert _ g => some g
  | .bits .. | .neg .. | .fromInt .. | .toInt .. => none

def Real.Allows (op : Real) (a b : Nat) : Prop :=
  match op.arithmetic with
  | none => a = b
  | some f => Produced f a b

inductive Lane where
  | splat | fromArray | binary (tag : Nat) | select | reduce
  deriving DecidableEq

def Lane.inputs (t : Simd) : Lane → Ty × Ty × Ty
  | .splat => (.float t.format,.float t.format,.float t.format)
  | .fromArray => (.array t,.array t,.array t)
  | .select => (.mask t.count,.vector t,.vector t)
  | .binary _ | .reduce => (.vector t,.vector t,.vector t)

def Lane.output (t : Simd) : Lane → Ty
  | .binary tag => if 21 ≤ tag then .mask t.count else .vector t
  | .reduce => .float t.format
  | .select | .splat | .fromArray => .vector t

def Lane.valid (t : Simd) (op : Lane) : Bool :=
  decide (0 < t.count ∧ t.count ≤ 64) &&
    match op with | .binary k => FP.binaryTag k | _ => true

def Lane.eval (t : Simd) (a b c : Datum) : Lane → Datum
  | .splat => .lanes t.format (List.replicate t.count (number a))
  | .fromArray => .lanes t.format (elements a)
  | .binary tag =>
    let xs := (elements a).zipWith (t.format.binary tag) (elements b)
    if 21 ≤ tag then Simd.mask xs else .lanes t.format xs
  | .select => .lanes t.format (Simd.select (elements a) (elements b) (elements c))
  | .reduce =>
    match elements a with
    | first::rest => .word (rest.foldl (t.format.binary 16) first)
    | [] => .word 0

inductive Lane.Allows (t : Simd) (op : Lane) : Datum → Datum → Prop
  | exact : Allows t op v v
  | arithmetic (kind : op = .binary tag) (range : 16 ≤ tag ∧ tag ≤ 19)
      (pairs : Paired (Produced t.format) xs ys) :
      Allows t op (.lanes t.format xs) (.lanes t.format ys)
  | sum (kind : op = .reduce) (many : 2 ≤ t.count) (choice : Produced t.format a b) :
      Allows t op (.word a) (.word b)

inductive Tree where
  | real (o : Nat) (op : Real) (a b : Value) (next : Unit → Tree)
  | lanes (o : Nat) (t : Simd) (op : Lane) (a b c : Value) (next : Unit → Tree)
  | array (o : Nat) (t : Simd) (items : List Value) (next : Unit → Tree)
  | int (o : Nat) (op : Scalar.Op) (a b : Value) (next : Unit → Tree)
  | test (c : Value) (yes no : Unit → Tree)
  | ret (v : Value)
  | fail (origin kind : Nat)
  | outside

def arrayValue (x : Env) (t : Simd) (vs : List Value) : Datum :=
  let raw := vs.map fun v => number (v.read x)
  .owned t.format.width raw.length (BIR.Generic.sliceWord raw)

def fault (m : BIR.Mode) (o k : Nat) : Exit :=
  if k = 4 ∧ m = .contract then .denied else .trap k (some o)

-- A fault cuts off all later operands, including the continuation of
-- an enclosing expression or contract. The first fault keeps its site.
def Tree.Runs (m : BIR.Mode) (x : Env) : Tree → Exit → Prop
  | .real o op a b k,e =>
    ∃ r, op.Allows (op.eval (number (a.read x)) (number (b.read x))) r ∧
      (k ()).Runs m (x.put o (.word r)) e
  | .lanes o t op a b c k,e =>
    ∃ r, op.Allows t (op.eval t (a.read x) (b.read x) (c.read x)) r ∧
      (k ()).Runs m (x.put o r) e
  | .array o t vs k,e => (k ()).Runs m (x.put o (arrayValue x t vs)) e
  | .int o op a b k,e =>
    match op.run (number (a.read x)) (number (b.read x)) with
    | .error tag => e = .trap tag (some o)
    | .ok r => (k ()).Runs m (x.put o (.word r)) e
  | .test c y n,e =>
    if number (c.read x) = 1 then (y ()).Runs m x e else (n ()).Runs m x e
  | .ret v,e => e = .returned (v.read x)
  | .fail o tag,e => e = fault m o tag
  | .outside,_ => False

structure Parameter where
  ty : Ty
  moved : Bool

structure Function where
  params : List Parameter
  result : Ty
  body : Tree

end Oath.Source.Numeric
