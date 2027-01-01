import Oath.BIR.Generic.Bits

/- Shared wire types and register, frame and observation vocabulary.
   The single-operation agreement lemmas also quantify over a typed
   instruction, its operands and an arbitrary successor. There is no
   decoder, program transition function or execution relation here. -/
namespace Oath.BIR

inductive Ty where
  | unit | bool | u8 | u16 | u32 | u64 | i64 | pair
  | view (size : Option Nat) -- immutable u32 slice or fixed array
  | bytes (size : Nat) -- owned, local [u8; size]
  deriving DecidableEq, Repr

def Ty.width : Ty → Nat
  | .unit | .pair | .view _ | .bytes _ => 0 | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32
  | .u64 | .i64 => 64

def Ty.bits (t : Ty) := if t = .i64 then 63 else t.width

inductive Mode where
  | contract | frozen
  deriving DecidableEq, Repr

inductive Trap where
  | overflow | divisionByZero | requiresClause | ensuresClause | bounds | shiftOutOfBounds
  deriving DecidableEq, Repr

inductive Loc where
  | reg (i : Nat) | slot (i : Nat)
  deriving DecidableEq, Repr

inductive Bin where
  | add | sub | mul | div | rem | eq | ne | lt | le | gt | ge
  | bitAnd | bitOr | shl | shr
  deriving DecidableEq, Repr

abbrev Origin := Option Nat

inductive Bounds where
  | checked | proved | indexMax (maximum : Nat)
  deriving DecidableEq, Repr

inductive Memory where
  | fill (dst size src : Nat)
  | load (dst slot index : Nat) (bounds : Bounds) (site : Origin)
  | store (slot index src : Nat) (bounds : Bounds) (site : Origin)
  deriving DecidableEq, Repr

inductive Instr where
  | const (dst : Nat) (type : Ty) (value : Nat)
  | copy (dst src : Loc) (take : Bool)
  | extend (dst src : Nat) (fromTy toTy : Ty)
  | trunc (dst src : Nat) (fromTy toTy : Ty)
  | toSigned (dst src : Nat) (site : Origin)
  | binary (dst : Nat) (type : Ty) (op : Bin) (inferred : Bool) (x y : Nat) (site : Origin)
  | tuple (dst x y : Nat)
  | project (dst slot : Nat) (high : Bool)
  | call (dst callee arg : Nat) (site : Origin)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Trap) (site : Origin)
  | memory (op : Memory)
  deriving DecidableEq, Repr

inductive FieldTy where
  | num | bit | bytes (size : Nat)
  deriving DecidableEq, Repr

def Ty.field : Ty → FieldTy
  | .bool => .bit
  | .bytes n => .bytes n
  | _ => .num

structure Plan where
  preheader : Nat
  header : Nat
  latch : Nat
  captures : List Nat
  fields : List (Nat × FieldTy)
  deriving DecidableEq, Repr

structure Function where
  params : List Ty
  result : Ty
  blocks : List (List Instr)
  deriving DecidableEq, Repr

structure Program where
  name : List Nat
  params : List Ty
  result : Ty
  blocks : List (List Instr)
  plans : List Plan
  callees : List Function
  recursive : Option Nat
  deriving DecidableEq, Repr

structure Frame (α : Type) where
  block : Nat
  pc : Nat
  get : Loc → Option α

def Frame.goto (s : Frame α) (b : Nat) : Frame α := {s with block := b, pc := 0}

def Frame.write (s : Frame α) (dst : Loc) (v : α) (kill : Option Loc := none) : Frame α :=
  ⟨s.block,s.pc+1,fun i => if i = dst then some v else if some i = kill then none else s.get i⟩

inductive Value where
  | word (n : Nat)
  | pair (a b : Nat)
  | bytes (size : Nat) (contents : Nat → Nat)

-- A write changes a single observation. No equality of functions is
-- required to express either the hit law or the frame property.
def storeByte (a : Nat → Nat) (i v : Nat) := fun j => if j = i then v else a j

theorem load_store_same (a : Nat → Nat) (i v : Nat) : storeByte a i v i = v :=
  ite_eq_left rfl

theorem load_store_other (a : Nat → Nat) (i v j : Nat) (h : j ≠ i) :
    storeByte a i v j = a j := ite_eq_right h

-- A saved frame still points at the call instruction. Returning writes
-- exactly one destination and advances that frame to its successor.
structure Saved (α : Type) where
  id : Nat
  frame : Frame α
  dst : Nat

structure Stack (α : Type) where
  id : Nat
  frame : Frame α
  saved : List (Saved α)

def Stack.top (f : Frame α) : Stack α := ⟨0,f,[]⟩

def Stack.write (s : Stack α) (d : Loc) (v : α) (kill : Option Loc := none) :=
  {s with frame := s.frame.write d v kill}

def Stack.goto (s : Stack α) (b : Nat) := {s with frame := s.frame.goto b}

def argument (v : α) : Frame α :=
  ⟨0,0,fun | .slot 0 => some v | _ => none⟩

def Stack.enter (s : Stack α) (d callee : Nat) (v : α) : Stack α :=
  ⟨callee,argument v,⟨s.id,s.frame,d⟩ :: s.saved⟩

def Saved.resume (caller : Saved α) (rest : List (Saved α)) (v : α) : Stack α :=
  ⟨caller.id,caller.frame.write (.reg caller.dst) v,rest⟩

abbrev State := Stack Value

inductive Outcome where
  | normal (value : Nat)
  | denied
  | trap (kind : Trap) (site : Origin)
  | proofGap (site : Origin)
  | outsideProfile (site : Origin)
  | stuck
  deriving DecidableEq, Repr

-- Only an outermost *terminator* may deny admission. Arithmetic traps
-- (also during a requirement) never go through this rule.
def terminal (mode : Mode) (depth : Nat) (kind : Trap) (site : Origin) : Outcome :=
  if mode = .contract ∧ depth = 0 ∧ kind = .requiresClause then .denied else .trap kind site

theorem denied_iff :
    terminal mode depth kind site = .denied ↔
      mode = .contract ∧ depth = 0 ∧ kind = .requiresClause := by
  unfold terminal
  split <;> simp_all

inductive Move where
  | more (next : State)
  | stop (result : Outcome)

def arithmetic (ty : Ty) (op : Bin) (inferred : Bool) (site : Origin)
    (a b : Nat) (k : Nat → Move) : Move :=
  let fail := fun t => Move.stop (if inferred then .proofGap site else .trap t site)
  match op with
  | .add => if a + b < 2 ^ ty.bits then k (a+b) else fail .overflow
  | .sub =>
    if ty = .i64 then
      if b ≤ a ∧ a-b < 2^63 then k (a-b) else .stop (.outsideProfile site)
    else if b ≤ a then k (a-b) else fail .overflow
  | .mul => if a * b < 2 ^ ty.bits then k (a*b) else fail .overflow
  | .div => if b = 0 then fail .divisionByZero else k (a/b)
  | .rem => if b = 0 then fail .divisionByZero else k (a%b)
  | .bitAnd => k (Generic.bits (· && ·) ty.width a b)
  | .bitOr => k (Generic.bits (· || ·) ty.width a b)
  | .shl => if b < ty.width then k ((a <<< b) % 2^ty.width) else fail .shiftOutOfBounds
  | .shr => if b < ty.width then k (a >>> b) else fail .shiftOutOfBounds
  | .lt => k (decide (a < b)).toNat
  | .le => k (decide (a ≤ b)).toNat
  | .gt => k (decide (b < a)).toNat
  | .ge => k (decide (b ≤ a)).toNat
  | .eq => k (decide (a = b)).toNat
  | .ne => k (!decide (a = b)).toNat

def Ty.isView : Ty → Bool
  | .view _ => true
  | _ => false

abbrev Fields := List (Nat × FieldTy)
-- This is exactly as much information as the two flags and a value
-- in the mathematical library can carry. The machine retains fault kinds.
inductive Result where
  | returned (n : Nat)
  | denied
  | fault
  deriving Repr, DecidableEq

-- External inputs and the three sorts of header variables are disjoint.
-- Values in a transfer are evaluated simultaneously in the old state.
structure Contents where
  num : Nat := 0
  bit : Bool := false
  bytes : Nat → Nat := fun _ => 0

abbrev Values := Nat → Contents
def emptyValues : Values := fun _ => {}

inductive Failure where
  | mismatch (expected observed : Nat)
  | trap (kind : Trap) (site : Origin)
  deriving Repr, DecidableEq

def Failure.outcome : Failure → Outcome
  | .mismatch _ v => .normal v
  | .trap k i => .trap k i

-- Result relation used by both the scalar and immutable caller semantics.
def Mean (x y r : Nat) :=
  x ≤ r ∧ r < y ∧ r = (x+y)/2 ∧ r+r ≤ x+y ∧ x+y < r+r+2

end Oath.BIR
