import Oath.Wasm.Reader

namespace Oath.Wasm
set_option backward.match.sparseCases false

inductive Val where
  | i32 | i64 | f32 | f64 | v128 | funcRef | externRef
  deriving DecidableEq

def valType : Nat → Option Val
  | 0x7f => some .i32
  | 0x7e => some .i64
  | 0x7d => some .f32
  | 0x7c => some .f64
  | 0x7b => some .v128
  | 0x70 => some .funcRef
  | 0x6f => some .externRef
  | _ => none

def valueType : Read Val := do
  let some t := valType (← byte) | failure
  return t

def refType : Read Val := do
  let t ← valueType
  guard (t = .funcRef ∨ t = .externRef)
  return t

inductive BlockType where
  | empty
  | value (ty : Val)
  | signature (index : Nat)
  deriving DecidableEq

def blockType : Read BlockType := do
  let b::tail ← get | failure
  if b = 0x40 then
    set tail
    return .empty
  if let some ty := valType b then
    set tail
    return .value ty
  let .ofNat idx ← s33 | failure
  return .signature idx

structure MemArg where
  align : Nat
  offset : Nat
  deriving DecidableEq

def memArg (maxAlign : Nat) : Read MemArg := do
  let align ← u32
  guard (align ≤ maxAlign)
  return ⟨align,← u32⟩

-- Alignment is encoded as the base-two logarithm of the access size.
def scalarAlign : Nat → Nat
  | 0x29 | 0x2b | 0x37 | 0x39 => 3
  | 0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 2
  | 0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 1
  | _ => 0

inductive VectorArg where
  | plain
  | raw (bytes : Bytes)
  | lane (index : Nat)
  | memory (arg : MemArg)
  | memoryLane (arg : MemArg) (index : Nat)
  deriving DecidableEq

-- Keep numeric operation codes within their instruction families. In
-- particular, float constants retain all payload and sign bits.
inductive Instr where
  | unreachable | nop
  | block (ty : BlockType) | loop (ty : BlockType) | branchIf (ty : BlockType)
  | otherwise | finish
  | br (label : Nat) | brIf (label : Nat) | brTable (labels : List Nat) (fallback : Nat)
  | ret | call (index : Nat) | indirect (type table : Nat)
  | drop | select (ty : Option Val)
  | localGet (index : Nat) | localSet (index : Nat) | localTee (index : Nat)
  | globalGet (index : Nat) | globalSet (index : Nat)
  | tableGet (index : Nat) | tableSet (index : Nat)
  | access (opcode : Nat) (arg : MemArg)
  | size | grow
  | int32 (value : Int) | int64 (value : Int) | float32 (bits : Nat) | float64 (bits : Nat)
  | numeric (opcode : Nat)
  | refNull (ty : Val) | refIsNull | refFunc (index : Nat)
  | saturating (opcode : Nat)
  | memoryInit (data : Nat) | dataDrop (data : Nat) | memoryCopy | memoryFill
  | tableInit (elem table : Nat) | elemDrop (elem : Nat) | tableCopy (dst src : Nat)
  | tableGrow (index : Nat) | tableSize (index : Nat) | tableFill (index : Nat)
  | simd (opcode : Nat) (arg : VectorArg)
  deriving DecidableEq

def lane (count : Nat) : Read Nat := do
  let i ← byte
  guard (i < count)
  return i

def lanes (op : Nat) : Nat :=
  if op ≤ 0x17 then 16 else if op ≤ 0x1a then 8
  else if op ≤ 0x1c || op = 0x1f || op = 0x20 then 4 else 2

-- Unassigned encodings inside the standard 128-bit SIMD space.
def reserved : List Nat :=
  [0x9a,0xa2,0xa5,0xa6,0xaf,0xb0,0xb2,0xb3,0xb4,0xbb,
   0xc2,0xc5,0xc6,0xcf,0xd0,0xd2,0xd3,0xd4,0xe2,0xee]

def vectorArg (op : Nat) : Read VectorArg := do
  if op = 0 || op = 0x0b then return .memory (← memArg 4)
  if op ≤ 6 then return .memory (← memArg 3)
  if op ≤ 0x0a then return .memory (← memArg (op - 7))
  if op = 0x0c then return .raw (← fixed 16)
  if op = 0x0d then return .raw (← many (lane 32) 16 [])
  if 0x15 ≤ op && op ≤ 0x22 then return .lane (← lane (lanes op))
  if 0x54 ≤ op && op ≤ 0x5b then
    let k := (op - 0x54) % 4
    return .memoryLane (← memArg k) (← lane (16 / 2^k))
  if op = 0x5c || op = 0x5d then return .memory (← memArg (op - 0x5a))
  return .plain

-- Decode the whole unsigned subopcode before dispatch. In particular,
-- relaxed SIMD (0x100 through 0x113) cannot alias an ordinary instruction.
def vectorOp (op : Nat) : Read Instr :=
  if op < 0x100 && !reserved.contains op then return .simd op (← vectorArg op)
  else failure

theorem relaxed {op : Nat} (high : 0x100 ≤ op) (bytes : Bytes) : vectorOp op bytes = none := by
  unfold vectorOp
  rw [decide_eq_false (Nat.not_lt_of_ge high)]
  rfl

def bulk : Read Instr := do
  match ← u32 with
  | 8 =>
    let d ← u32
    expect 0
    return .memoryInit d
  | 9 => return .dataDrop (← u32)
  | 10 => expect 0; expect 0; return .memoryCopy
  | 11 => expect 0; return .memoryFill
  | 12 => return .tableInit (← u32) (← u32)
  | 13 => return .elemDrop (← u32)
  | 14 => return .tableCopy (← u32) (← u32)
  | 15 => return .tableGrow (← u32)
  | 16 => return .tableSize (← u32)
  | 17 => return .tableFill (← u32)
  | op => guard (op < 8); return .saturating op

def little (bs : Bytes) := bs.foldr (fun b n => b + 256*n) 0

def instruction : Read Instr := do
  match ← byte with
  | 0x00 => return .unreachable
  | 0x01 => return .nop
  | 0x02 => return .block (← blockType)
  | 0x03 => return .loop (← blockType)
  | 0x04 => return .branchIf (← blockType)
  | 0x05 => return .otherwise
  | 0x0b => return .finish
  | 0x0c => return .br (← u32)
  | 0x0d => return .brIf (← u32)
  | 0x0e => return .brTable (← vec u32) (← u32)
  | 0x0f => return .ret
  | 0x10 => return .call (← u32)
  | 0x11 => return .indirect (← u32) (← u32)
  | 0x1a => return .drop
  | 0x1b => return .select none
  | 0x1c => guard ((← u32) = 1); return .select (some (← valueType))
  | 0x20 => return .localGet (← u32)
  | 0x21 => return .localSet (← u32)
  | 0x22 => return .localTee (← u32)
  | 0x23 => return .globalGet (← u32)
  | 0x24 => return .globalSet (← u32)
  | 0x25 => return .tableGet (← u32)
  | 0x26 => return .tableSet (← u32)
  | 0x3f => expect 0; return .size
  | 0x40 => expect 0; return .grow
  | 0x41 => return .int32 (← i32)
  | 0x42 => return .int64 (← i64)
  | 0x43 => return .float32 (little (← fixed 4))
  | 0x44 => return .float64 (little (← fixed 8))
  | 0xd0 => return .refNull (← refType)
  | 0xd1 => return .refIsNull
  | 0xd2 => return .refFunc (← u32)
  | 0xfc => bulk
  | 0xfd => vectorOp (← u32)
  | op =>
    if 0x28 ≤ op && op ≤ 0x3e then return .access op (← memArg (scalarAlign op))
    guard (0x45 ≤ op ∧ op ≤ 0xc4)
    return .numeric op

-- The flat instruction stream includes each delimiter. A true stack
-- entry admits one else. The function itself contributes label depth 0.
def labelsOK (depth : Nat) : Instr → Bool
  | .br n | .brIf n => n ≤ depth
  | .brTable ns n => n ≤ depth && ns.all (· ≤ depth)
  | _ => true

def scan : Nat → List Bool → List Instr → Read (List Instr)
  | 0,_,_ => failure
  | fuel+1,stack,acc => do
    let op ← instruction
    let ops := op::acc
    match op with
    | .block _ | .loop _ => scan fuel (false::stack) ops
    | .branchIf _ => scan fuel (true::stack) ops
    | .otherwise =>
      let true::tail := stack | failure
      scan fuel (false::tail) ops
    | .finish =>
      match stack with
      | [] => return ops.reverse
      | _::tail => scan fuel tail ops
    | _ =>
      guard (labelsOK stack.length op)
      scan fuel stack ops

def expression : Read (List Instr) := do scan (← get).length [] []

end Oath.Wasm
