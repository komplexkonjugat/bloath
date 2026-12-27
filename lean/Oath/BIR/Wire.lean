import Oath.BIR.Machine

/- Shared bind.Pack primitives. Literal envelopes reduce on lists of
   octets, including the checks for minimal encodings and exact frames. -/
namespace Oath.BIR.Wire
set_option backward.match.sparseCases false

abbrev Read := StateT (List Nat) Option

def byte : Read Nat
  | b :: bs => if b < 256 then some (b,bs) else none
  | [] => none

def expect (v : Nat) : Read Unit := do guard ((← byte) = v)

-- u8 is raw, u32/u64 are minimal unsigned LEB128.
def packed : Nat → Read Nat
  | 0 => failure
  | k+1 => do
    let b ← byte
    if b < 128 then return b
    let n ← packed k
    guard (n ≠ 0)
    return b - 128 + 128*n

def uint (limit : Nat := 0xffffffff) : Read Nat := do
  let n ← packed 10
  guard (n ≤ limit)
  return n

def u64 := uint 0xffffffffffffffff

def idBelow (n : Nat) : Read Nat := do
  let i ← uint
  guard (i < n)
  return i

def tag (count : Nat) : Read Nat := do
  let k ← byte
  guard (k < count)
  return k

def opt (r : Read α) : Read (Option α) := do
  match ← byte with
  | 0 => return none
  | 1 => return some (← r)
  | _ => failure

def many (n : Nat) (r : Read α) : Read (List α) :=
  (List.range n).mapM fun _ => r

def vec (limit : Nat) (r : Read α) : Read (List α) := do many (← uint limit) r

def zeros (n : Nat) : Read Unit := do
  let _ ← many n (expect 0)

def text : Read (List Nat) := do
  let cs ← vec 128 byte
  guard (!cs.isEmpty && cs.all (fun c => 32 ≤ c && c < 127))
  return cs

-- Structural indexing also keeps the shared reader constructive.
def itemAt : List α → Nat → Option α
  | [],_ => none
  | a::_,0 => some a
  | _::xs,n+1 => itemAt xs n

def index (xs : List α) : Read α := do
  let some x := itemAt xs (← uint) | failure
  return x

def bounds : Read Bounds := do
  match ← byte with
  | 0 => return .checked
  | 1 => return .proved
  | 2 => return .indexMax (← u64)
  | _ => failure

-- Absolute half-open offsets. A bounded reader's suffix ends at its
-- frame end, even when there are more frames in the enclosing envelope.
def position (stop : Nat) : Read Nat := do return stop - (← get).length

inductive Role where
  | ownership | bounds | arithmetic
  deriving DecidableEq, Repr

structure Span where
  first : Nat
  stop : Nat
  role : Role
  deriving DecidableEq, Repr

def spanned (stop : Nat) (role : Role) (read : Read α) : Read (α × Span) := do
  let first ← position stop
  let a ← read
  return (a,⟨first,← position stop,role⟩)

def framed (size limit : Nat) (read : Nat → Nat → Read α) : Read α := do
  let len ← uint limit
  let bytes ← get
  guard (len ≤ bytes.length)
  let first := size - bytes.length
  let some (f,[]) := (read first (first+len)).run (bytes.take len) | failure
  set (bytes.drop len)
  return f

def readExact (limit : Nat) (reader : Read α) (bytes : List Nat) : Option α := do
  guard (bytes.length ≤ limit)
  let (p,[]) ← reader.run bytes | none
  return p

def exactRead (reader : Read α) := readExact 65536 reader

end Oath.BIR.Wire
