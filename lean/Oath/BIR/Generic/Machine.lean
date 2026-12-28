import Oath.BIR.Generic.Packets
import Oath.BIR.Wire

/- One flat fetch space for the linked definitions. Slot and register
   addresses remain distinct. The same instruction can run at different
   stack depths, with different loans and after different external events. -/
namespace Oath.BIR.Generic

-- Lean's sparse matcher and unbounded Nat.bitwise both pull in
-- WellFounded.fixF. Use ordinary cases and finite-width recursion.
set_option backward.match.sparseCases false

structure Integer where
  bits : Nat
  signed : Bool
  deriving DecidableEq

def Integer.modulus (t : Integer) : Nat := 2^t.bits

def Integer.value (t : Integer) (a : Nat) : Int :=
  if t.signed && a ≥ t.modulus / 2 then (a : Int) - t.modulus else a

def Integer.encode (t : Integer) (x : Int) := (x % (t.modulus : Int)).toNat

def Integer.fits (t : Integer) (x : Int) : Bool :=
  let n : Int := t.modulus
  if t.signed then decide (-(n/2) ≤ x ∧ x < n/2) else decide (0 ≤ x ∧ x < n)

inductive Arithmetic where
  | add | sub | mul | div | rem | neg | shl | shr
  deriving DecidableEq

def Arithmetic.tags : Arithmetic → Nat × Nat
  | .add => (0,27) | .sub => (1,28) | .mul => (2,29)
  | .div => (3,30) | .rem => (4,31) | .neg => (0,9)
  | .shl => (12,32) | .shr => (13,33)

-- A borrowed fixed array carries a static extent just like a local
-- array, but only the local permits StorePlace. A slice derives its
-- live length from its contents. A loan must resolve its own ticket.
inductive Storage where
  | owned (size : Nat)
  | slice (extent : Option Nat)
  | loan (extent : Option Nat := none)
  deriving DecidableEq

structure Shape where
  width : Nat
  storage : Storage
  deriving DecidableEq

inductive Check where
  | arithmetic (dst : Nat) (type : Integer) (op : Arithmetic) (x y : Nat)
  | load (dst slot idx : Nat) (shape : Shape)
  | store (slot idx src : Nat) (shape : Shape)
  | bufGet (dst slot idx width : Nat) (inout : Bool := false)
  | bufSet (slot idx src width : Nat) (inout : Bool := false)
  | bufPop (dst slot width : Nat)
  | strByte (dst src idx : Nat)
  deriving DecidableEq

def Check.tags : Check → Nat × Nat
  | .arithmetic _ _ op .. => op.tags
  | .load .. | .store .. | .bufGet .. | .bufSet .. | .bufPop .. | .strByte .. => (0,1)

def Check.roles : Check → List Wire.Role
  | .arithmetic .. => [.arithmetic]
  | .load .. => [.ownership,.bounds]
  | .store .. | .bufGet .. | .bufSet .. | .bufPop .. | .strByte .. => [.bounds]

-- Every field selection carries the layout of its parent. A record
-- with the same arity as a tuple or a different record is distinct.
inductive Form where
  | tuple
  | record (decl : Nat)
  | variant (decl tag : Nat)
  deriving DecidableEq

abbrev FieldPath := List (Form × Nat)

def Form.pack : Form → List Datum → Datum
  | .tuple => .tuple
  | .record id => .record id
  | .variant id k => .variant id k

def Form.unpack (f : Form) : Datum → Option (List Datum)
  | .tuple xs => if f = .tuple then some xs else none
  | .record id xs => if f = .record id then some xs else none
  | .variant id k xs => if f = .variant id k then some xs else none
  | .word _ | .lanes .. | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .loan _ | .text _ | .fixed _ | .other _ => none

def Datum.readPath (v : Datum) : FieldPath → Option Datum
  | [] => some v
  | (f,i)::path => do
    let fields ← f.unpack v
    let child ← Wire.itemAt fields i
    child.readPath path

def Datum.writePath (v value : Datum) : FieldPath → Option Datum
  | [] => some value
  | (f,i)::path => do
    let fields ← f.unpack v
    let child ← Wire.itemAt fields i
    return f.pack (fields.set i (← child.writePath value path))

def gather (s : State) (args : List Nat) := args.mapM (fun r => s.frame.get (.reg r))

def projectField (s : State) (src : Loc) (path : FieldPath) : Option Datum := do
  (← s.frame.get src).readPath path

def updateField (s : State) (slot src : Nat) (path : FieldPath) : Option Datum := do
  (← s.frame.get (.slot slot)).writePath (← s.frame.get (.reg src)) path

def validText (xs : List Nat) := decide (xs.length < 2^64) && xs.all (· < 256)

def text (s : State) (src : Nat) : Option (List Nat) := do
  match ← s.frame.get (.reg src) with
  | .text xs => guard (validText xs); return xs
  | .word _ | .lanes .. | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .loan _ | .fixed _ | .other _
  | .variant .. | .tuple .. | .record .. => none

def sameText (s : State) (x y : Nat) : Option Nat := do
  let a ← text s x
  let b ← text s y
  return (decide (a = b)).toNat

def sliceWord (xs : List Nat) (i : Nat) := (Wire.itemAt xs i).getD 0

-- Keep sharing in the constant pool. Rows refer to previously computed
-- values by pool index; repeated references never expand a tree of copies.
inductive InitNode where
  | word (n : Nat)
  | text (bytes : List Nat)
  | make (form : Form) (children : List Nat)
  | array (width : Option Nat) (children : List Nat)
  deriving DecidableEq

structure Initializer where
  root : Nat
  rows : List (Nat × InitNode)
  deriving DecidableEq

@[simp] def Datum.asWord : Datum → Option Nat
  | .word n => some n
  | .lanes .. | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .loan _ | .text _ | .fixed _ | .other _
  | .variant .. | .tuple .. | .record .. => none

-- Fixed arrays of words use the same representation as MakeArrayRepeat.
-- Other fixed arrays keep every element but have no scalar access rule.
def arrayData (width : Option Nat) (xs : List Datum) : Option Datum := do
  match width with
  | none => return .fixed xs
  | some w =>
    let raw ← xs.mapM Datum.asWord
    guard (raw.all (· < 2^w))
    return .owned w raw.length (sliceWord raw)

def arrayArgs (s : State) (width : Option Nat) (args : List Nat) : Option Datum :=
  (gather s args).bind (arrayData width)

def InitNode.eval (prior : List (Nat × Datum)) : InitNode → Option Datum
  | .word v => some (.word v)
  | .text xs => some (.text xs)
  | .make form ids => form.pack <$> ids.mapM (fun i => prior.lookup i)
  | .array width ids => (ids.mapM (fun i => prior.lookup i)).bind (arrayData width)

def Initializer.eval (c : Initializer) : Option Datum := do
  let values ← c.rows.foldlM (fun acc (i,row) => do
    return (i,← row.eval acc) :: acc) []
  values.lookup c.root

-- The linker checks the nominal types and conventions. These are the
-- remaining run-time checks on the actual values, including values that
-- came from an arbitrary external reply.
inductive Input where
  | leaf (type : Leaf)
  | fields (form : Form) (types : List Leaf)
  | slice (width : Nat) (extent : Option Nat)
  deriving DecidableEq

structure Binding where
  src : Loc
  path : FieldPath
  slot : Nat
  type : Input
  deriving DecidableEq

-- Like the interpreter's Bits, a scalar word keeps the entire encoding.
-- The linked instruction carries the format, including on a slot move.
inductive FP.Op where
  | move (f : FP) (src : Loc) (take : Bool)
  | bitcast (f : FP) (x : Nat)
  | neg (f : FP) (x : Nat)
  | binary (f : FP) (tag x y : Nat)
  | math (f : FP) (tag x : Nat)
  | fromInt (f : FP) (t : Integer) (x : Nat)
  | toInt (f : FP) (t : Integer) (x : Nat)
  | convert (src dst : FP) (x : Nat)
  deriving DecidableEq

def FP.Op.kill : FP.Op → Option Loc
  | .move _ src true => some src
  | _ => none

def FP.Op.width : FP.Op → Nat
  | .move f .. | .bitcast f _ | .neg f _ | .math f .. | .fromInt f .. | .convert _ f _ => f.width
  | .binary f tag .. => if 21 ≤ tag then 1 else f.width
  | .toInt _ t _ => t.bits

structure Simd where
  format : FP
  count : Nat
  deriving DecidableEq

inductive Simd.Op where
  | move (src : Loc) (take : Bool)
  | fromArray (src : Nat)
  | splat (x : Nat)
  | binary (tag x y : Nat)
  | select (mask yes no : Nat)
  | reduceAdd (x : Nat)
  deriving DecidableEq

def Simd.Op.kill : Simd.Op → Option Loc
  | .move src true => some src
  | _ => none

-- Only an owner can replace the backing store. A loan grants access to
-- a fixed region and cannot be widened by a resize.
inductive Resize where
  | filled (dst count elem width : Nat)
  | push (slot elem width : Nat)
  | truncate (slot len width : Nat)
  deriving DecidableEq

inductive Action where
  | guard (check : Check) (mode : Bounds)
  | borrow (dst slot idx : Nat) (type : BorrowType)
  | literal (dst value : Nat)
  | baked (dst : Nat) (value : Initializer)
  | pureOpaque (dst : Nat) (width : Nat := 0)
  | enumTag (dst width decl src : Nat)
  | make (dst : Nat) (form : Form) (args : List Nat)
  | array (dst : Nat) (width : Option Nat) (args : List Nat)
  | extract (dst : Nat) (src : Loc) (path : FieldPath)
  | update (slot src : Nat) (path : FieldPath) (take : Bool)
  | variantRead (dst decl : Nat) (src : Loc) (tag field : Nat) (bytes : List Nat)
  | pureStore (slot : Nat)
  | drop (slot : Nat)
  | complement (dst width src : Nat)
  | negWrap (dst : Nat) (type : Integer) (src : Nat)
  | empty (dst : Nat) (type : BufferType)
  | resize (op : Resize)
  | bufField (dst slot : Nat) (type : BufferType) (inout : Bool := false)
  | bufLen (dst slot : Nat) (type : BufferType) (inout : Bool := false)
  | copy (dst src : Loc) (take : Bool)
  | fp (dst : Loc) (op : FP.Op)
  | simd (dst : Loc) (type : Simd) (op : Simd.Op) (bytes : List Nat)
  | cast (dst : Nat) (fromTy toTy : Integer) (src : Nat)
  | binary (dst : Nat) (type : Integer) (tag x y : Nat)
  | fill (dst size src width : Nat)
  | length (dst slot : Nat) (shape : Option Shape := none)
  | strConst (dst : Nat) (bytes : List Nat)
  | strLen (dst src : Nat)
  | strEq (dst x y : Nat)
  | direct (dst width callee : Nat) (args : List Binding) (bytes : List Nat)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | switch (discr : Nat) (cases : List (Nat × Nat)) (fallback : Nat)
  | ret (reg : Nat)
  | trap (kind : Nat)
  | interrupt
  | effect (bytes : List Nat)
  deriving DecidableEq

structure Instruction where
  action : Action
  origin : Origin := none
  frame : Nat := 0
  first : Nat := 0
  stop : Nat := 0
  fields : List Wire.Span := []
  deriving DecidableEq

abbrev Code := List (Site × Instruction)

def fetch (p : Code) (k : Site) := p.lookup k

-- A failed requirement reached through a call is attributed to the
-- suspended call instruction. Other failures keep the faulting origin.
def blame (p : Code) (s : State) (kind : Nat) (o : Origin) : Nat × Origin :=
  if kind = 4 then
    match s.saved with
    | caller::_ =>
      let k : Site := ⟨caller.id,caller.frame.block,caller.frame.pc⟩
      (caller.id,(fetch p k).bind Instruction.origin)
    | [] => (s.id,o)
  else (s.id,o)

-- Only a failed requirement at the entry terminator denies admission.
-- Keep the physical stopping state even when the caller owns the trap.
def terminalExit (p : Code) (mode : Mode) (s : State) (kind : Nat) (o : Origin) : Exit :=
  if kind = 4 then
    if s.saved.isEmpty then
      if mode = .contract then .denied else .trap kind o
    else
      let site := blame p s kind o
      .trap kind site.2 (some site.1)
  else .trap kind o

def word (s : State) (r : Nat) : Option Nat := (s.frame.get (.reg r)).bind Datum.asWord

def operand (s : State) (width r : Nat) : Option Nat := do
  let a ← word s r
  guard (a < 2^width)
  return a

def FP.binaryTag (tag : Nat) := decide ((16 ≤ tag ∧ tag ≤ 19) ∨ (21 ≤ tag ∧ tag ≤ 26))

def FP.Op.eval (s : State) : FP.Op → Option Nat
  | .move f src _ => do
    let a ← (s.frame.get src).bind Datum.asWord
    guard (a < 2^f.width)
    return a
  | .bitcast f x => operand s f.width x
  | .neg f x => f.negate <$> operand s f.width x
  | .binary f tag x y => do
    guard (FP.binaryTag tag)
    return f.binary tag (← operand s f.width x) (← operand s f.width y)
  | .math f tag x => do
    guard (tag < 5)
    return f.math tag (← operand s f.width x)
  | .fromInt f t x => do return f.fromInt (t.value (← operand s t.bits x))
  | .toInt f t x => do return f.toInt t.bits t.signed (← operand s f.width x)
  | .convert src dst x => do
    guard (src ≠ dst)
    return src.convert dst (← operand s src.width x)

namespace Simd

def valid (t : Simd) (op : Op) : Bool :=
  decide (0 < t.count ∧ t.count ≤ 64) &&
    match op with
    | .binary tag .. => FP.binaryTag tag
    | _ => true

-- An open reply may have replaced any register or slot. Check the
-- format, exact length and every lane, including unselected lanes.
def read (t : Simd) (s : State) (src : Loc) : Option (List Nat) := do
  let .lanes f xs ← s.frame.get src | none
  guard (f = t.format ∧ xs.length = t.count)
  guard (xs.all (· < 2^f.width))
  return xs

-- A fixed array produced by MakeTuple is an owned sequence. The
-- type-changing Copy reads its live cells in increasing index order.
def arrayWords (t : Simd) (s : State) (src : Nat) : Option (List Nat) := do
  let .owned w n a ← s.frame.get (.reg src) | none
  guard (w = t.format.width ∧ n = t.count)
  let xs := (List.range n).map a
  guard (xs.all (· < 2^w))
  return xs

def mask (xs : List Nat) : Datum := .owned 1 xs.length (sliceWord xs)

-- Fixed arrays can be local or borrowed. In either representation
-- validate the entire mask before selecting even the first lane.
def maskWords (n : Nat) : Datum → Option (List Nat)
  | .owned 1 size read => if size = n then some ((List.range n).map read) else none
  | .slice 1 words => if words.length = n then some words else none
  | _ => none

def readMask (n : Nat) (s : State) (r : Nat) : Option (List Nat) := do
  let xs ← maskWords n (← s.frame.get (.reg r))
  guard (xs.all (· < 2))
  return xs

def select (bits xs ys : List Nat) : List Nat :=
  bits.zipWith (fun b pair => if b = 1 then pair.1 else pair.2) (xs.zip ys)

-- Blood starts with lane zero, without performing an addition on it.
-- A singleton retains even a signaling NaN. Each later step rounds once.
def reduceAdd (f : FP) : List Nat → Option Nat
  | [] => none
  | a::rest => some (rest.foldl (f.binary 16) a)

def eval (t : Simd) (s : State) (op : Op) : Option Datum := do
  guard (t.valid op)
  let f := t.format
  match op with
  | .move src _ => return .lanes f (← t.read s src)
  | .fromArray x => return .lanes f (← t.arrayWords s x)
  | .splat x => return .lanes f (List.replicate t.count (← operand s f.width x))
  | .binary tag x y =>
    let xs ← t.read s (.reg x)
    let ys ← t.read s (.reg y)
    let zs := xs.zipWith (f.binary tag) ys
    return if 21 ≤ tag then mask zs else .lanes f zs
  | .select m x y =>
    let bits ← readMask t.count s m
    let xs ← t.read s (.reg x)
    let ys ← t.read s (.reg y)
    return .lanes f (select bits xs ys)
  | .reduceAdd x => return .word (← reduceAdd f (← t.read s (.reg x)))

end Simd

def write (s : State) (d v : Nat) := s.write (.reg d) (.word v)

def release (s : State) (slot : Nat) : State :=
  {s with frame := ⟨s.frame.block,s.frame.pc+1,
    fun x => if x = .slot slot then none else s.frame.get x⟩}

/- A failed checked division can have either trap. In particular signed
   minimum with -1 is invalid for remainder too. Truncation toward zero is
   shared by the two operations. Trap numbers are BirTrapKind wire tags. -/
def calculate (t : Integer) (op : Arithmetic) (a b : Nat) : Except Nat Nat :=
  let x := t.value a
  let y := t.value b
  let checked := fun z => if t.fits z then Except.ok (t.encode z) else .error 0
  match op with
  | .add => checked (x+y)
  | .sub => checked (x-y)
  | .mul => checked (x*y)
  | .neg => checked (-x)
  | .div | .rem =>
    if b = 0 then .error 1
    else if t.signed = true ∧ a = t.modulus/2 ∧ b = t.modulus-1 then .error 0
    else .ok (t.encode (if op = .div then x.tdiv y else x.tmod y))
  | .shl => if b < t.bits then .ok ((a <<< b) % t.modulus) else .error 2
  | .shr => if b < t.bits then .ok (t.encode (x / (2^b))) else .error 2

def plain (t : Integer) (tag a b : Nat) : Option Nat := do
  guard (a < t.modulus ∧ b < t.modulus)
  let x := t.value a
  let y := t.value b
  match tag with
  | 5 => some (t.encode (x+y))
  | 6 => some (t.encode (x-y))
  | 7 => some (t.encode (x*y))
  | 9 => some (bits (· && ·) t.bits a b)
  | 10 => some (bits (· || ·) t.bits a b)
  | 11 => some (bits (· != ·) t.bits a b)
  | 21 => some (decide (x = y)).toNat
  | 22 => some (decide (x ≠ y)).toNat
  | 23 => some (decide (x < y)).toNat
  | 24 => some (decide (x ≤ y)).toNat
  | 25 => some (decide (x > y)).toNat
  | 26 => some (decide (x ≥ y)).toNat
  | 34 => some ((a <<< (b % t.bits)) % t.modulus)
  | 35 => some (t.encode (x / (2^(b % t.bits))))
  | _ => none

structure View where
  size : Nat
  read : Nat → Nat
  store : Option (Nat → Nat → State × Memory) := none

-- Even a duplicated ticket is usable only at its granted binding.
def Memory.region (m : Memory) (ticket slot : Nat) (kind : LoanKind) : Option Region := do
  guard (ticket < m.loans.next)
  let r ← m.loans.rights.live ticket
  guard (r.size < 2^64 ∧ r.slot = slot ∧ r.kind = kind)
  return r

def advance (s : State) : State := {s with frame := {s.frame with pc := s.frame.pc+1}}

def view (s : State) (m : Memory) (slot : Nat) (shape : Option Shape) : Option View := do
  match ← s.frame.get (.slot slot) with
  | .owned w n a =>
    guard (shape = some ⟨w,.owned n⟩ ∧ n < 2^64)
    return ⟨n,a,some fun i v => (s.write (.slot slot) (.owned w n (storeByte a i v)),m)⟩
  | .slice w xs =>
    guard ((shape = some ⟨w,.slice none⟩ ∨ shape = some ⟨w,.slice (some xs.length)⟩) ∧
      xs.length < 2^64)
    return ⟨xs.length,sliceWord xs,none⟩
  | .loan t =>
    let r ← m.region t slot .sequence
    guard (shape = some ⟨r.width,.loan none⟩ ∨ shape = some ⟨r.width,.loan (some r.size)⟩)
    return ⟨r.size,fun i => m.heap (r.base+i),some fun i v =>
      (advance s,m.write r i v)⟩
  | .buffer .. | .bufferRef .. | .text .. | .fixed .. | .word _ | .lanes .. | .variant .. | .record .. | .tuple .. | .other _ => failure

-- An owned buffer is a value at a particular frame location. Only an
-- inout operand names shared storage, by a live, width-checked ticket.
-- Re-resolve the location on every access, including length and borrow.
structure BufferView where
  size : Nat
  read : Nat → Datum
  put : Nat → Nat → State × Memory

def putWord (a : Nat → Datum) (i v : Nat) := fun j => if j = i then .word v else a j

-- A pop updates the owner and returns the removed element at one pc.
def popState (s : State) (slot d width n : Nat) (a : Nat → Datum) (v : Nat) : State :=
  let t := s.write (.slot slot) (.buffer (.word width) (n-1) a)
  {t with frame := {t.frame with get := (write t d v).frame.get}}

def owner (s : State) (slot width : Nat) : Option (Nat × (Nat → Datum)) := do
  let some (.buffer (.word w) n a) := s.frame.get (.slot slot) | none
  guard (w = width ∧ n < 2^64)
  return (n,a)

-- Clear is BufTruncate with a zero length register in v31. Truncation
-- cannot grow a buffer. Inaccessible cells never witness a later read.
def Resize.eval (s : State) : Resize → Option (Loc × Datum)
  | .filled d count src w => do
    let n ← operand s 64 count
    let v ← operand s w src
    return (.reg d,.buffer (.word w) n (fun _ => .word v))
  | .push slot src w => do
    let (n,a) ← owner s slot w
    let v ← operand s w src
    guard (n+1 < 2^64)
    return (.slot slot,.buffer (.word w) (n+1) (putWord a n v))
  | .truncate slot len w => do
    let (n,a) ← owner s slot w
    let k ← operand s 64 len
    return (.slot slot,.buffer (.word w) (min n k) a)

def bufferView (s : State) (m : Memory) (slot : Nat) (ty : BufferType) (inout : Bool) :
    Option BufferView := do
  match ← s.frame.get (.slot slot) with
  | .buffer kind n a =>
    guard (inout = false ∧ ty = kind ∧ n < 2^64)
    return ⟨n,a,fun i v => (s.write (.slot slot) (.buffer kind n (putWord a i v)),m)⟩
  | .loan t =>
    let r ← m.region t slot .buffer
    guard (inout = true ∧ ty = .word r.width)
    return ⟨r.size,fun i => .word (m.heap (r.base+i)),fun i v => (advance s,m.write r i v)⟩
  | .word _ | .lanes .. | .owned .. | .slice .. | .text .. | .fixed .. | .bufferRef ..
  | .variant .. | .tuple .. | .record .. | .other _ => none

def initializer (s : State) (width size x : Nat) : Option Nat := do
  guard (size < 2^64)
  operand s width x

-- Never inspect a cell outside the live extent.
def readAt (s : State) (m : Memory) (d width : Nat) (a : View) (i : Nat) :
    Option (Except Nat (State × Memory)) := do
  if i < a.size then
    let v := a.read i
    guard (v < 2^width)
    return .ok (write s d v,m)
  return .error 3

/- Resolve the guard independently of the annotation. Invalid operands
   cannot establish a precondition. A malformed array access stops. -/
def Check.eval (c : Check) (s : State) (m : Memory) :
    Option (Except Nat (State × Memory)) := do
  match c with
  | .arithmetic d t op x y =>
    let a ← word s x
    let b ← word s y
    guard (a < t.modulus ∧ b < t.modulus)
    return (calculate t op a b).map fun v => (write s d v,m)
  | .load d slot ix shape =>
    let a ← view s m slot (some shape)
    let i ← operand s 64 ix
    readAt s m d shape.width a i
  | .store slot ix src shape =>
    let a ← view s m slot (some shape)
    let put ← a.store
    let i ← operand s 64 ix
    let v ← operand s shape.width src
    return if i < a.size then .ok (put i v) else .error 3
  | .bufGet d slot ix width shared =>
    let a ← bufferView s m slot (.word width) shared
    let i ← operand s 64 ix
    if i < a.size then
      match a.read i with
      | .word v =>
        guard (v < 2^width)
        return .ok (write s d v,m)
      | .lanes .. | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .text .. | .fixed .. | .loan _
      | .variant .. | .tuple .. | .record .. | .other _ => none
    else return .error 3
  | .bufSet slot ix src width shared =>
    let a ← bufferView s m slot (.word width) shared
    let i ← operand s 64 ix
    let v ← operand s width src
    return if i < a.size then .ok (a.put i v) else .error 3
  | .bufPop d slot width =>
    let (n,a) ← owner s slot width
    if n = 0 then return .error 3
    match a (n-1) with
    | .word v =>
      guard (v < 2^width)
      return .ok (popState s slot d width n a v,m)
    | .lanes .. | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .text .. | .fixed .. | .loan _
    | .variant .. | .tuple .. | .record .. | .other _ => none
  | .strByte d src ix =>
    let xs ← text s src
    let i ← operand s 64 ix
    return if i < xs.length then .ok (write s d (sliceWord xs i),m) else .error 3

def Precondition (c : Check) (s : State) (m : Memory) :=
  ∃ result, c.eval s m = some (.ok result)

-- A string is a sequence of bytes. The index is into the current
-- register value, including when that value was copied from a slot.
theorem strByte_iff (live : text s src = some xs) (index : operand s 64 ix = some i) :
    Precondition (.strByte d src ix) s m ↔ i < xs.length := by
  by_cases ok : i < xs.length <;> simp [Precondition,Check.eval,live,index,ok]

theorem strByte_frame (live : text s src = some xs)
    (index : operand s 64 ix = some i) (ok : i < xs.length) (different : src ≠ d) :
    let t := write s d (sliceWord xs i)
    (Check.strByte d src ix).eval s m = some (.ok (t,m)) ∧
      text t src = some xs := by
  exact ⟨by simp [Check.eval,live,index,ok],by
    simpa [text,write,Stack.write,Frame.write,different] using live⟩

def Check.index (s : State) : Check → Option Nat
  -- The asserted maximum is about a u64, not an arbitrary natural.
  | .load _ _ i _ | .store _ i _ _ => operand s 64 i
  | .arithmetic .. | .bufGet .. | .bufSet .. | .bufPop .. | .strByte .. => none

def Check.rejectsMax : Check → Bool
  | .bufGet .. | .bufSet .. | .bufPop .. | .strByte .. => true
  | .arithmetic .. | .load .. | .store .. => false

def finish (s : State) (m : Memory) (e : Exit) : Packets.Op (.run s) :=
  .tick (.stop s e) m.unwind

def checked (s : State) (m : Memory) (o : Origin) (c : Check) (b : Bounds) :
    Packets.Op (.run s) :=
  if let .indexMax n := b then
    if c.rejectsMax then finish s m .unsupported else
    if (c.index s).any (n < ·) then finish s m (.proofGap o) else resolve
  else resolve
where
  resolve : Packets.Op (.run s) :=
    match c.eval s m with
    | none =>
      match c with
      | .load .. | .store .. | .bufGet .. | .bufSet .. | .bufPop .. | .strByte .. => finish s m .unsupported
      | .arithmetic .. => .request []
    | some (.ok (t,u)) => .tick (.run t) u
    | some (.error k) => finish s m (if b = .proved then .proofGap o else .trap k o)

theorem replacement (h : Precondition c s m) (o : Origin) :
    checked s m o c .proved = checked s m o c .checked := by
  obtain ⟨⟨t,u⟩,ok⟩ := h
  simp only [checked,checked.resolve,ok]

-- Switch and payload operations check the same nominal definition.
def readTag (s : State) (decl src width : Nat) : Option Nat := do
  match ← s.frame.get (.reg src) with
  | .variant id tag _ =>
    guard (id = decl ∧ tag < 2^width)
    return tag
  | .word _ | .lanes .. | .text .. | .fixed .. | .tuple .. | .record .. | .buffer .. | .bufferRef ..
  | .owned .. | .slice .. | .loan _ | .other _ => none

def Leaf.accepts : Leaf → Datum → Bool
  | .word w,.word n => decide (n < 2^w)
  | .text,.text bytes => validText bytes
  | _,_ => false

def BorrowType.accepts : BorrowType → Datum → Bool
  | .record _ id fields,.record decl data =>
    decide (decl = id ∧ data.length = fields.length) && (fields.zip data).all fun (ty,v) => ty.accepts v
  | .text _,.text bytes => validText bytes
  | _,_ => false

def Input.accepts : Input → Datum → Bool
  | .leaf t,v => t.accepts v
  | .fields f ts,v => (f.unpack v).any fun vs =>
    ts.length == vs.length && (ts.zip vs).all fun (ty,x) => ty.accepts x
  | .slice w extent,.slice width xs =>
    w == width && extent.all (· == xs.length) && xs.length < 2^64 && xs.all (· < 2^w)
  | .slice ..,_ => false

-- Every argument reads the *same* caller. No register or temporary is
-- inherited. Reject duplicate destinations even for hand-written Code.
def bindArgs (s : State) : List Binding → Option Values
  | [] => some (fun _ => none)
  | a::rest => do
    let v ← projectField s a.src a.path
    guard (a.type.accepts v)
    let more ← bindArgs s rest
    guard (more (.slot a.slot)).isNone
    return fun x => if x = .slot a.slot then some v else more x

def enter (s : State) (dst callee : Nat) (args : Values) : State :=
  ⟨callee,⟨0,0,args⟩,⟨s.id,s.frame,dst⟩::s.saved⟩

def execute (p : Code) (mode : Mode) (s : State) (m : Memory) (i : Instruction) :
    Packets.Op (.run s) :=
  let go := fun t => Packets.Op.tick (s := s) (.run t) m
  match i.action with
  | .guard c b => checked s m i.origin c b
  -- The compiler's Proved tag is checked against the live object buffer.
  | .borrow d slot ix elem =>
    match bufferView s m slot (.object elem) false, operand s 64 ix with
    | some a, some j =>
      if j < a.size then
        let v := a.read j
        if elem.accepts v then go (s.write (.reg d) v)
        else finish s m .unsupported
      else finish s m (.proofGap i.origin)
    | none,_ | some _,none => finish s m .unsupported
  | .literal d v => go (write s d v)
  | .baked d c =>
    match c.eval with
    | some v => go (s.write (.reg d) v)
    | none => finish s m .unsupported
  | .pureOpaque d width => .assign (.reg d) width
  | .make d f args =>
    match gather s args with
    | some fields => go (s.write (.reg d) (f.pack fields))
    | none => finish s m .unsupported
  | .array d width args =>
    match arrayArgs s width args with
    | some xs => go (s.write (.reg d) xs)
    | none => finish s m .unsupported
  | .extract d src path =>
    match projectField s src path with
    | some v => go (s.write (.reg d) v)
    | none => finish s m .unsupported
  | .update slot src path take =>
    match updateField s slot src path with
    | some v => go (s.write (.slot slot) v (if take then some (.reg src) else none))
    | none => finish s m .unsupported
  | .enumTag d width decl x =>
    match readTag s decl x width with
    | some k => go (write s d k)
    | none => finish s m .unsupported
  | .variantRead d decl src tag field bytes =>
    match projectField s src [(.variant decl tag,field)] with
    | some v => go (s.write (.reg d) v)
    | none => .request bytes
  | .pureStore slot => .assign (.slot slot) 0
  | .drop slot => go (release s slot)
  | .complement d width x =>
    match operand s width x with
    | some a => go (write s d (2^width - 1 - a))
    | none => .request []
  | .negWrap d t x =>
    match operand s t.bits x with
    | some a => go (write s d (t.encode (-t.value a)))
    | none => .request []
  | .empty d ty => go (s.write (.reg d) (.buffer ty 0 (fun _ => .other [])))
  | .resize op =>
    match op.eval s with
    | some (dst,v) => go (s.write dst v)
    | none => finish s m .unsupported
  | .bufField d slot ty shared =>
    match bufferView s m slot ty shared with
    | some _ => go (s.write (.reg d) (.bufferRef slot ty))
    | none => finish s m .unsupported
  | .bufLen d slot ty shared =>
    match bufferView s m slot ty shared with
    | some a => go (write s d a.size)
    | none => finish s m .unsupported
  | .copy d x take =>
    match s.frame.get x with
    | some v => go (s.write d v (if take then some x else none))
    | none => finish s m .unsupported
  | .fp d op =>
    match op.eval s with
    | some v => go (s.write d (.word v) op.kill)
    | none => finish s m .unsupported
  | .simd d ty op bytes =>
    match ty.eval s op with
    | some v => go (s.write d v op.kill)
    | none => .request bytes
  | .cast d src dst x =>
    match operand s src.bits x with
    | some a => go (write s d (dst.encode (src.value a)))
    | none => .request []
  | .binary d t tag x y =>
    match (do plain t tag (← word s x) (← word s y)) with
    | some v => go (write s d v)
    | none => .request []
  | .fill d n x width =>
    match initializer s width n x with
    | some v => go (s.write (.reg d) (.owned width n (fun _ => v)))
    | none => finish s m .unsupported
  | .length d slot shape =>
    match view s m slot shape with
    | some a => go (write s d a.size)
    | none => finish s m .unsupported
  | .strConst d xs => go (s.write (.reg d) (.text xs))
  | .strLen d src =>
    match text s src with
    | some xs => go (write s d xs.length)
    | none => finish s m .unsupported
  | .strEq d x y =>
    match sameText s x y with
    | some b => go (write s d b)
    | none => finish s m .unsupported
  | .jump j => go (s.goto j)
  | .branch c y n =>
    match word s c with
    | some v => if v = 1 then go (s.goto y) else if v = 0 then go (s.goto n) else finish s m .unsupported
    | none => finish s m .unsupported
  | .switch x cases fallback =>
    match word s x with
    | some a => go (s.goto ((cases.lookup a).getD fallback))
    | none => finish s m .unsupported
  | .ret r =>
    match s.frame.get (.reg r), s.saved with
    | some v, [] => finish s m (.returned v)
    | some v, caller::rest => .tick (.run (caller.resume rest v)) m.leave
    | none, _ => finish s m .unsupported
  | .trap k => finish s m (terminalExit p mode s k i.origin)
  | .interrupt => .interrupt i.origin
  | .direct d _ g bindings bytes =>
    match bindArgs s bindings with
    | some args => .tick (.run (enter s d g args)) m.enter
    | none => .request bytes
  | .effect bytes => .request bytes

theorem strLen_frame (live : text s src = some xs) (different : src ≠ d) :
    execute p mode s m {action := .strLen d src} = .tick (.run (write s d xs.length)) m ∧
    text (write s d xs.length) src = some xs := by
  exact ⟨by simp [execute,live],by
    simpa [text,write,Stack.write,Frame.write,different] using live⟩

def dispatch (p : Code) : (i : Config) → Packets.machine.Op i
  | (.stop ..,_) => Packets.Op.done
  | (.run s,w) =>
    match fetch p (point s) with
    | some i => execute p w.mode s w.memory i
    | none => finish s w.memory .unsupported

theorem borrow_frame (hit : fetch p (point s) = some inst) (op : inst.action = .borrow d slot ix elem)
    (w : World) (live : s.frame.get (.slot slot) = some (.buffer (.object elem) n a))
    (size : n < 2^64) (index : operand s 64 ix = some i)
    (typed : i < n → elem.accepts (a i)) :
    (i < n → ∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run (s.write (.reg d) (a i)),w)) ∧
    (n ≤ i → execute p w.mode s w.memory inst = finish s w.memory (.proofGap inst.origin)) ∧
    ∀ v, (s.write (.reg d) v).saved = s.saved ∧
      ∀ y, y ≠ .reg d → (s.write (.reg d) v).frame.get y = s.frame.get y := by
  refine ⟨?_,?_,fun v => ⟨rfl,fun y ne => (assign_frame s _ y v ne).1⟩⟩
  · intro ok j
    have h : dispatch p (.run s,w) =
        Packets.Op.tick (.run (s.write (.reg d) (a i))) w.memory := by
      simp [dispatch,hit,execute,op,bufferView,live,guard,size,index,ok,typed ok]; rfl
    unfold Step
    rw [h]
    exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩
  · intro bad
    simp [execute,op,bufferView,live,guard,size,index,Nat.not_lt.mpr bad]

theorem pure_register (hit : fetch p (point s) = some i) (op : i.action = .pureOpaque dst width)
    (w : World) (v : Datum) :
    Step (dispatch p) (.run s,w) (.run (s.write (.reg dst) (Packets.result width v)),w) := by
  apply assign_step
  simp only [dispatch,hit,execute,op]
  rfl

theorem pure_slot (hit : fetch p (point s) = some i) (op : i.action = .pureStore slot)
    (w : World) (v : Datum) :
    Step (dispatch p) (.run s,w) (.run (s.write (.slot slot) v),w) := by
  apply assign_step (width := 0) (v := v)
  simp only [dispatch,hit,execute,op]
  rfl

-- Release removes the binding itself, including access to any ticket.
theorem drop_frame (hit : fetch p (point s) = some i) (op : i.action = .drop slot) (w : World) :
    let t := release s slot
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run t,w)) ∧
      t.frame.get (.slot slot) = none ∧ (∀ shape, view t w.memory slot shape = none) ∧
      (∀ ty shared, bufferView t w.memory slot ty shared = none) ∧ t.saved = s.saved ∧
      ∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro t
  have gone : t.frame.get (.slot slot) = none := by simp [t,release]
  refine ⟨?_,gone,fun _ => by simp [view,gone],fun _ _ => by simp [bufferView,gone],
    rfl,fun x ne => by simp [t,release,ne]⟩
  intro j
  have h : dispatch p (.run s,w) = Packets.Op.tick (.run t) w.memory := by
    simp only [dispatch,hit,execute,op]; rfl
  unfold Step
  rw [h]
  exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩

-- Returning from a read-only invocation resumes exactly the saved
-- caller. For any well-typed result, the summary admits that same step;
-- it can never use a fact about the particular result the helper chose.
theorem call_frame (hit : fetch p (point s) = some i) (op : i.action = .pureOpaque dst width)
    (w : World) (v : Datum) (typed : Packets.result width v = v) :
    let caller := Saved.mk s.id s.frame dst
    let t := caller.resume s.saved v
    Step (dispatch p) (.run s,w) (.run t,{w with memory := w.memory.enter.leave}) ∧
      t.saved = s.saved ∧ ∀ x, x ≠ .reg dst → t.frame.get x = s.frame.get x := by
  intro caller t
  have h := pure_register hit op w v
  rw [typed] at h
  exact ⟨h,rfl,fun x ne => (assign_frame s _ x v ne).1⟩

theorem opaque_step (hit : fetch p (point s) = some i) (effect : i.action = .effect bytes)
    (w : World) (r : Reply) :
    Step (dispatch p) (.run s,w)
      ((r.resolve w.memory).1.next s,⟨r.update w.memory,.interaction (point s) bytes r.events::w.history,w.mode⟩) := by
  apply request_step
  simp only [dispatch,hit,execute,effect]
  rfl

end Oath.BIR.Generic
