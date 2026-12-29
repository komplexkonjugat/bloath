import Oath.Wasm.Heap.Bytes

/- Trace the entry through known control transfers. Values of dynamic
   inputs, lengths, indices and heap addresses are never needed by this
   pass. A branch on a nonconstant or a cycle outside the trace bound
   declines emission. The only possible sources of str are literals,
   so equality compares their entire byte strings at translation time. -/
namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR (Loc Bounds)
open Oath.BIR.Generic (Action Check validText)
set_option backward.match.sparseCases false

inductive Command where
  | next (body : Seq)
  | test (cond body : Seq)
  | service (args : Seq) (op : Nat) (after : Seq)
  | ret (body : Seq)

structure Line where
  cmd : Command
  after : Option Map
  jump : Option Nat := none

def line (d : Map) (s : Seq := []) : Line := ⟨.next s,some d,none⟩
def call (d : Map) (args : Seq) (op : Nat) (body : Seq) : Line :=
  ⟨.service args op body,some d,none⟩

def Map.num (d : Map) (i : Nat) : Option Atom := do
  let .num a ← d.get (.reg i) | none
  return a
def Map.lit (d : Map) (i : Nat) : Option Nat := do
  let .lit a ← d.num i | none
  return a
def Map.vec (d : Map) (i : Nat) : Option Vec := do
  let .vec v ← d.get (.slot i) | none
  return v
def Map.str (d : Map) (i : Nat) : Option (Nat × Bytes) := do
  let .str p xs ← d.get (.reg i) | none
  return (p,xs)

def Map.result (d : Map) (dst : Nat) (v : Atom) : Map := d.put (.reg dst) (.num v)
def Map.replace (d : Map) (slot : Nat) (v : Vec) : Map := (d.erase (.slot slot)).put (.slot slot) (.vec v)

def allocArgs (n : Atom) := (Atom.lit 0).read ++ (Atom.lit 0).read [.i64] ++ n.read [.i64,.i64]
def growArgs (v : Vec) :=
  v.ptr.read ++ v.cap.read [.i64] ++ binary v.len (.lit 1) 0x7c [.i64,.i64]
def freeArgs (v : Vec) := v.ptr.read ++ v.cap.read [.i64] ++ (Atom.lit 0).read [.i64,.i64]

def newLine (d : Map) (dst : Nat) (n : Atom) (body : Seq) :=
  call (d.bump.put (.reg dst) (.vec ⟨.localAt d.top,n,n⟩)) (allocArgs n) 0 (set d.top ++ body)

def pushLine (d : Map) (slot : Nat) (v : Vec) (z : Atom) :=
  let ptr := Atom.localAt d.top
  let len := Atom.localAt (d.top+1)
  call (d.bump.bump.replace slot ⟨ptr,len,len⟩) (growArgs v) 1
    (set d.top ++ saveByte ptr v.len z ++ binary v.len (.lit 1) 0x7c ++ set (d.top+1))

def shorten (d : Map) (slot : Nat) (v : Vec) :=
  d.bump.replace slot {v with len := .localAt d.top}

def transfer (d : Map) (dst x : Loc) (take : Bool) : Option Line := do
  let t ← d.get x
  guard (d.owner ≠ some dst ∧ ((t matches .vec _) → take = true))
  return line ((if take then d.erase x else d).put dst t)

def dropSlot (d : Map) (slot : Nat) : Option Line := do
  match ← d.get (.slot slot) with
  | .vec v => return call (d.erase (.slot slot)).bump (freeArgs v) 2 (set d.top)
  | _ => return line (d.erase (.slot slot))

def guardedLine (mode : Bounds) (test body : Seq) (d : Map) : Option Line :=
  match mode with
  | .checked => some ⟨.test test body,some d,none⟩
  | .proved => some (line d body)
  | .indexMax _ => none

def loadLine (d : Map) (mode : Bounds) (dst : Nat) (ptr len i : Atom) :=
  guardedLine mode (binary i len 0x5a) (loadByte ptr i ++ set d.top)
    (d.bump.result dst (.localAt d.top))

def popLine (d : Map) (mode : Bounds) (dst slot : Nat) (v : Vec) :=
  guardedLine mode (binary (.lit 0) v.len 0x5a)
    (minusOne v.len ++ set d.top ++ loadByte v.ptr (.localAt d.top) ++ set (d.top+1))
    ((shorten d slot v).bump.result dst (.localAt (d.top+1)))

def lowerGuard (d : Map) (mode : Bounds) : Check → Option Line
  | .bufPop dst slot width => do
    guard (width = 8)
    popLine d mode dst slot (← d.vec slot)
  | .bufGet dst slot i width shared => do
    guard (width = 8 ∧ shared = false)
    let b ← d.vec slot
    loadLine d mode dst b.ptr b.len (← d.num i)
  | .bufSet slot i src width shared => do
    guard (width = 8 ∧ shared = false)
    let b ← d.vec slot
    let ix ← d.num i
    guardedLine mode (binary ix b.len 0x5a) (saveByte b.ptr ix (← d.num src)) (d.replace slot b)
  | .strByte dst src ix => do
    guard (d.owner ≠ some (.reg dst))
    let (ptr,xs) ← d.str src
    loadLine d mode dst (.lit ptr) (.lit xs.length) (← d.num ix)
  | _ => none

def lower (d : Map) : Action → Option Line
  | .literal dst z => do
    guard (z < 2^64 ∧ d.owner ≠ some (.reg dst))
    return line (d.result dst (.lit z))
  | .copy dst x take => transfer d dst x take
  | .empty dst ty => do
    guard (ty = .word 8 ∧ d.owner = none)
    return newLine d dst (.lit 0) []
  | .resize (.filled dst count src width) => do
    guard (width = 8 ∧ d.owner = none)
    let n ← d.num count
    let z ← d.num src
    return newLine d dst n (fill (.localAt d.top) z n)
  | .resize (.push slot src width) => do
    guard (width = 8)
    return pushLine d slot (← d.vec slot) (← d.num src)
  | .resize (.truncate slot count width) => do
    guard (width = 8)
    let b ← d.vec slot
    return line (shorten d slot b) (minimum b.len (← d.num count) ++ set d.top)
  | .bufField dst slot ty shared => do
    guard (ty = .word 8 ∧ shared = false)
    let _ ← d.vec slot
    return line (d.erase (.reg dst))
  | .bufLen dst slot ty shared => do
    guard (ty = .word 8 ∧ shared = false)
    return line (d.result dst (← d.vec slot).len)
  | .guard check mode => lowerGuard d mode check
  | .drop slot => dropSlot d slot
  | .strConst dst xs => do
    guard (validText xs ∧ d.base+xs.length ≤ heapStart ∧ d.owner ≠ some (.reg dst))
    return line ((d.extend xs.length).put (.reg dst) (.str d.base xs)) (install d.base xs)
  | .strLen dst src => do
    guard (d.owner ≠ some (.reg dst))
    return line (d.result dst (.lit (← d.str src).2.length))
  | .strEq dst x y => do
    guard (d.owner ≠ some (.reg dst))
    let (_,a) ← d.str x
    let (_,b) ← d.str y
    return line (d.result dst (.lit (decide (a = b)).toNat))
  | .cast dst a b x => do
    guard (a = ⟨8,false⟩ ∧ b = ⟨64,false⟩)
    guard (d.owner ≠ some (.reg dst))
    return line (d.result dst (← d.num x))
  | .binary dst t tag x y => do
    guard (t.bits ≤ 64 ∧ d.owner ≠ some (.reg dst))
    let a ← d.lit x
    let b ← d.lit y
    let z ← BIR.Generic.plain t tag a b
    guard (z < 2^64)
    return line (d.result dst (.lit z))
  | .branch cond yes no => do
    let n ← d.lit cond
    guard (n = 0 ∨ n = 1)
    return ⟨.next [],some d,some (if n = 1 then yes else no)⟩
  | .jump j => some ⟨.next [],some d,some j⟩
  | .ret r => do
    guard (d.owner = none)
    return ⟨.ret (← d.num r).read,none,none⟩
  | _ => none

end Oath.Wasm.Structural.Heap
