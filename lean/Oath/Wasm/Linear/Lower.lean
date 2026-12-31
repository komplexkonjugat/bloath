import Oath.Wasm.Linear.Program

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc Bounds Origin)
open Oath.BIR.Generic (Action Form Shape)
set_option backward.match.sparseCases false

inductive Cmd where
  | next (body : Seq)
  | jump (body : Seq)
  | call (body : Seq) (index dest count : Nat)
  | ret (body : Seq)
  | fail (kind : Nat)
  | check (test : Seq) (kind : Nat) (next : Cmd)

def Cmd.continues : Cmd → Bool
  | .next _ | .call .. => true
  | .check _ _ q => q.continues
  | _ => false

def Cmd.code (l : Layout) (o : Origin) : Cmd → List Instr
  | .next body => ops body ++ [.nop]
  | .jump body => ops body ++ [.br 1]
  | .ret body => ops body ++ [.ret]
  | .call body i dst _ => ops body ++ [.call i,.localSet dst]
  | .fail k => handler (record l.id o k)
  | .check test k q => ops test ++ [.branchIf .empty] ++
      handler (record l.id o k) ++ [.finish] ++ q.code l o

def wordCmd (g : Image) (d : Plan) (l : Layout) : Statement → Option Cmd
  | .put x e => do
    guard (Scalar d l x)
    return .next (expression (d.addr l) e [] ++ [(.localSet (d.addr l x),[.i64])])
  | .forget => some (.next [])
  | .jump e => some (.jump (expression (d.addr l) e [] ++ [(.localSet (d.physical l).pc,[.i64])]))
  | .call dst i xs => do
    guard (Scalar d l (.reg dst) && g.p.functions.all fun f =>
      !(number g.p.functions f.id == some i) || fitsCall g d f)
    return .call (values (xs.map (d.addr l))) i (d.addr l (.reg dst)) xs.length
  | .ret x => do
    guard (Scalar d l (.reg x))
    return .ret (spChange 0x7c d.size ++ [(.localGet (d.addr l (.reg x)),[])])
  | .fail k => some (.fail k)
  | .check e k q => do
    return .check (expression (d.addr l) e [] ++ [(.numeric 0xa7,[.i64])]) k (← wordCmd g d l q)

def saveList (off : Nat) (k : Lane) (src : List Nat) : Seq :=
  match src with
  | [] => []
  | i::is => save off i k ++ saveList (off+k.bytes) k is

def fillOps (off i : Nat) (k : Lane) (n : Nat) : Seq :=
  if k = .byte then
    if n = 0 then [] else pointer off ++ [(.localGet i,[.i32]),(.numeric 0xa7,[.i64,.i32]),
      (.int32 n,[.i32,.i32]),(.memoryFill,[.i32,.i32,.i32])]
  else saveList off k (List.replicate n i)

def saveTag (off a : Nat) : Seq :=
  [(.globalGet 0,[]),(.numeric 0xa7,[.i64]),(i64 a,[.i32]),(storeOp .wide off,[.i64,.i32])]

def fieldRead (d : Plan) (l : Layout) (dst : Nat) (src : Loc) (off : Nat) : Option Cmd := do
  guard (Scalar d l (.reg dst) && (d.kind l src matches .fields _))
  return .next [(.globalGet 0,[]),(.numeric 0xa7,[.i64]),
    (loadOp .wide (d.offset l src+8*off),[.i32]),(.localSet (d.addr l (.reg dst)),[.i64])]

def checkArray (d : Plan) (l : Layout) (dst w n : Nat) : Option Lane := do
  let .owned k count := d.kind l (.reg dst) | none
  guard (l.has (.reg dst) && decide (k.bits = w ∧ count = n))
  return k

def regList (d : Plan) (l : Layout) (xs : List Nat) := xs.map fun x => d.addr l (.reg x)

-- The same addressing rule serves statically sized borrowed arrays and
-- dynamic slices. Only the former has an additional entry length check.
structure Access where
  lane : Lane
  base : Option Nat
  offset : Nat
  len : Instr

def ownedAccess (d : Plan) (l : Layout) (slot : Nat) (k : Lane) (n : Nat) : Access :=
  ⟨k,none,d.offset l (.slot slot),i64 n⟩

def viewAccess (d : Plan) (l : Layout) (slot : Nat) : Access :=
  ⟨.full,some (d.addr l (.slot slot)),0,.localGet (d.lengthSlot l slot)⟩

def selectAccess (d : Plan) (l : Layout) (slot : Nat) (sh : Shape) : Option Access := do
  match d.kind l (.slot slot) with
  | .owned k n =>
    guard (sh = ⟨k.bits,.owned n⟩)
    return ownedAccess d l slot k n
  | .view extent =>
    guard (sh = ⟨32,.slice extent⟩)
    return viewAccess d l slot
  | _ => none

def Access.bounds (a : Access) (mode : Bounds) (ix : Nat) (next : Seq) :=
  if mode = .proved then Cmd.next next
  else Cmd.check [(.localGet ix,[]),(a.len,[.i64]),(.numeric 0x5a,[.i64,.i64])] 3 (.next next)

def Access.read (a : Access) (mode : Bounds) (ix dst : Nat) :=
  a.bounds mode ix (address a.base ix a.lane ++
    [(loadOp a.lane a.offset,[.i32]),(.localSet dst,[.i64])])

def Access.write (a : Access) (mode : Bounds) (ix src : Nat) :=
  a.bounds mode ix (address a.base ix a.lane ++
    [(.localGet src,[.i32]),(storeOp a.lane a.offset,[.i64,.i32])])

def memoryCmd (d : Plan) (l : Layout) : Action → Option Cmd
  | .fill dst n x w => do
    let k ← checkArray d l dst w n
    guard (k == .byte || n ≤ 256)
    return .next (fillOps (d.offset l (.reg dst)) (d.addr l (.reg x)) k n)
  | .array dst (some w) args => do
    let k ← checkArray d l dst w args.length
    return .next (saveList (d.offset l (.reg dst)) k (regList d l args))
  | .copy dst src _ => do
    let k := d.kind l src
    guard (l.has dst && decide (d.kind l dst = k) && (k matches .owned .. | .fields _))
    return .next (if k.bytes = 0 then [] else copyOps (d.offset l dst) (d.offset l src) k.bytes)
  | .length dst slot (some sh) => do
    guard (Scalar d l (.reg dst))
    let a ← selectAccess d l slot sh
    return .next [(a.len,[]),(.localSet (d.addr l (.reg dst)),[.i64])]
  | .guard (.load dst slot ix sh) mode => do
    guard (Scalar d l (.reg dst))
    let a ← selectAccess d l slot sh
    return a.read mode (d.addr l (.reg ix)) (d.addr l (.reg dst))
  | .guard (.store slot ix src sh) mode => do
    let .owned k n := d.kind l (.slot slot) | none
    guard (sh = ⟨k.bits,.owned n⟩)
    return (ownedAccess d l slot k n).write mode (d.addr l (.reg ix)) (d.addr l (.reg src))
  | .make dst form args => do
    let .fields cap := d.kind l (.reg dst) | none
    guard (l.has (.reg dst) && args.length ≤ cap && tag form < 2^64 &&
      args.all (fun i => Scalar d l (.reg i)))
    let off := d.offset l (.reg dst)
    return .next (saveTag off (tag form) ++ saveList (off+8) .wide (regList d l args))
  | .extract dst src [(_,i)] | .variantRead dst _ src _ i _ => fieldRead d l dst src (i+1)
  | .enumTag dst _ _ x => fieldRead d l dst (.reg x) 0
  | .update slot src [(_,i)] _ => do
    guard (Scalar d l (.reg src) && (d.kind l (.slot slot) matches .fields _))
    return .next (save (d.offset l (.slot slot)+8*(i+1)) (d.addr l (.reg src)) .wide)
  | _ => none

def scalarRow (d : Plan) (l : Layout) : Action → Bool
  | .copy _ x _ => Scalar d l x
  | .ret i => Scalar d l (.reg i)
  | _ => true

def translate (g : Image) (l : Layout) (a : Action) : Option Cmd :=
  let d := g.plan l
  if scalarRow d l a && (lower g.p.functions a).isSome then
    (lower g.p.functions a).bind (wordCmd g d l)
  else memoryCmd d l a

end Oath.Wasm.Structural.Linear
