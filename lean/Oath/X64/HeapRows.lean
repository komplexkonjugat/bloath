import Oath.X64.HeapLayout

namespace Oath.X64.Structural.Heap
open Oath.BIR (Loc Bounds)
open Oath.BIR.Generic (Site Action Check)
open Storage (stride access noBranch)
set_option backward.match.sparseCases false

-- Wire definition numbers are u32. Only these three synthetic entries
-- may resolve outside the emitted instruction stream.
def symbol (k : Service) := Label.entry (2^32+k.ctorIdx)

def serviceCall (k : Service) := Part.rel .call (symbol k)

def word (l : Layout) (i w : Nat) : Option Nat := do
  let a ← l.get (.reg i)
  guard (a.fmt = .word w)
  return a.off

def text (l : Layout) (i : Nat) : Option Nat := do
  let a ← l.get (.reg i)
  guard (a.fmt = string)
  return a.off

def zero (off : Nat) : Asm :=
  [mov 0 0,save 0 off,save 0 (off+8),save 0 (off+16)]

def byteSize (r w : Nat) : Asm :=
  if stride w == 1 then [] else [modReg 0xc1 4 r [0x48] (Storage.scale (stride w))]

-- Free by capacity even after pop/truncate. Clearing the moved or
-- released descriptor also makes the common exit cleanup idempotent.
def dispose (skip : Label) (off w : Nat) : Asm :=
  [load 7 off,modReg 0x85 7 7,whenCC 4 skip,load 6 (off+16)] ++ byteSize 6 w ++
  [mov 2 0,serviceCall .free,.mark skip] ++ zero off

-- HostMemoryLimit (wire tag 12). The generic word-buffer machine has
-- unbounded storage. Resource exits are outside ordinary refinement.
def limit : Nat := 12

def filled (k : Site) (off n src w : Nat) : Asm :=
  let fail := Label.fault k.definition limit
  let loop := Label.localAt k 0
  let done := Label.localAt k 1
  zero off ++ [load 2 n,modReg 0x85 2 2,whenCC 4 done,
    mov 1 ((2^64-1)/stride w),modReg 0x39 1 2,whenCC 7 fail] ++ byteSize 2 w ++
    [mov 7 0,mov 6 0,serviceCall .alloc,modReg 0x85 0 0,whenCC 4 fail,
     save 0 off,modReg 0x89 0 2,load 1 n,save 1 (off+8),save 1 (off+16),
     load 0 src,.mark loop,modReg 0x83 5 1 [0x48] 1,
     .fixed (access true (stride w) 2 1 0),whenCC 5 loop,.mark done]

-- Grow by exactly one element on exhaustion. The service receives byte
-- sizes. The descriptor and checks always use full-width element counts.
def append (k : Site) (off src w : Nat) : Asm :=
  let fail := Label.fault k.definition limit
  let first := Label.localAt k 0
  let got := Label.localAt k 1
  let room := Label.localAt k 2
  [load 1 (off+8),load 6 (off+16),modReg 0x39 6 1,whenCC 2 room,
   mov 0 ((2^64-1)/stride w),modReg 0x39 0 1,whenCC 3 fail,
   load 7 off,modReg 0x89 1 2,modReg 0x83 0 2 [0x48] 1] ++
   byteSize 6 w ++ byteSize 2 w ++
  [modReg 0x85 7 7,whenCC 4 first,serviceCall .realloc,jump got,
   .mark first,serviceCall .alloc,.mark got,modReg 0x85 0 0,whenCC 4 fail,
   save 0 off,load 1 (off+8),modReg 0x89 1 0,modReg 0x83 0 0 [0x48] 1,save 0 (off+16),
   .mark room,load 2 off,load 0 src,.fixed (access true (stride w) 2 1 0),
   modReg 0x83 0 1 [0x48] 1,save 1 (off+8)]

def truncate (k : Site) (off n : Nat) : Asm :=
  let done := Label.localAt k 0
  [load 0 n,load 1 (off+8),modReg 0x39 1 0,whenCC 3 done,save 0 (off+8),.mark done]

def equal (k : Site) (d x y : Nat) : Asm :=
  let loop := Label.localAt k 0
  let yes := Label.localAt k 1
  let no := Label.localAt k 2
  let done := Label.localAt k 3
  [load 1 (x+8),load 0 (y+8),modReg 0x39 0 1,whenCC 5 no,modReg 0x85 1 1,whenCC 4 yes,
   load 2 x,load 6 y,.mark loop,modReg 0x83 5 1 [0x48] 1,
   .fixed (access false 1 2 1 0),modReg 0x89 0 7,.fixed (access false 1 6 1 0),
   modReg 0x39 7 0,whenCC 5 no,modReg 0x85 1 1,whenCC 5 loop,
   .mark yes,mov 0 1,jump done,.mark no,mov 0 0,.mark done,save 0 d]

def indexed (k : Site) (mode : Bounds) (store : Bool) (off ix value w : Nat) : Asm :=
  let op := Part.fixed (access store (stride w) 2 1 0)
  [load 1 ix] ++ Storage.indexGuard k mode (load 0 (off+8)) ++ [load 2 off] ++
    (if store then [load 0 value,op] else [op,save 0 value])

def popLast (k : Site) (mode : Bounds) (off d w : Nat) : Asm :=
  [load 1 (off+8)] ++
    (if mode = .proved then [] else [modReg 0x85 1 1,whenCC 4 (.fault k.definition 3)]) ++
    [modReg 0x83 5 1 [0x48] 1,load 2 off,.fixed (access false (stride w) 2 1 0),
      save 1 (off+8),save 0 d]

def operations (p : Plan) (l : Layout) (k : Site) (mode : Bounds) (c : Check) : Option Asm := do
  guard (!(mode matches .indexMax _))
  match c with
  | .bufGet d s i w false =>
    return indexed k mode false (← p.home l (.slot s) w) (← word l i 64) (← word l d w) w
  | .bufSet s i x w false =>
    return indexed k mode true (← p.home l (.slot s) w) (← word l i 64) (← word l x w) w
  | .bufPop d s w => return popLast k mode (← p.home l (.slot s) w) (← word l d w) w
  | .strByte d x i => return indexed k mode false (← text l x) (← word l i 64) (← word l d 8) 8
  | _ => Storage.operations l k mode c

def row (imports : Imports) (p : Plan) (l : Layout) (k : Site) (a : Action) : Option Asm := do
  let done := fun (xs : Asm) => some (xs ++ [jump (.site {k with pc := k.pc+1})])
  let vec := fun s w => p.home l (.slot s) w
  match a with
  | .empty d (.word w) => done (zero (← p.home l (.reg d) w))
  | .resize (.filled d n x w) =>
    done (filled k (← p.home l (.reg d) w) (← word l n 64) (← word l x w) w)
  | .resize (.push s x w) => done (append k (← vec s w) (← word l x w) w)
  | .resize (.truncate s n w) => done (truncate k (← vec s w) (← word l n 64))
  | .bufField d s (.word w) false =>
    -- This temporary is a slot name, never a saved backing pointer.
    let _ ← vec s w
    let _ ← p.home l (.reg d) w
    done []
  | .bufLen d s (.word w) false => done [load 0 ((← vec s w)+8),save 0 (← word l d 64)]
  | .copy d x take =>
    let src ← l.get x
    let dst ← l.get d
    let body ← Storage.copy k 0 src dst
    if src.fmt = vector then
      let w ← p.width l x
      guard (take ∧ x ≠ d ∧ p.width l d = some w)
      done (body ++ zero src.off)
    else done body
  | .drop s =>
    let a ← l.get (.slot s)
    if a.fmt = vector then done (dispose (.localAt k 0) a.off (← p.width l (.slot s)))
    else done []
  | .strConst d xs =>
    let off ← text l d
    let ptr ← Pool.find imports.pool xs p.pool
    guard (BIR.Generic.validText xs)
    done [mov 0 ptr,save 0 off,mov 0 xs.length,save 0 (off+8)]
  | .strLen d x => done [load 0 ((← text l x)+8),save 0 (← word l d 64)]
  | .strEq d x y => done (equal k (← word l d 1) (← text l x) (← text l y))
  | .guard c mode =>
    let ops ← operations p l k mode c
    guard (mode != .proved || noBranch ops)
    done ops
  | _ => Storage.row p.toPlan l k a

theorem proved_row (ok : row imports p l k (.guard op .proved) = some body) :
    ∃ ops, noBranch ops = true ∧ body = ops ++ [jump (.site {k with pc := k.pc+1})] := by
  rw [row] at ok
  obtain ⟨ops,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next valid => cases ok; exact ⟨ops,valid,rfl⟩
  · contradiction

end Oath.X64.Structural.Heap
