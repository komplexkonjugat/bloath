import Oath.BIR.Generic.Operations

/- A structural reader for the linked v31 envelope, independent of the
   producer's offsets. The input is a consumer-selected, verified BIR
   module. This reader checks framing and resolves operands for the
   operational model; Blood's typing and ownership verification remain
   prerequisites for lowering. Non-executable tables are immutable bytes. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

def reference : Read Unit := do
  match ← tag 4 with
  | 0 | 1 => skip (many 4 u64)
  | 2 => skip (many 4 u64); ids 1
  | _ => skip (many 2 u64)

def baked : Read Unit := do
  match ← tag 12 with
  | 1 => flag
  | 2 => skip (tag 11); skip u64
  | 3 => ids 1; skip (vector (string *> ids 1))
  | 4 => ids 1; string; skip (vector (string *> ids 1))
  | 5 | 6 => numbers
  | 7 | 8 => skip u64
  | 10 | 11 => string
  | _ => pure ()

def reprKind : Read Unit := do
  match ← tag 6 with
  | 1 => flag
  | 3 => skip (tag 11)
  | 4 => skip (tag 4); flag
  | _ => pure ()

def fields : Read Unit := do
  skip (vector (string *> ids 2 *> flag))
  skip (vector (opt (u64 *> u64)))

def structDef := ids 1 *> fields *> reprKind *> ids 1 *> flag *> flag *> flag
def enumDef := ids 1 *> skip (vector (string *> fields)) *> numbers *> reprKind *> ids 1 *> flag *> flag

def slotOwn : Read Unit := do
  if (← tag 4) = 1 then ids 1

def regOwn : Read Unit := do
  if (← tag 4) = 2 then ids 1

def slotType (nt j : Nat) : Read Nat := do
  guard ((← uint) = j)
  string
  let t ← idBelow nt
  skip (tag 6)
  maybe
  slotOwn
  flag
  return t

def wired : Read Unit := do
  ids 2
  skip (vector do
    skip (vector (ids 2))
    skip (vector (ids 3 *> skip (tag 3) *> place)))

def mutStep : Read Unit := do
  if (← tag 2) = 1 then ids 1
  skip u64

def tailFields : Read Unit := do
  flag
  skip (opt enumDef)
  skip (vector wired)
  numbers
  skip (vector (u64 *> numbers *> maybe))
  skip (vector (ids 1 *> vector (vector (vector mutStep))))
  skip (opt string)
  skip byte
  flag
  skip (uint 65535)

structure Dimensions where
  regs : Nat
  slots : Nat
  counts : List Nat
  deriving DecidableEq

-- Check RLE dimensions arithmetically, without materializing a run.
def counted : Read Dimensions := do
  let regs ← vector (flag *> flag)
  let slots ← vector (flag *> flag)
  let counts ← vector do
    numbers
    let runs ← vector u64
    let (size,_) ← runs.foldlM (fun (n,prev) code => do
      let state := code%4
      guard (state < 3 ∧ state ≠ prev)
      return (n + code/4 + 1,state)) (0,3)
    guard (size = slots.length)
    let ops ← vector (numbers *> numbers *> maybe *> vector (ids 1 *> tag 3))
    return ops.length
  return ⟨regs.length,slots.length,counts⟩

structure Block where
  body : List Instruction
  term : Instruction

def blockAt (l : Layout) (nb j : Nat) : Read Block := do
  guard ((← uint) = j)
  string
  let body ← vector (instruction l)
  let term ← endBlock l nb
  maybe
  return ⟨body,term⟩

structure Function where
  id : Nat
  dims : Dimensions
  blocks : List Block

def function (types : List Kind) (frame stop : Nat) : Read Function := do
  let dims ← opt counted
  let id ← uint
  skip (many 4 flag)
  skip (opt (many 3 (opt u64) *> flag))
  skip (opt flag)
  skip (vector (string *> ids 1 *> idBelow types.length *> tag 3))
  skip (idBelow types.length)
  let slots ← (List.range (← count)).mapM (slotType types.length)
  let regs ← vector (idBelow types.length)
  let l := Layout.mk types slots regs frame stop
  let nb ← count
  let blocks ← (List.range nb).mapM (blockAt l nb)
  let actual := Dimensions.mk regs.length slots.length (blocks.map (·.body.length))
  guard (dims.all (· == actual))
  tailFields
  return ⟨id,actual,blocks⟩

-- Only ghost loan markers can inhabit BirFrames effects. The inline
-- ownership transfer of a LoadPlace is read separately, with its span.
def ghosts := skip (vector do
  let k ← tag 14
  match k with
  | 4 => ids 1; skip (access 0); flag; maybe
  | 5 => ids 2; maybe
  | 6 => ids 1
  | _ => failure)

def frameEffects (f : Function) : Read Unit := do
  guard ((← count) = f.dims.slots)
  skip (many f.dims.slots slotOwn)
  guard ((← count) = f.dims.regs)
  skip (many f.dims.regs regOwn)
  ids 1
  skip (vector place)
  ids 2
  guard ((← count) = f.blocks.length)
  f.blocks.forM fun b => do
    guard ((← count) = b.body.length)
    skip (many b.body.length (ghosts *> ghosts))
    match b.term.action with
    | .ret r => expect 1; skip (tag 2); guard ((← uint) = r)
    | _ => expect 0
    let edges := match b.term.action with
      | .branch .. => 2
      | .switch _ cases _ => cases.length+1
      | _ => 1
    guard ((← count) = edges)
    skip (many edges ghosts)

def packedFunction (types : List Kind) (id frame stop : Nat) : Read Code := do
  expect 178
  let f ← function types frame stop
  guard (f.id = id)
  skip (opt (frameEffects f))
  return f.blocks.zipIdx.flatMap fun (b,j) =>
    (b.body ++ [b.term]).zipIdx.map fun (i,pc) => (⟨id,j,pc⟩,i)

def constDef (types : List Kind) (size : Nat) : Read Unit := do
  ids 2
  skip (function types 0 size)
  maybe
  skip (opt (many 4 u64))
  skip (opt do
    match ← tag 3 with
    | 0 => ids 1
    | 1 => skip (tag 15); ids 1; maybe
    | _ => string)

def names := skip (vector (ids 1 *> string))

def abiParam : Read Unit := do
  string
  match ← tag 5 with
  | 0 | 3 => skip (tag 11)
  | 2 => ids 1
  | 4 => ids 1; flag
  | _ => pure ()

def abiOut : Read Unit := do
  match ← tag 7 with
  | 1 | 5 => skip (tag 11)
  | 3 | 4 => ids 1
  | _ => pure ()

def abiPlan : Read Unit := do
  string
  skip (vector (ids 1 *> string *> string *> vector abiParam *> abiOut *> string *> string))
  names
  names

structure Range where
  id : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

def frameAt (size : Nat) (types : List Kind) (id frame : Nat) : Read (Range × Code) := do
  let n ← count
  let bytes ← get
  let first := size - bytes.length
  let stop := first+n
  let some (p,[]) := (packedFunction types id frame stop).run (bytes.take n) | failure
  set (bytes.drop n)
  return (⟨id,first,stop⟩,p)

structure Image where
  target : List Nat
  abi : Nat
  entry : Nat
  frames : List Range
  code : Code
  deriving DecidableEq

def envelope : Read Image := do
  let size := (← get).length
  [66,73,82,1,31].forM expect
  let platform ← vector byte
  let abi ← tag 3
  skip u64
  expect 0 -- unchecked_bounds cannot supply its own authorization
  let entry ← uint
  flag
  flag
  skip (vector string)
  let refs ← vector reference
  let types ← vector typeNode
  skip (vector baked)
  skip (vector structDef)
  numbers
  skip (vector enumDef)
  numbers
  skip (vector (constDef types size))
  numbers
  let defs ← vector (idBelow refs.length)
  guard (defs.Pairwise (· ≠ ·))
  guard ((← count) = defs.length)
  let frames ← defs.zipIdx.mapM fun (id,j) => frameAt size types id j
  skip (vector (ids 2))
  names
  names
  skip (opt abiPlan)
  return ⟨platform,abi,entry,frames.map Prod.fst,frames.flatMap Prod.snd⟩

def decode (bytes : List Nat) : Option Image := do
  let (p,[]) ← envelope.run bytes | none
  return p

end Oath.BIR.Generic.V31
