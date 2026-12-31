import Oath.BIR.Generic.Operations
import Oath.BIR.Generic.Tables

/- Linked functions carry counted ownership and BirFrames. Standalone
   frames may omit BirFrames. The table follows the body, so loan and
   flag bounds for inline transfers are checked after reading it. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

def maxWireBytes : Nat := 536870912

structure InstState where
  deadUses : List Nat
  singleUseDead : List Nat
  unusedDef : Option Nat
  changes : List (Nat × Nat)

structure BlockState where
  deadOnEntry : List Nat
  runs : List (Nat × Nat)
  insts : List InstState

structure Counted where
  regs : List (Bool × Bool)
  slots : List (Bool × Bool)
  blocks : List BlockState

def deadRegs (nr : Nat) : Read (List Nat) := do
  let n ← count
  guard (n ≤ nr)
  many n (idBelow nr)

def instState (nr ns : Nat) : Read InstState := do
  let dead ← deadRegs nr
  let single ← deadRegs nr
  let unused ← opt (idBelow nr)
  let changes ← vector do return (← idBelow ns,← tag 3)
  guard ((changes.map Prod.fst).Pairwise (· < ·))
  return ⟨dead,single,unused,changes⟩

-- Check RLE dimensions arithmetically without expanding any run.
def counted : Read Counted := do
  let flags := vector do return (← bit,← bit)
  let regs ← flags
  let slots ← flags
  let nb ← count
  guard (nb * slots.length ≤ maxWireBytes)
  let blocks ← many nb do
    let dead ← deadRegs regs.length
    let runs ← vector do
      let code ← u64
      return (code/4 + 1,code%4)
    let (size,_) ← runs.foldlM (fun (n,prev) (len,state) => do
      guard (state < 3 ∧ state ≠ prev)
      return (n + len,state)) (0,3)
    guard (size = slots.length)
    return BlockState.mk dead runs (← vector (instState regs.length slots.length))
  return ⟨regs,slots,blocks⟩

structure Parameter where
  name : Bytes
  slot : Nat
  ty : Nat
  convention : Nat

structure OwnershipClass where
  kind : Nat
  loan : Option Nat
  deriving DecidableEq

private def ownClass (count borrowed : Nat) : Read OwnershipClass := do
  let k ← tag count
  if k = borrowed then return ⟨k,some (← uint)⟩
  return ⟨k,none⟩

-- v33 removes BirSlotOwn.CellDrop. BirRegOwn.Static still has tag 3.
def slotOwn := ownClass 3 1
def regOwn := ownClass 4 2

structure Slot where
  id : Nat
  name : Bytes
  ty : Nat
  kind : Nat
  localId : Option Nat
  ownership : OwnershipClass
  guarded : Bool

def slotAt (nt j : Nat) : Read Slot := do
  guard ((← uint) = j)
  return ⟨j,← string,← idBelow nt,← tag 6,← opt uint,← slotOwn,← bit⟩

structure WiredState where
  key : Nat
  carrier : Nat
  ty : Nat
  convention : Nat
  place : Place

structure WiredLevel where
  slots : List (Nat × Nat)
  states : List WiredState

structure Wired where
  key : Nat
  callee : Nat
  levels : List WiredLevel

def wired (l : Layout) : Read Wired := do
  let states := vector do
    return WiredState.mk (← uint) (← uint) (← l.locals.ty) (← tag 3) (← placeAt l.locals l.stop .bounds)
  let levels := vector do
    return WiredLevel.mk (← vector do return (← uint,← uint)) (← states)
  return ⟨← uint,← uint,← levels⟩

structure CallCaps where
  site : Nat
  provides : List Nat
  implements : Option Nat

inductive MutStep where
  | field (index : Nat)
  | variant (variant index : Nat)

def mutStep : Read MutStep := do
  if ← bit then return .variant (← uint) (← u64)
  return .field (← u64)

structure Tail where
  arena : Bool
  fails : Option EnumDef
  services : List Wired
  needs : List Nat
  caps : List CallCaps
  muts : List (Nat × List (List (List MutStep)))
  exportName : Option Bytes
  exportStart : Nat
  exportStop : Nat
  targetMask : Nat
  signalSafe : Bool
  targetFeatures : Nat

def tailFields (l : Layout) : Read Tail := do
  let caps := vector do return CallCaps.mk (← u64) (← vector uint) (← opt uint)
  let muts := vector do return (← uint,← vector (vector (vector mutStep)))
  let arena ← bit
  let fails ← opt (enumDef l.types.length)
  let services ← vector (wired l)
  let needs ← vector uint
  let calls ← caps
  let writes ← muts
  let first ← position l.stop
  let name ← opt string
  let last ← position l.stop
  let mask ← byte
  let safe ← bit
  let features ← uint 65535
  expect 1 -- ForkRole.Ordinary
  return ⟨arena,fails,services,needs,calls,writes,name,first,last,mask,safe,features⟩

def Tail.clean (t : Tail) :=
  !t.arena && t.fails.isNone && t.services.isEmpty && t.needs.isEmpty &&
    t.caps.isEmpty && t.muts.all (·.2.isEmpty)

inductive EnumRole where
  | borrowed | copied | body | invalid

-- v33 uses ParamValue (2) and Local (0) for a by-value scrutinee,
-- and a Temp (1) for the borrowed form. Never copy a variant payload.
def EnumRole.entry (layout : EnumLayout) (param saved : Nat) : EnumRole → Bool
  | .borrowed => saved == 1
  | .copied => param == 2 && saved == 0 && layout.copy && layout.alignment == 0 &&
      !layout.variants.isEmpty && layout.variants.all List.isEmpty
  | _ => false

structure Block where
  id : Nat
  label : Bytes
  rows : List Row
  terminator : Terminator
  term : Instruction
  loopOrigin : Origin

def Block.body (b : Block) := b.rows.map Row.instruction

-- The two loads must agree before erasure to the same copy action.
def Row.enumLoad (r : Row) : EnumRole :=
  match r.op,r.ownership with
  | .LoadPlace ..,some (.read _ (.root _) _) => .borrowed
  | .LoadPlace ..,some (.copy _ (.root _)) => .copied
  | _,_ => .invalid

def Block.enumRole (b : Block) : EnumRole :=
  if b.id = 0 then
    match b.rows with
    | [a,s,r,t] =>
      if (s.op matches .StorePlace ..) && s.ownership.isNone &&
          (t.op matches .ExtractEnumTag ..) && t.ownership.isNone then
        match a.enumLoad,r.enumLoad with
        | .borrowed,.borrowed => .borrowed
        | .copied,.copied => .copied
        | _,_ => .invalid
      else .invalid
    | _ => .invalid
  else if b.rows.any fun r => r.op matches .Call .. | .ExtractEnumField .. then .invalid else .body

def blockAt (l : Layout) (nb j : Nat) : Read Block := do
  guard ((← uint) = j)
  let label ← string
  let rows ← vector (instruction l l.locals)
  let (exit,term) ← endBlock l nb
  return ⟨j,label,rows,exit,term,← opt uint⟩

structure Budget where
  copies : Option Nat
  allocations : Option Nat
  steps : Option Nat
  runtime : Bool

structure Attributes where
  alwaysInline : Bool
  inlineHint : Bool
  cold : Bool
  inlineNever : Bool
  budget : Option Budget
  overflow : Option Nat

def attributes : Read Attributes := do
  let budget : Read Budget := do return ⟨← opt u64,← opt u64,← opt u64,← bit⟩
  return ⟨← bit,← bit,← bit,← bit,← opt budget,← opt (tag 2)⟩

structure Function where
  counted : Counted
  id : Nat
  attrs : Attributes
  params : List Parameter
  result : Nat
  slots : List Slot
  regs : List Nat
  blocks : List Block
  tail : Tail

def Function.readArity (f : Function) :=
  if f.tail.clean && f.attrs.budget.isNone && f.params.all (·.convention == 0)
  then some f.params.length else none

structure Tables where
  types : List Kind
  consts : List Constant := []
  compact : List Nat := []
  droppable : List Bool := []
  enums : EnumLayouts := []
  records : RecordLayouts := []

def function (tables : Tables) (frame stop : Nat) : Read Function := do
  expect 1
  let states ← counted
  let id ← uint
  let attrs ← attributes
  let nt := tables.types.length
  let params ← vector do
    return Parameter.mk (← string) (← idBelow states.slots.length) (← idBelow nt) (← tag 3)
  let result ← idBelow nt
  guard ((← count) = states.slots.length)
  let slots ← (List.range states.slots.length).mapM (slotAt nt)
  guard (params.all fun p => (nth slots p.slot).any (·.ty == p.ty))
  guard ((← count) = states.regs.length)
  let regs ← many states.regs.length (idBelow nt)
  let drops := slots.filterMap fun s =>
    -- Local, Temp and ParamSink (move) are callee-owned.
    if (s.kind < 2 || s.kind == 3) && (s.ownership.kind == 0 || s.ownership.kind == 2) &&
      (nth tables.droppable s.ty).getD false then some s.id else none
  let l := Layout.mk tables.types (slots.map Slot.ty) regs frame stop
    tables.consts tables.compact drops tables.enums tables.records (slots.map Slot.kind)
  let nb ← count
  guard (nb > 0 ∧ nb = states.blocks.length)
  let blocks ← states.blocks.zipIdx.mapM fun (state,j) => do
    let b ← blockAt l nb j
    guard (state.insts.length = b.rows.length)
    return b
  return ⟨states,id,attrs,params,result,slots,regs,blocks,← tailFields l⟩

-- Only ghost loan markers can inhabit BirFrames effects. The inline
-- ownership transfer of a LoadPlace is read separately, with its span.
def Access.loansBelow (n : Nat) : Access → Bool
  | .root _ => true
  | .through _ loan _ => loan < n

def ghosts (ids : Locals) (stop loans : Nat) := vector do
  let op ← ownershipAt ids stop
  match op with
  | .lend k mem _ parent =>
    guard (k < loans && mem.loansBelow loans && parent.all (· < loans))
  | .lendValue k _ parent => guard (k < loans && parent.all (· < loans))
  | .endLoan k => guard (k < loans)
  | _ => failure
  return op

structure BlockEffects where
  insts : List (List Ownership × List Ownership)
  result : Option ValueUse
  edges : List (List Ownership)

structure FrameEffects where
  slots : List OwnershipClass
  regs : List OwnershipClass
  loans : Nat
  flags : List Place
  pairs : Nat
  tokens : Nat
  blocks : List BlockEffects

def frameEffects (nt stop : Nat) (f : Function) : Read FrameEffects := do
  let ids := Locals.mk (idBelow f.regs.length) (idBelow f.slots.length) (idBelow nt)
  guard ((← count) = f.slots.length)
  let slots ← many f.slots.length slotOwn
  -- Blood restores ownership from BirFrames before lowering. The body
  -- used to classify DropSlot must agree with that table, including loans.
  guard (slots = f.slots.map Slot.ownership)
  guard ((← count) = f.regs.length)
  let regs ← many f.regs.length regOwn
  let loans ← uint
  guard ((slots ++ regs).all (fun c => c.loan.all (· < loans)))
  let flags ← vector (placeAt ids stop .ownership)
  let pairs ← uint
  let tokens ← uint
  guard ((← count) = f.blocks.length)
  let effects := ghosts ids stop loans
  let blocks ← f.blocks.mapM fun b => do
    guard ((← count) = b.rows.length)
    let insts ← many b.rows.length do return (← effects,← effects)
    let result ← opt (valueUse ids)
    match b.terminator,result with
    | .ret r _,some u =>
      let some own := nth regs r | failure
      guard (u.reg = r ∧ u.kind = (if own.kind = 1 then 1 else 0))
    | .ret ..,_ | _,some _ => failure
    | _,none => pure ()
    let edges := match b.terminator with
      | .branch .. => 2
      | .switch _ _ cases _ => cases.length+1
      | _ => 1
    guard ((← count) = edges)
    return BlockEffects.mk insts result (← many edges effects)
  return ⟨slots,regs,loans,flags,pairs,tokens,blocks⟩

def Access.owning : Access → Bool
  | .root p => p.path.all (fun q => q matches .field .. | .variant .. | .unionField ..)
  | _ => false

def Ownership.solved (effects : Option FrameEffects) : Ownership → Bool
  | .read _ mem loan => effects.all fun e => loan < e.loans && mem.loansBelow e.loans
  | .take _ mem => mem.owning
  | .copy _ mem => effects.all fun e => mem.loansBelow e.loans
  | .reg _ u => u.kind != 1
  | .fill mem u | .replace mem u => u.kind != 0 && effects.all (fun e => mem.loansBelow e.loans)
  | .drop (.root p) flag none => (Access.root p).owning && (flag.isNone || p.path.isEmpty) &&
      effects.all (fun e => flag.all (· < e.flags.length))
  | .dropValue u => u.kind == 1
  | _ => false

def Function.solved (f : Function) (effects : Option FrameEffects) : Bool :=
  f.blocks.all fun b => b.rows.all fun r =>
    match r.ownership with
    | some op => op.solved effects
    | none => !(r.op matches .Copy .. | .TakeSlot .. | .DropSlot .. | .LoadPlace ..)

structure Range where
  id : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

structure FunctionFrame where
  range : Range
  fn : Function
  effects : Option FrameEffects

def frameAt (size : Nat) (tables : Tables) (id frame : Nat) : Read FunctionFrame :=
  framed size maxWireBytes fun first stop => do
    expect 178
    let f ← function tables frame stop
    guard (f.id = id)
    let effects ← opt (frameEffects tables.types.length stop f)
    guard (f.solved effects)
    return ⟨⟨id,first,stop⟩,f,effects⟩

-- Slot, nominal definition and all variant arities for a single
-- read-only parameter. Obtain these from the actual v33 tables.
abbrev EnumInput := Nat × Nat × List Nat

def Function.enumInput (f : Function) (tables : Tables) : Option EnumInput := do
  guard (f.readArity = some 1)
  let [p] := f.params | none
  let param ← nth f.slots p.slot
  let .enumeration decl ← nth tables.types p.ty | none
  let layout ← tables.enums.lookup decl
  let b::rest := f.blocks | none
  guard (rest.all (fun r => r.enumRole matches .body) && f.blocks.any fun r => r.term.action matches .ret _)
  let [a,u,r,_] := b.body | none
  let .copy (.reg x) .. := a.action | none
  let .copy (.slot tmp) .. := u.action | none
  let .copy (.reg y) .. := r.action | none
  let saved ← nth f.slots tmp
  guard (b.enumRole.entry layout param.kind saved.kind)
  guard (saved.ty = p.ty ∧ nth f.regs x = some p.ty ∧ nth f.regs y = some p.ty)
  return (p.slot,decl,layout.variants.map List.length)

structure Body where
  id : Nat
  readArity : Option Nat
  code : Code
  enumInput : Option EnumInput := none

def Function.body (f : Function) (tables : Tables) (lower : Row → Instruction := Row.instruction) : Body :=
  let code := f.blocks.flatMap fun b =>
    (b.rows.map lower ++ [b.term]).zipIdx.map fun (i,pc) => (Site.mk f.id b.id pc,i)
  ⟨f.id,f.readArity,code,f.enumInput tables⟩

end Oath.BIR.Generic.V31
