import Oath.BIR.Generic.Machine

/- Blood 0.0.26, bind.Pack v32. Opaque operations still have to be
   parsed: guessing their lengths would let a payload masquerade as an
   editable instruction. All field positions use the enclosing frame end. -/
namespace Oath.BIR.Generic.V31
open Wire

set_option backward.match.sparseCases false

abbrev nth (xs : List α) (n : Nat) := itemAt xs n

inductive Op where
  | Const | LoadConstDef | QuoteDef | Copy | Unary | Binary | Cast | MathUnary
  | BlackBox | LaneBinary | LaneSplat | LaneGet | ContractBegin | ContractEnd
  | UnwindBegin | UnwindEnd | TraceFail | MonotonicNs | WallNs | PerfCounter
  | TestCheck | TargetLinux | SiteHere | HostIo | MakeStruct | MakeTuple
  | MakeArrayRepeat | ExtractField | MakeEnum | ExtractEnumTag | ExtractEnumField
  | ConstructRec | TakeRec | ReadRecTag | LoadPlace | StorePlace | DropSlot
  | TakeSlot | CheckBounds | StrConst | StrLen | StrSlice | StrEq | StrByte
  | StrConcat | StrPush | StrFromChar | StrFromUtf8Unchecked | LoadLe | StoreLe
  | SliceSub | BufNew | BufFilled | BufLen | BufGet | BufSet | BufPush | BufPop
  | BufTruncate | BufDropFrom | BufCopyBytes | BufGrowU8 | BufSlice | BufStrView
  | SliceLen | ArenaSave | ArenaRestore | ArenaAllocSlice | ArenaEmptySlice
  | Call | MakeFn | MakeStackFn | CallFn | CCall | RtLoadU8 | RtLoadU64
  | RtStoreU8 | RtStoreU64 | RtMemcpy | RtMemmove | RtMemcmp | RtAlloc | RtFree
  | RtAtomicLoadU64 | RtAtomicStoreU64 | RtAtomicAddI64 | RtStateGet | RtStateSet
  | RtTrap | RtStrParts | RtStrFromParts | AtomicLoad | AtomicStore | AtomicRmw
  | AtomicCmpXchg | AtomicFence | AtomicAddr | CellLoad | CellStore | Park
  | SwapPlaces | LendPlace | BufIntoStr | VolatileZero | RtSliceFromParts
  | LaneOp | CryptoSha256Blocks | RtJobParts | RtBufFromParts | TypeSize
  | RtCellAddr | CurrentTid | TargetOs | RtSlicePtr | Crc32Ieee | CryptoAesCtrXor
  | CryptoGhashBlocks | CryptoSha512Blocks | RtFreeGuarded | CryptoSha1Blocks
  | RtBindBorrow | CarryArith | InterruptTake | CpuHas | BufPushWithinCap
  | VolatileLoad | VolatileStore | Fork

def table : List Op :=
  [.Const,.LoadConstDef,.QuoteDef,.Copy,.Unary,.Binary,.Cast,.MathUnary,
   .BlackBox,.LaneBinary,.LaneSplat,.LaneGet,.ContractBegin,.ContractEnd,
   .UnwindBegin,.UnwindEnd,.TraceFail,.MonotonicNs,.WallNs,.PerfCounter,
   .TestCheck,.TargetLinux,.SiteHere,.HostIo,.MakeStruct,.MakeTuple,
   .MakeArrayRepeat,.ExtractField,.MakeEnum,.ExtractEnumTag,.ExtractEnumField,
   .ConstructRec,.TakeRec,.ReadRecTag,.LoadPlace,.StorePlace,.DropSlot,
   .TakeSlot,.CheckBounds,.StrConst,.StrLen,.StrSlice,.StrEq,.StrByte,
   .StrConcat,.StrPush,.StrFromChar,.StrFromUtf8Unchecked,.LoadLe,.StoreLe,
   .SliceSub,.BufNew,.BufFilled,.BufLen,.BufGet,.BufSet,.BufPush,.BufPop,
   .BufTruncate,.BufDropFrom,.BufCopyBytes,.BufGrowU8,.BufSlice,.BufStrView,
   .SliceLen,.ArenaSave,.ArenaRestore,.ArenaAllocSlice,.ArenaEmptySlice,
   .Call,.MakeFn,.MakeStackFn,.CallFn,.CCall,.RtLoadU8,.RtLoadU64,
   .RtStoreU8,.RtStoreU64,.RtMemcpy,.RtMemmove,.RtMemcmp,.RtAlloc,.RtFree,
   .RtAtomicLoadU64,.RtAtomicStoreU64,.RtAtomicAddI64,.RtStateGet,.RtStateSet,
   .RtTrap,.RtStrParts,.RtStrFromParts,.AtomicLoad,.AtomicStore,.AtomicRmw,
   .AtomicCmpXchg,.AtomicFence,.AtomicAddr,.CellLoad,.CellStore,.Park,
   .SwapPlaces,.LendPlace,.BufIntoStr,.VolatileZero,.RtSliceFromParts,
   .LaneOp,.CryptoSha256Blocks,.RtJobParts,.RtBufFromParts,.TypeSize,
   .RtCellAddr,.CurrentTid,.TargetOs,.RtSlicePtr,.Crc32Ieee,.CryptoAesCtrXor,
   .CryptoGhashBlocks,.CryptoSha512Blocks,.RtFreeGuarded,.CryptoSha1Blocks,
   .RtBindBorrow,.CarryArith,.InterruptTake,.CpuHas,.BufPushWithinCap,
   .VolatileLoad,.VolatileStore]

theorem inventory : table.map Op.ctorIdx = List.range 127 := by decide +kernel

-- v32 appends Fork without renumbering the existing opcodes.
def wireTable := table ++ [.Fork]

theorem inventory32 : wireTable.map Op.ctorIdx = List.range 128 := by decide +kernel

-- Every element read by vector takes at least one octet. Check the
-- available suffix before constructing an iteration range.
def count : Read Nat := do
  let n ← uint
  guard (n ≤ (← get).length)
  return n

def vector (r : Read α) : Read (List α) := do many (← count) r
def bit : Read Bool := do return (← tag 2) == 1
abbrev Bytes := List Nat
def string : Read Bytes := vector byte

inductive Kind where
  | unit
  | number (t : Integer)
  | float (width : Nat)
  | floatLanes (bits count : Nat)
  | boolean
  | array (elem size : Nat)
  | slice (elem : Nat)
  | buffer (elem : Nat)
  | record (id : Nat)
  | enumeration (id : Nat)
  | tuple (types : List Nat)
  | text
  | fn (params : List (Nat × Nat)) (result : Nat)
  | closure (params : List (Nat × Nat)) (result : Nat) (forwardsFails : Bool)
  | lanes (elem : Integer) (width : Nat)
  | view (elem : Nat)
  | mutRef (elem : Nat)
  | runtimeCell (kind elem : Nat)
  | other
  deriving DecidableEq

def scalarKind : Read Kind := do
  let k ← tag 11
  if k ≥ 8 then return .float (if k = 8 then 32 else if k = 9 then 64 else 16)
  return .number ⟨8 * 2^(k%4),k ≥ 4⟩

def fnParams := vector do return (← uint,← tag 3)

def typeNode : Read Kind := do
  match ← tag 16 with
  | 0 => return .unit
  | 1 => return .boolean
  | 2 => return ← scalarKind
  | 3 => return .record (← uint)
  | 4 => return .enumeration (← uint)
  | 5 => return .tuple (← vector uint)
  | 6 => return .array (← uint) (← uint)
  | 7 => return .slice (← uint)
  | 8 => return .text
  | 9 => return .buffer (← uint)
  | 10 => return .fn (← fnParams) (← uint)
  | 11 => return .closure (← fnParams) (← uint) (← bit)
  | 12 =>
    let lane ← scalarKind
    let n ← uint
    match lane with
    | .float bits => return .floatLanes bits n
    | .number t => return .lanes t n
    | _ => failure
  | 13 => return .view (← uint)
  | 14 => return .mutRef (← uint)
  | _ => return .runtimeCell (← tag 4) (← uint)

structure Constant where
  id : Nat
  ty : Nat
  value : Option Initializer

-- Keep the nominal Copy flag and alignment separate from the ownership
-- rows. A pair of copy instructions cannot establish either property.
structure EnumLayout where
  variants : List (List Nat)
  copy : Bool
  alignment : Nat

abbrev EnumLayouts := List (Nat × EnumLayout)
abbrev RecordLayouts := List (Nat × List Nat)

structure Layout where
  types : List Kind
  slots : List Nat
  regs : List Nat
  frame : Nat
  stop : Nat
  consts : List Constant := []
  compact : List Nat := []
  drops : List Nat := []
  enums : EnumLayouts := []
  records : RecordLayouts := []
  slotKinds : List Nat := []

def Layout.reg (l : Layout) (d : Nat) := (nth l.regs d).bind (nth l.types)

def Layout.slot (l : Layout) (s : Nat) := (nth l.slots s).bind (nth l.types)

-- The calling convention applies to the whole binding, regardless of type.
def Layout.inout (l : Layout) (slot : Nat) : Bool := decide (nth l.slotKinds slot = some 5)

-- ParamBorrow (4) includes fixed arrays with a read-only extent.
def Layout.sequence (l : Layout) (slot : Nat) : Option (Nat × Storage) :=
  match l.slot slot with
  | some (.array t n) =>
    some (t,if l.inout slot then .loan (some n) else
      if nth l.slotKinds slot = some 4 then .slice (some n) else .owned n)
  | some (.slice t) => some (t,if l.inout slot then .loan none else .slice none)
  | _ => none

def Kind.wordWidth : Kind → Option Nat
  | .number t => some t.bits
  | .float w => (FP.ofWidth w).map FP.width
  | .boolean => some 1
  | _ => none

def Layout.elementWidth (l : Layout) (elem : Nat) (floats := false) : Option Nat :=
  match nth l.types elem with
  | some (.number t) => some t.bits
  | some .boolean => some 1
  | some (.float w) => if floats ∧ (w = 32 ∨ w = 64) then some w else none
  | _ => none

-- A view must be dereferenced explicitly and the type of the referent
-- occurs in both copies of the place. A direct index on a view is invalid.
def Layout.floatView (l : Layout) (slot ty : Nat) : Option (Nat × Storage) := do
  guard (l.slot slot = some (.view ty) ∧ nth l.slotKinds slot = some 4)
  let (elem,extent) ← match ← nth l.types ty with
    | .array t n => some (t,some n)
    | .slice t => some (t,none)
    | _ => none
  let .float w ← nth l.types elem | none
  guard ((FP.ofWidth w).isSome)
  return (elem,.slice extent)

def Layout.wordView (l : Layout) (slot ty : Nat) : Option (Nat × Storage) := do
  -- v32 materializes an immutable view in a temporary before dereference.
  let role ← nth l.slotKinds slot
  guard (l.slot slot = some (.view ty) ∧ (role = 4 ∨ role = 1 ∨ role = 0))
  let (elem,extent) ← match ← nth l.types ty with
    | .array t n => some (t,some n)
    | .slice t => some (t,none)
    | _ => none
  guard (l.elementWidth elem).isSome
  return (elem,.slice extent)

def Layout.sequenceAt (l : Layout) (slot : Nat) : Option Nat → Option (Nat × Storage)
  | none => l.sequence slot
  | some ty => l.floatView slot ty <|> l.wordView slot ty

def Layout.indexed (l : Layout) (slot elem idx v : Nat) (mode : Bounds)
    (through : Option Nat := none) : Option Shape := do
  let (t,storage) ← l.sequenceAt slot through
  guard (t = elem ∧ nth l.regs v = some elem ∧ l.reg idx = some (.number ⟨64,false⟩))
  return ⟨← l.elementWidth elem (decide (mode = .checked ∨ mode = .proved)),storage⟩

structure Index where
  reg : Nat
  elem : Nat
  mode : Bounds
  span : Span
  deriving DecidableEq

inductive Projection where
  | variant (tag index ty : Nat)
  | field (index ty : Nat)
  | index (i : Index)
  | deref (elem : Nat) (writable : Bool)
  | unionField (index ty : Nat)
  deriving DecidableEq

-- A standalone instruction has a wire grammar even without a function.
-- In a block, every local id (including in a nested operand) is read
-- against that function's register, slot and type tables.
structure Locals where
  reg : Read Nat := uint
  slot : Read Nat := uint
  ty : Read Nat := uint

def Layout.locals (l : Layout) : Locals :=
  ⟨idBelow l.regs.length,idBelow l.slots.length,idBelow l.types.length⟩

def projectionAt (ids : Locals) (stop : Nat) (role : Role) : Read Projection := do
  match ← tag 5 with
  | 0 => return .variant (← uint) (← u64) (← ids.ty)
  | 1 => return .field (← u64) (← ids.ty)
  | 2 =>
    let r ← ids.reg
    let t ← ids.ty
    let (b,s) ← spanned stop role bounds
    return .index ⟨r,t,b,s⟩
  | 3 => return .deref (← ids.ty) (← bit)
  | _ => return .unionField (← u64) (← ids.ty)

structure Place where
  slot : Nat
  path : List Projection

def Place.derefs (p : Place) : Bool := p.path.any (fun q => q matches .deref ..)

def Place.singleIndex (p : Place) : Bool := p.path matches [.index _]

-- A dereference writes through a reference, not to the borrowed binding.
-- Ordinary slices can be rebound but their elements are read-only.
def Layout.immutableWrite (l : Layout) (p : Place) : Bool :=
  if nth l.slotKinds p.slot = some 4 then !p.derefs
  else !l.inout p.slot && (l.slot p.slot matches some (.slice _)) && !p.path.isEmpty

def Place.fields (p : Place) : Bool :=
  !p.path.isEmpty && p.path.all (fun q => q matches .field ..)

def Layout.compactStore (l : Layout) (p : Place) : Bool :=
  let rec walk (parent : Option Kind) : List Projection → Bool
    | .field _ ty :: more =>
      (match parent with
       | some (.record id) => l.compact.contains id
       | _ => false) || walk (nth l.types ty) more
    | _ => false
  walk (l.slot p.slot) p.path

def Layout.bufferElem (l : Layout) (p : Place) : Option Nat := do
  match p.path,← l.slot p.slot with
  | [],.buffer elem => return elem
  | [.field 0 ty],.record id =>
    guard (l.records.lookup id = some [ty])
    let some (.buffer elem) := nth l.types ty | none
    return elem
  | _,_ => none

def Layout.bufferRoot (l : Layout) (slot : Nat) : Bool :=
  match l.slot slot with
  | some (.buffer _) => true
  | some (.record id) =>
    match l.records.lookup id with
    | some [ty] => (nth l.types ty matches some (.buffer _))
    | _ => false
  | _ => false

-- Validate the whole path against ordinary struct declarations. Never
-- infer the type of an intermediate field from the projection alone.
def Layout.recordBuffer (l : Layout) : Option Kind → List Projection → Bool
  | some (.buffer t),[] => (nth l.types t).isSome
  | some (.record id),.field k t :: rest =>
    decide ((l.records.lookup id).bind (nth · k) = some t) && l.recordBuffer (nth l.types t) rest
  | _,_ => false

inductive BufferPath (l : Layout) : Option Kind → List Projection → Prop where
  | buffer (existsElem : nth l.types t = some ty) : BufferPath l (some (.buffer t)) []
  | field (decl : l.records.lookup declId = some fields) (ty : nth fields k = some t)
      (tail : BufferPath l (nth l.types t) rest) :
      BufferPath l (some (.record declId)) (.field k t :: rest)

theorem Layout.recordBuffer_sound (ok : l.recordBuffer root path = true) :
    BufferPath l root path := by
  induction path generalizing root with
  | nil =>
    cases root with
    | none => contradiction
    | some kind =>
      cases kind <;> try contradiction
      obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
      exact .buffer h
  | cons q path ih =>
    cases root with
    | none => contradiction
    | some kind =>
      cases kind <;> try contradiction
      cases q <;> try contradiction
      obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,decl,ty⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true here)
      exact .field decl ty (ih rest)

def placeAt (ids : Locals) (stop : Nat) (role : Role) : Read Place := do
  return ⟨← ids.slot,← vector (projectionAt ids stop role)⟩

inductive Access where
  | root (place : Place)
  | through (place : Place) (loan : Nat) (path : List Projection)

def access (ids : Locals) (stop : Nat) : Read Access := do
  let through ← bit
  let p ← placeAt ids stop .ownership
  if !through then return .root p
  let loan ← uint
  let path ← vector (projectionAt ids stop .ownership)
  guard (!path.any (fun q => q matches .index _))
  return .through p loan path

structure ValueUse where
  kind : Nat
  reg : Nat

def valueUse (ids : Locals) : Read ValueUse := do return ⟨← tag 3,← ids.reg⟩

inductive Ownership where
  | read (dst : Nat) (mem : Access) (loan : Nat)
  | take (dst : Nat) (mem : Access)
  | copy (dst : Nat) (mem : Access)
  | reg (dst : Nat) (src : ValueUse)
  | lend (loan : Nat) (mem : Access) (mutable : Bool) (parent : Option Nat)
  | lendValue (loan src : Nat) (parent : Option Nat)
  | endLoan (loan : Nat)
  | fill (mem : Access) (src : ValueUse)
  | replace (mem : Access) (src : ValueUse)
  | drop (mem : Access) (flag reuse : Option Nat)
  | dropValue (src : ValueUse)
  | scopeEnd (slots : List Nat)
  | beginEdit (dst : Nat) (mem : Access) (pair : Nat)
  | commitEdit (pair : Nat) (mem : Access) (src : ValueUse)

def ownershipAt (ids : Locals) (stop : Nat) : Read Ownership := do
  let mem := access ids stop
  let src := valueUse ids
  match ← tag 14 with
  | 0 => return .read (← ids.reg) (← mem) (← uint)
  | 1 => return .take (← ids.reg) (← mem)
  | 2 => return .copy (← ids.reg) (← mem)
  | 3 => return .reg (← ids.reg) (← src)
  | 4 => return .lend (← uint) (← mem) (← bit) (← opt uint)
  | 5 => return .lendValue (← uint) (← ids.reg) (← opt uint)
  | 6 => return .endLoan (← uint)
  | 7 => return .fill (← mem) (← src)
  | 8 => return .replace (← mem) (← src)
  | 9 => return .drop (← mem) (← opt uint) (← opt uint)
  | 10 => return .dropValue (← src)
  | 11 => return .scopeEnd (← vector ids.slot)
  | 12 => return .beginEdit (← ids.reg) (← mem) (← uint)
  | _ => return .commitEdit (← uint) (← mem) (← src)

inductive BufferRead where
  | place (p : Place)
  | constant (id : Nat) (path : List Nat)

def buffer (p : Read Place) : Read BufferRead := do
  if ← bit then return .constant (← uint) (← vector u64)
  return .place (← p)

inductive Target where
  | place (p : Place)
  | reg (r : Nat)

def target (ids : Locals) (p : Read Place) : Read Target := do
  if ← bit then return .reg (← ids.reg)
  return .place (← p)

inductive Argument where
  | value (reg convention : Nat)
  | place (p : Place) (convention : Nat)

def arguments (ids : Locals) (p : Read Place) := vector do
  if ← bit then return Argument.place (← p) (← tag 3)
  return Argument.value (← ids.reg) (← tag 3)

def Argument.readOnly (l : Layout) : Argument → Bool
  | .value r c => c == 0 && (l.reg r).isSome
  | .place p c => c == 0 && (l.slot p.slot).isSome && (p.path.isEmpty || p.fields)

inductive CParam where
  | int (scalar : Kind) | float (scalar : Kind)
  | scalarPtr (scalar : Kind) (nullable : Bool) | handle (nullable : Bool)
  | slice (writable : Bool) | cStr | argv | structVal (id : Nat)
  | structPtr (writable nullable : Bool) | ioVecs | callback (index : Nat)
  | handlePtr (nullable : Bool) | block (index kind : Nat)
  | targetInt (kind : Nat) (signed : Bool) | targetIntPtr (kind : Nat) (signed : Bool)
  | slicePtr (writable nullable : Bool)

def cParam : Read CParam := do
  match ← tag 16 with
  | 0 => return .int (← scalarKind)
  | 1 => return .float (← scalarKind)
  | 2 => return .scalarPtr (← scalarKind) (← bit)
  | 3 => return .handle (← bit)
  | 4 => return .slice (← bit)
  | 5 => return .cStr
  | 6 => return .argv
  | 7 => return .structVal (← uint)
  | 8 => return .structPtr (← bit) (← bit)
  | 9 => return .ioVecs
  | 10 => return .callback (← byte)
  | 11 => return .handlePtr (← bit)
  | 12 => return .block (← byte) (← tag 3)
  | 13 => return .targetInt (← tag 4) (← bit)
  | 14 => return .targetIntPtr (← tag 4) (← bit)
  | _ => return .slicePtr (← bit) (← bit)

inductive CRet where
  | void | int (scalar : Kind) | float (scalar : Kind)
  | handle (nullable : Bool) | nullableCStr | structVal (id : Nat)
  | targetInt (kind : Nat) (signed : Bool)

def cRet : Read CRet := do
  match ← tag 7 with
  | 0 => return .void
  | 1 => return .int (← scalarKind)
  | 2 => return .float (← scalarKind)
  | 3 => return .handle (← bit)
  | 4 => return .nullableCStr
  | 5 => return .structVal (← uint)
  | _ => return .targetInt (← tag 4) (← bit)

structure Callback where
  params : List CParam
  result : CRet
  target : Option Nat
  captures : Nat
  context : Option Nat

structure CSignature where
  symbol : Bytes
  kind : Nat
  params : List CParam
  result : CRet
  errno : Bool
  variadicFrom : Option Nat
  callbacks : List Callback
  targetMask : Nat
  contexts : List Nat

def cSignature : Read CSignature := do
  let cb : Read Callback := do
    return ⟨← vector cParam,← cRet,← opt uint,← u64,← opt byte⟩
  return ⟨← string,← tag 7,← vector cParam,← cRet,← bit,← opt byte,
    ← vector cb,← byte,← vector byte⟩

inductive LayoutQuery where
  | size | align | fieldOffset (field : Nat)

def layoutQuery : Read LayoutQuery := do
  match ← tag 3 with
  | 0 => return .size
  | 1 => return .align
  | _ => return .fieldOffset (← uint)

end Oath.BIR.Generic.V31
