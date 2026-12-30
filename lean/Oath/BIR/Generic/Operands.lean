import Oath.BIR.Generic.Machine

/- Blood 0.0.27, bind.Pack v33. Opaque operations still have to be
   parsed: guessing their lengths would let a payload masquerade as an
   editable instruction. All field positions use the enclosing frame end. -/
namespace Oath.BIR.Generic.V31
open Wire

set_option backward.match.sparseCases false

-- The standard optimized list index uses a sparse matcher internally.
def nth : List α → Nat → Option α
  | [],_ => none
  | a::_,0 => some a
  | _::xs,n+1 => nth xs n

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

def u64 := uint 0xffffffffffffffff

def tag (count : Nat) : Read Nat := do
  let k ← byte
  guard (k < count)
  return k

def count : Read Nat := do uint (← get).length
def vector (r : Read α) : Read (List α) := do many (← count) r
def skip (r : Read α) : Read Unit := discard r
def ids (n : Nat) := skip (many n uint)
def flag := skip (tag 2)
def string := skip (vector byte)
def numbers := skip (vector uint)
def maybe := skip (opt uint)
def mode := skip bounds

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
  | other
  deriving DecidableEq

def scalarKind : Read Kind := do
  let k ← tag 11
  if k ≥ 8 then return .float (if k = 8 then 32 else if k = 9 then 64 else 16)
  return .number ⟨8 * 2^(k%4),k ≥ 4⟩

def typeNode : Read Kind := do
  let k ← tag 16
  match k with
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
  | 13 | 14 => ids 1
  | 10 | 11 =>
    skip (vector (ids 1 *> skip (tag 3)))
    ids 1
    if k = 11 then flag
  | 12 =>
    let lane ← scalarKind
    let n ← uint
    if let .float bits := lane then return .floatLanes bits n
  | 15 => skip (tag 4); ids 1
  | _ => pure ()
  return .other

inductive Baked where
  | literal (kind : Kind) (value : Nat)
  | data (kind : Kind)
  | product (arity : Nat)
  | items (count : Nat)
  | unsupported

structure Constant where
  id : Nat
  ty : Nat
  value : Baked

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

def Layout.reg (l : Layout) (d : Nat) := (nth l.regs d).bind (nth l.types)

def Layout.slot (l : Layout) (s : Nat) := (nth l.slots s).bind (nth l.types)

def Layout.indexed (l : Layout) (slot elem idx v : Nat) : Bool :=
  let root := (nth l.slots slot).bind (nth l.types)
  let indexType := (nth l.regs idx).bind (nth l.types)
  let valid := match root with
    | some (.array t _) | some (.slice t) => t == elem
    | _ => false
  valid && nth l.regs v == some elem && indexType == some (.number ⟨64,false⟩) &&
    ((nth l.types elem).any fun t => t matches .number _ | .boolean)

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
  | other
  deriving DecidableEq

def projectionAt (stop : Nat) (role : Role) : Read Projection := do
  match ← tag 5 with
  | 0 => return .variant (← uint) (← u64) (← uint)
  | 1 => return .field (← u64) (← uint)
  | 4 => skip u64; ids 1
  | 2 =>
    let r ← uint
    let t ← uint
    let start ← position stop
    let b ← bounds
    return .index ⟨r,t,b,⟨start,← position stop,role⟩⟩
  | _ => ids 1; flag
  return .other

structure Place where
  slot : Nat
  path : List Projection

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
  | [.field 0 ty],.record _ =>
    let some (.buffer elem) := nth l.types ty | none
    return elem
  | _,_ => none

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

def placeAt (stop : Nat) (role : Role) : Read Place := do
  return ⟨← uint,← vector (projectionAt stop role)⟩

def place := skip (placeAt 0 .bounds)

def access (stop : Nat) : Read (Option Place) := do
  let kind ← tag 2
  let p ← placeAt stop .ownership
  if kind = 0 then return some p
  ids 1
  skip (vector (projectionAt stop .ownership))
  return none

def valueUse := skip (tag 3) *> ids 1

inductive Ownership where
  | read (dst : Nat) (p : Place)
  | store (p : Place) (src : Nat)
  | copy (dst : Nat) (p : Place)
  | take (dst : Nat) (p : Place)
  | drop (slot : Nat)
  | reg (dst src : Nat)
  | other

def ownershipAt (stop : Nat) : Read Ownership := do
  let kind ← tag 14
  match kind with
  | 0 =>
    let d ← uint
    let p ← access stop
    ids 1
    if let some q := p then return .read d q
  | 1 | 2 =>
    let d ← uint
    if let some p ← access stop then
      return if kind = 1 then .take d p else .copy d p
  | 3 =>
    let d ← uint
    let u ← tag 3
    let x ← uint
    if u ≠ 1 then return .reg d x
  | 4 => ids 1; skip (access stop); flag; maybe
  | 5 => ids 2; maybe
  | 6 => ids 1
  | 7 | 8 =>
    let p ← access stop
    let k ← tag 3
    let x ← uint
    if let some q := p then
      if k ≠ 0 then return .store q x
  | 9 =>
    let p ← access stop
    maybe
    let reuse ← opt uint
    if let some ⟨s,[]⟩ := p then
      if reuse.isNone then return .drop s
  | 10 => valueUse
  | 11 => numbers
  | 12 => ids 1; skip (access stop); ids 1
  | _ => ids 1; skip (access stop); valueUse
  return .other

def buffer (stop : Nat) : Read (Option Place) := do
  if (← tag 2) = 0 then return some (← placeAt stop .bounds)
  ids 1
  skip (vector u64)
  return none

def target : Read Unit := do
  if (← tag 2) = 0 then place else ids 1

def arguments : Read Unit := skip (vector do
  if (← tag 2) = 0 then ids 1 else place
  skip (tag 3))

def readArgument (l : Layout) : Read Bool := do
  let valid ← if (← tag 2) = 0 then do
      pure (l.reg (← uint)).isSome
    else do
      let p ← placeAt l.stop .bounds
      pure ((l.slot p.slot).isSome && (p.path.isEmpty || p.fields))
  return valid && (← tag 3) == 0

def cParam : Read Unit := do
  match ← tag 16 with
  | 0 | 1 => skip (tag 11)
  | 2 => skip (tag 11); flag
  | 3 | 4 | 11 => flag
  | 7 => ids 1
  | 8 | 15 => flag; flag
  | 10 => skip byte
  | 12 => skip byte; skip (tag 3)
  | 13 | 14 => skip (tag 4); flag
  | _ => pure ()

def cRet : Read Unit := do
  match ← tag 7 with
  | 1 | 2 => skip (tag 11)
  | 3 => flag
  | 5 => ids 1
  | 6 => skip (tag 4); flag
  | _ => pure ()

def cSignature : Read Unit := do
  string
  skip (tag 7)
  skip (vector cParam)
  cRet
  flag
  skip (opt byte)
  skip (vector (skip (vector cParam) *> cRet *> maybe *> skip u64 *> skip (opt byte)))
  skip byte
  skip (vector byte)

inductive LayoutQuery where
  | size | align | fieldOffset (field : Nat)

def layoutQuery : Read LayoutQuery := do
  match ← tag 3 with
  | 0 => return .size
  | 1 => return .align
  | _ => return .fieldOffset (← uint)

end Oath.BIR.Generic.V31
