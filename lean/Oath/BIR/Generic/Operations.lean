import Oath.BIR.Generic.Operands

/- The reader gives unsupported payloads one meaning: an open request
   containing the literal instruction. Only a typed, recovered guard has
   editable fields. In particular a byte that looks like a tag inside
   an opaque payload, an IndexMax or an unmatched transfer is ineligible. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

abbrev Decoded := Option (Action × List Span)

def plainOp (a : Action) : Decoded := some (a,[])
def external (r : Read Unit) : Read Decoded := r *> pure none

def constant (l : Layout) : Read Decoded := do
  let d ← uint
  match ← tag 3 with
  | 0 => return plainOp (.literal d 0)
  | 1 =>
    let b ← tag 2
    if (nth l.regs d).bind (nth l.types) = some .boolean then return plainOp (.literal d b)
  | _ =>
    let k ← scalarKind
    let v ← u64
    if let .number t := k then
      if (nth l.regs d).bind (nth l.types) = some k ∧ v < t.modulus then
        return plainOp (.literal d v)
  return none

def arithmeticTag : Nat → Option (Arithmetic × Bounds)
  | 0 => some (.add,.checked) | 27 => some (.add,.proved)
  | 1 => some (.sub,.checked) | 28 => some (.sub,.proved)
  | 2 => some (.mul,.checked) | 29 => some (.mul,.proved)
  | 3 => some (.div,.checked) | 30 => some (.div,.proved)
  | 4 => some (.rem,.checked) | 31 => some (.rem,.proved)
  | 12 => some (.shl,.checked) | 32 => some (.shl,.proved)
  | 13 => some (.shr,.checked) | 33 => some (.shr,.proved)
  | _ => none

def unaryOp (l : Layout) : Read Decoded := do
  let d ← uint
  let ty ← uint
  let first ← position l.stop
  let op ← tag 10
  let stop ← position l.stop
  let x ← uint
  let some (.number t) := nth l.types ty | return none
  if t.signed ∧ (op = 0 ∨ op = 9) ∧ nth l.regs x = some ty ∧ nth l.regs d = some ty then
    let b := if op = 0 then Bounds.checked else .proved
    return some (.guard (.arithmetic d t .neg x x) b,[⟨first,stop,.arithmetic⟩])
  return none

def binaryOp (l : Layout) : Read Decoded := do
  let d ← uint
  let ty ← uint
  let first ← position l.stop
  let op ← tag 37
  let stop ← position l.stop
  let x ← uint
  let y ← uint
  let some (.number t) := nth l.types ty | return none
  if nth l.regs x ≠ some ty ∨ nth l.regs y ≠ some ty then return none
  if 21 ≤ op ∧ op ≤ 26 then
    if (nth l.regs d).bind (nth l.types) = some .boolean then
      return plainOp (.binary d t op x y)
    return none
  if nth l.regs d ≠ some ty then return none
  if let some (a,b) := arithmeticTag op then
    return some (.guard (.arithmetic d t a x y) b,[⟨first,stop,.arithmetic⟩])
  if op matches 5 | 6 | 7 | 9 | 10 | 11 then return plainOp (.binary d t op x y)
  return none

def castOp (l : Layout) : Read Decoded := do
  let d ← uint
  let a ← uint
  let b ← uint
  let k ← tag 10
  let x ← uint
  let some (.number t) := nth l.types a | return none
  let some (.number u) := nth l.types b | return none
  if nth l.regs x ≠ some a ∨ nth l.regs d ≠ some b then return none
  if (k = 0 ∧ t.signed ∧ t.bits < u.bits) ∨ (k = 1 ∧ !t.signed ∧ t.bits < u.bits) ∨
      (k = 2 ∧ u.bits < t.bits) ∨ (k = 9 ∧ t.bits = u.bits) then
    return plainOp (.cast d t u x)
  return none

def loadOp (l : Layout) (own : Option Ownership) : Read Decoded := do
  let d ← uint
  let p ← placeAt l.stop .bounds
  let some (.copy dst q) := own | return none
  if dst ≠ d ∨ p.slot ≠ q.slot then return none
  match p.path,q.path with
  | [],[] => return plainOp (.copy (.reg d) (.slot p.slot) false)
  | [some i],[some j] =>
    if i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = j.mode ∧ l.indexed p.slot i.elem i.reg d then
      return some (.guard (.load d p.slot i.reg) i.mode,[j.span,i.span])
    return none
  | _,_ => return none

def storeOp (l : Layout) : Read Decoded := do
  let p ← placeAt l.stop .bounds
  let v ← uint
  match p.path with
  | [] => return plainOp (.copy (.slot p.slot) (.reg v) false)
  | [some i] =>
    if l.indexed p.slot i.elem i.reg v then
      return some (.guard (.store p.slot i.reg v) i.mode,[i.span])
    return none
  | _ => return none

-- Each arm consumes the entire operand row, even when it emits no
-- precise action. Enum discriminants and options have their own bounds.
def operands (l : Layout) (own : Option Ownership) : Op → Read Decoded
  | .Const => constant l
  | .Copy => do
    let d ← uint
    let x ← uint
    if let some (.reg a b) := own then
      if d = a ∧ x = b then return plainOp (.copy (.reg d) (.reg x) false)
    return none
  | .Unary => unaryOp l
  | .Binary => binaryOp l
  | .Cast => castOp l
  | .MathUnary => external (ids 1 *> skip (tag 11) *> skip (tag 5) *> ids 1)
  | .LaneBinary => external (ids 2 *> skip (tag 37) *> ids 2)
  | .LaneGet => external (ids 4 *> mode)
  | .ContractBegin | .ContractEnd => external (pure ())
  | .UnwindBegin | .UnwindEnd | .MonotonicNs | .WallNs | .TargetLinux | .SiteHere
  | .DropSlot | .ArenaSave | .ArenaRestore | .ArenaEmptySlice | .RtFree | .AtomicFence
  | .CurrentTid | .TargetOs | .RtFreeGuarded | .InterruptTake => external (ids 1)
  | .TraceFail => external flag
  | .PerfCounter => external (ids 1 *> skip (tag 5))
  | .LoadConstDef | .QuoteDef | .TestCheck | .StrLen | .StrFromChar | .StrFromUtf8Unchecked
  | .BufNew | .RtAlloc | .RtStateGet | .RtStateSet | .RtTrap | .RtStrParts | .CellLoad
  | .CellStore | .RtJobParts | .RtSlicePtr | .CpuHas => external (ids 2)
  | .HostIo => external (ids 1 *> skip (tag 10) *> numbers *> ids 1 *> maybe)
  | .MakeStruct | .MakeTuple | .MakeFn => external (ids 2 *> numbers)
  | .MakeArrayRepeat => do
    let d ← uint
    let elem ← uint
    let n ← uint
    let src ← uint
    if nth l.regs src = some elem ∧ (nth l.regs d).bind (nth l.types) = some (.array elem n)
        ∧ ((nth l.types elem).any fun t => t matches .number _ | .boolean) then
      return plainOp (.fill d n src)
    return none
  | .ExtractField => external (ids 3 *> skip u64)
  | .MakeEnum | .ConstructRec => external (ids 3 *> numbers)
  | .BlackBox | .LaneSplat | .ExtractEnumTag | .StrEq | .StrConcat | .RtLoadU8 | .RtLoadU64
  | .RtStoreU8 | .RtStoreU64 | .RtAtomicLoadU64 | .RtAtomicStoreU64 | .Crc32Ieee =>
    external (ids 3)
  | .ExtractEnumField => external (ids 3 *> skip u64 *> ids 1)
  | .TakeRec => external (ids 4 *> skip u64)
  | .ReadRecTag => external (ids 2 *> place)
  | .LoadPlace => loadOp l own
  | .StorePlace => storeOp l
  | .TakeSlot => do
    let d ← uint
    let s ← uint
    if let some (.take a ⟨b,[]⟩) := own then
      if d = a ∧ s = b then return plainOp (.copy (.reg d) (.slot s) true)
    return none
  | .CheckBounds | .StrPush | .BufPush | .BufTruncate | .BufDropFrom =>
    external (place *> ids 1)
  | .StrConst => external (ids 1 *> string)
  | .StrSlice => external (ids 4 *> mode)
  | .StrByte | .BufIntoStr => external (ids 3 *> mode)
  | .LoadLe => external (ids 1 *> flag *> ids 2 *> mode)
  | .StoreLe => external (place *> skip (tag 3) *> ids 2 *> mode)
  | .SliceSub => external (ids 5 *> mode)
  | .BufFilled | .ArenaAllocSlice | .RtMemcmp | .RtAtomicAddI64 | .RtStrFromParts =>
    external (ids 4)
  | .BufLen => external (ids 1 *> buffer)
  | .BufGet => external (ids 1 *> buffer *> ids 1 *> mode *> flag)
  | .BufSet => external (place *> ids 2 *> mode *> flag)
  | .BufPop => external (ids 1 *> place *> mode)
  | .BufCopyBytes => external (place *> ids 1 *> maybe *> ids 2 *> mode)
  | .BufGrowU8 => external (place *> ids 2 *> mode)
  | .BufSlice => external (ids 2 *> place *> ids 2 *> flag *> mode)
  | .BufStrView => external (ids 1 *> place *> ids 2 *> mode)
  | .SliceLen => do
    let d ← uint
    let p ← placeAt l.stop .bounds
    if p.path.isEmpty then return plainOp (.length d p.slot)
    return none
  | .Call | .MakeStackFn | .CallFn => external (ids 2 *> arguments)
  | .CCall => external (ids 1 *> maybe *> cSignature *> arguments)
  | .RtMemcpy | .RtMemmove => external (ids 5)
  | .AtomicLoad => external (ids 1 *> target *> skip (tag 4) *> ids 1)
  | .AtomicStore => external (target *> ids 1 *> skip (tag 4) *> ids 1)
  | .AtomicRmw => external (ids 1 *> target *> ids 1 *> skip (tag 4) *> skip (tag 6) *> ids 1)
  | .AtomicCmpXchg => external (ids 1 *> target *> ids 2 *> skip (tag 4) *> ids 2)
  | .AtomicAddr | .LendPlace => external (ids 1 *> place)
  | .Park => external (skip (tag 3) *> ids 1 *> maybe)
  | .SwapPlaces => external (place *> place)
  | .VolatileZero => external place
  | .RtSliceFromParts => external (ids 2 *> place *> ids 2)
  | .LaneOp => external (maybe *> ids 1 *> skip (tag 20) *> numbers *> skip (opt place) *> mode)
  | .CryptoSha256Blocks => external (place *> ids 1 *> mode)
  | .RtBufFromParts => external (ids 2 *> skip u64 *> ids 3)
  | .TypeSize => external (ids 2 *> skip layoutQuery)
  | .RtCellAddr => external (ids 2 *> flag)
  | .CryptoAesCtrXor => external (ids 1 *> place *> ids 3 *> mode)
  | .CryptoGhashBlocks => external (ids 1 *> place *> ids 2 *> mode)
  | .CryptoSha512Blocks | .CryptoSha1Blocks => external (ids 1 *> place *> ids 1 *> mode)
  | .RtBindBorrow => external (ids 1 *> place *> ids 1)
  | .CarryArith => external (ids 1 *> skip (tag 11) *> flag *> ids 3)
  | .BufPushWithinCap => external (ids 2 *> place *> ids 1)
  | .VolatileLoad | .VolatileStore => external (ids 2 *> skip (tag 4))

def instruction (l : Layout) : Read Instruction := do
  let bytes ← get
  let first := l.stop - bytes.length
  let own ← opt (ownershipAt l.stop)
  let origin ← opt uint
  let some code := nth table (← byte) | failure
  let decoded ← operands l own code
  let stop ← position l.stop
  skip u64
  skip u64
  let recognized := match code with
    | .Copy | .TakeSlot | .LoadPlace => decoded
    | _ => if own.isNone then decoded else none
  let (action,fields) := recognized.getD (.effect (bytes.take (stop-first)),[])
  return ⟨action,origin,l.frame,first,stop,fields⟩

def endBlock (l : Layout) (blocks : Nat) : Read Instruction := do
  let first ← position l.stop
  let targetId := idBelow blocks
  let (action,origin) ← (show Read (Action × Origin) from do
    match ← tag 6 with
    | 0 => return (.jump (← targetId),none)
    | 1 =>
      let a := Action.branch (← uint) (← targetId) (← targetId)
      skip (opt (ids 2))
      return (a,none)
    | 2 =>
      let x ← uint
      skip (tag 11)
      let cases ← vector do return (← u64,← targetId)
      return (.switch x cases (← targetId),none)
    | 3 => return (.ret (← uint),← opt uint)
    | 4 => return (.trap (← tag 15),← opt uint)
    | _ => return (.interrupt,← opt uint))
  return ⟨action,origin,l.frame,first,← position l.stop,[]⟩

end Oath.BIR.Generic.V31
