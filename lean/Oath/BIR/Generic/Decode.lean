import Oath.BIR.Generic.Link

/- The typed linked v33 reader. Resolve references by definition id,
   independently of physical frame order. Blood's type, dominance and
   ownership verification remain prerequisites for lowering. The batch
   machine uses a projection of this same checked module. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

inductive EntryAbi where
  | program | report | library
  deriving DecidableEq

def entryAbi : Read EntryAbi := do
  match ← tag 3 with
  | 0 => return .program
  | 1 => return .report
  | _ => return .library

inductive ConstValue where
  | value (root : Nat)
  | trap (kind id : Nat) (origin : Origin)
  | failed (message : Bytes)

structure ConstDef where
  id : Nat
  ty : Nat
  init : Function
  root : Option Nat
  blob : Option Digest
  baked : Option ConstValue

def constDef (types : List Kind) (nr np size : Nat) : Read ConstDef := do
  let id ← idBelow nr
  let ty ← idBelow types.length
  let init ← function {types} 0 size
  guard (init.id = id ∧ init.result = ty ∧ init.solved none)
  let root ← opt (idBelow np)
  let blob ← opt digest
  let baked ← opt do
    match ← tag 3 with
    | 0 =>
      let n ← idBelow np
      guard (root.all (· == n))
      return ConstValue.value n
    | 1 => return .trap (← tag 15) (← idBelow nr) (← opt uint)
    | _ => return .failed (← string)
  return ⟨id,ty,init,root,blob,baked⟩

def ConstDef.summary (pool : Pool) (c : ConstDef) : Constant :=
  ⟨c.id,c.ty,do
    let some (.value root) := c.baked | none
    guard (c.blob.isNone && c.root.all (· == root))
    pool.compile root c.ty⟩

structure Module where
  target : Bytes
  abi : EntryAbi
  arenaCapacity : Nat
  entry : Nat
  usesArena : Bool
  usesProcess : Bool
  strings : List Bytes
  refs : List Reference
  types : List Kind
  pool : List ConstNode
  structs : List StructDef
  structOrder : List Nat
  enums : List EnumDef
  enumOrder : List Nat
  consts : List ConstDef
  constOrder : List Nat
  frames : List FunctionFrame
  services : List (Nat × Nat)
  names : List Named
  runtime : List Named
  library : Option AbiPlan

-- A layout digest, symbol hash and quoted lineage have different roles.
-- Even an in-range id must denote the right kind of declaration.
structure Bindings where
  refs : List Reference
  functions : List (Nat × Nat)
  constants : List Nat
  records : List Nat
  enums : List (Nat × EnumDef)

def Module.bindings (m : Module) : Bindings :=
  ⟨m.refs,m.frames.map (fun f => (f.fn.id,f.fn.params.length)),m.consts.map ConstDef.id,
    m.structs.map StructDef.id,m.enums.map (fun e => (e.id,e))⟩

def Bindings.hasFn (b : Bindings) (i : Nat) := (b.functions.lookup i).isSome
def Bindings.hasEnum (b : Bindings) (i : Nat) := (b.enums.lookup i).isSome
def Bindings.nominal (b : Bindings) (i : Nat) := b.records.contains i || b.hasEnum i
def Bindings.hasRef (b : Bindings) (i : Nat) := decide (i < b.refs.length)

def Bindings.covered (b : Bindings) (r : Reference) (i : Nat) : Bool :=
  match r with
  | .callee _ => b.hasFn i || b.constants.contains i
  | .closure .. => b.hasFn i
  | .layout _ => b.nominal i
  | .lineage .. => true

def Bindings.declarations (b : Bindings) : Bool :=
  let fns := b.functions.map Prod.fst
  let layouts := b.records ++ b.enums.map Prod.fst
  decide ((fns ++ b.constants ++ layouts).Pairwise (· ≠ ·)) &&
  fns.all (fun i => (nth b.refs i).any (· matches .callee _ | .closure ..)) &&
  b.constants.all (fun i => (nth b.refs i).any (· matches .callee _)) &&
  layouts.all (fun i => (nth b.refs i).any (· matches .layout _)) &&
  b.refs.zipIdx.all (fun (r,i) => b.covered r i)

def Kind.linked (b : Bindings) : Kind → Bool
  | .record id => b.records.contains id
  | .enumeration id => b.hasEnum id
  | _ => true

def ConstNode.linked (b : Bindings) : ConstNode → Bool
  | .record id _ => b.records.contains id
  | .enumeration id name _ => (b.enums.lookup id).any (fun e => e.variants.any (·.1 == name))
  | _ => true

def CParam.linked (b : Bindings) (nc : Nat) : CParam → Bool
  | .structVal id => b.records.contains id
  | .callback i | .block i _ => i < nc
  | _ => true

def CRet.linked (b : Bindings) : CRet → Bool
  | .structVal id => b.records.contains id
  | _ => true

def CSignature.linked (b : Bindings) (s : CSignature) : Bool :=
  s.params.all (CParam.linked b s.callbacks.length) && s.result.linked b &&
    s.callbacks.all fun c => c.params.all (CParam.linked b 0) && c.result.linked b && c.target.all b.hasFn

def Bindings.variant (b : Bindings) (id k : Nat) : Option Fields := do
  let e ← b.enums.lookup id
  return (← nth e.variants k).2

def Operation.linked (b : Bindings) : Operation → Bool
  | .LoadConstDef _ id | .BufLen _ (.constant id _) | .BufGet _ (.constant id _) .. =>
    b.constants.contains id
  | .QuoteDef _ id => (nth b.refs id).any (· matches .lineage ..)
  | .MakeStruct _ id _ => b.records.contains id
  | .MakeEnum _ id k _ | .ConstructRec _ id k _ => (b.variant id k).isSome
  | .ExtractEnumTag _ id _ | .ReadRecTag _ id _ | .BufPushWithinCap _ id .. => b.hasEnum id
  | .ExtractEnumField _ id k field _ | .TakeRec _ _ id k field =>
    (b.variant id k).any (fun fs => field < fs.items.length)
  -- A dangling id is malformed. A known target with a mismatched
  -- signature is an open request, never a concrete or summarized call.
  | .Call _ id _ => b.hasFn id
  | .MakeFn _ id _ | .MakeStackFn _ id _ => b.hasFn id
  | .CCall _ _ sig _ => sig.linked b
  | .Fork (.openBox _ _ _ cleanup) | .Fork (.publish _ _ _ cleanup) => cleanup.all b.hasFn
  | _ => true

def Wired.linked (b : Bindings) (w : Wired) : Bool :=
  b.hasRef w.key && b.hasFn w.callee && w.levels.all fun l =>
    l.slots.all (fun (a,c) => b.hasRef a && b.hasRef c) &&
      l.states.all (fun s => b.hasRef s.key && b.hasRef s.carrier)

def Function.linked (b : Bindings) (f : Function) : Bool :=
  f.tail.fails.all (fun e => b.hasEnum e.id && e.group.all b.hasEnum) &&
  f.tail.services.all (Wired.linked b) && f.tail.needs.all b.hasRef &&
  f.tail.caps.all (fun c => c.provides.all b.hasRef && c.implements.all b.hasRef) &&
  f.tail.muts.all (fun m => b.hasFn m.1) &&
  f.blocks.all (fun block => block.rows.all fun row => row.op.linked b)

def AbiParam.linked (b : Bindings) : AbiParam → Bool
  | .enumeration id => b.hasEnum id
  | .handle id _ => b.nominal id
  | _ => true

def AbiOut.linked (b : Bindings) : AbiOut → Bool
  | .enumeration id => b.hasEnum id
  | .handle id => b.nominal id
  | _ => true

def AbiPlan.linked (b : Bindings) (p : AbiPlan) : Bool :=
  p.handles.all (fun n => b.nominal n.1) && p.enums.all (fun n => b.hasEnum n.1) &&
    p.exports.all fun e => b.hasFn e.key && e.params.all (fun p => p.2.linked b) && e.result.linked b

def orderedIds (decls order : List Nat) : Bool :=
  decls.length == order.length && decide (order.Pairwise (· ≠ ·)) && order.all decls.contains

def Function.slotCount (f : Function) := f.slots.length * f.blocks.length

def Module.linked (m : Module) : Bool :=
  let b := m.bindings
  b.declarations && b.hasFn m.entry && (nth m.refs m.entry).any (· matches .callee _) &&
    orderedIds b.records m.structOrder && orderedIds (b.enums.map Prod.fst) m.enumOrder &&
    orderedIds b.constants m.constOrder &&
    m.types.all (Kind.linked b) && m.pool.all (ConstNode.linked b) &&
    m.enums.all (fun e => e.group.all b.hasEnum) &&
    m.consts.all (fun c => c.init.linked b) &&
    m.frames.all (fun f => f.effects.isSome && f.fn.linked b) &&
    m.services.all (fun (s,i) => b.hasRef s && b.hasRef i) &&
    m.names.all (fun n => b.hasRef n.1) && m.runtime.all (fun n => b.hasFn n.1) &&
    (m.abi == .library) == m.library.isSome && m.library.all (AbiPlan.linked b) &&
    (m.consts.map (·.init.slotCount)).sum + (m.frames.map (·.fn.slotCount)).sum ≤ maxWireBytes

def header : Read Unit := [66,73,82,1,33].forM expect

def envelope : Read Module := do
  let size := (← get).length
  header
  let platform ← string
  guard (!platform.isEmpty)
  let abi ← entryAbi
  let capacity ← u64
  expect 0 -- unchecked_bounds cannot supply its own authorization
  let entry ← uint
  let arena ← bit
  let process ← bit
  let strings ← vector string
  let refs ← vector reference
  let types ← typeTable
  let pool ← (List.range (← count)).mapM constNode
  let structs ← vector (structDef types.length)
  let structOrder ← vector uint
  let enums ← vector (enumDef types.length)
  let enumOrder ← vector uint
  let consts ← vector (constDef types refs.length pool.length size)
  let constOrder ← vector uint
  let defs ← vector (idBelow refs.length)
  guard ((← count) = defs.length)
  let decls := nominals types structs enums
  let plain := if pool.isEmpty then [] else plainTypes types decls
  let tables : Tables := {
    types, consts := consts.map (ConstDef.summary ⟨types,structs,plain,pool⟩)
    compact := compactIds types structs enums, droppable := plainTypes types decls true
    enums := enums.filterMap EnumDef.layout, records := structs.filterMap (StructDef.layout types) }
  let frames ← defs.zipIdx.mapM fun (id,j) => frameAt size tables id j
  let services ← vector do return (← uint,← uint)
  return ⟨platform,abi,capacity,entry,arena,process,strings,refs,types,pool,structs,structOrder,
    enums,enumOrder,consts,constOrder,frames,services,← names,← names,← opt abiPlan⟩

def decodeModule (bytes : Bytes) : Option Module := do
  let m ← readExact maxWireBytes envelope bytes
  if m.linked then some m else none

def Module.linkCall (m : Module) (l : Layout) (dst g : Nat) (args : List Argument) (bytes : Bytes) :
    Option Action := do
  let some (.callee _) := nth m.refs g | none
  let f ← m.frames.find? (fun frame => frame.fn.id == g)
  f.fn.call l dst args bytes

def Module.lower (m : Module) (l : Layout) (row : Row) : Instruction :=
  let i := row.instruction
  match row.op,row.ownership,i.action with
  | .Call dst g args,none,.effect bytes =>
    {i with action := (m.linkCall l dst g args bytes).getD i.action}
  | _,_,_ => i

def Module.bodies (m : Module) : List Body :=
  let t : Tables := {
    types := m.types, enums := m.enums.filterMap EnumDef.layout
    records := m.structs.filterMap (StructDef.layout m.types), compact := compactIds m.types m.structs m.enums }
  m.frames.map fun f => f.fn.body t (m.lower (f.fn.layout t))

-- Summary projection is separate from the concrete machine. Resolve
-- a linked call only against a smaller, already closed layer.
-- In the absence of independent guard proofs only guard-free bodies can
-- enter that layer. In particular a stock Proved tag is insufficient.
abbrev Summaries := List (Nat × Nat)

def resolveCall (known : Summaries) (i : Instruction) : Instruction :=
  match i.action with
  | .direct d width g args _ =>
    if known.lookup g = some args.length then {i with action := .pureOpaque d width} else i
  | _ => i

def supported (known : Summaries) (i : Instruction) : Bool :=
  match i.action with
  | .direct _ _ g args _ => decide (known.lookup g = some args.length)
  | .simd _ t op _ => t.valid op && i.fields.isEmpty
  | .effect .. | .variantRead .. | .borrow .. | .resize .. | .trap .. | .interrupt
  | .guard _ (.indexMax _) => false
  | _ => true

def Body.closed (b : Body) (known : Summaries) : Bool :=
  b.code.any (fun (_,i) => i.action matches .ret _) &&
    b.code.all (fun (_,i) => supported known i)

def Body.summary (b : Body) (known : Summaries) : Option (Nat × Nat) :=
  if b.closed known && !b.code.any (fun (_,i) => i.action matches .guard ..) then
    b.readArity.map (b.id,·)
  else none

def closeCalls (bodies : List Body) : Nat → Summaries
  | 0 => []
  | fuel+1 =>
    let known := closeCalls bodies fuel
    bodies.filterMap fun b => b.summary known

theorem call_layer (mem : (g,n) ∈ closeCalls bodies (fuel+1)) :
    ∃ b ∈ bodies, b.id = g ∧ b.readArity = some n ∧ b.closed (closeCalls bodies fuel) ∧
      (∀ k i, (k,i) ∈ b.code → ∀ c mode, i.action ≠ .guard c mode) ∧
      (∀ k i, (k,i) ∈ b.code → ∀ d w id args bytes, i.action = .direct d w id args bytes →
        (closeCalls bodies fuel).lookup id = some args.length) := by
  obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp mem
  unfold Body.summary at eq
  split at eq
  · next valid =>
      obtain ⟨ok,noGuard⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨arity,ha,pair⟩ := Option.map_eq_some_iff.mp eq
      cases pair
      refine ⟨b,hb,rfl,ha,ok,?_,?_⟩
      · intro k i hi c mode guard
        have h : b.code.any (fun (_,j) => j.action matches .guard ..) = true :=
          List.any_eq_true.mpr ⟨(k,i),hi,by simp [guard]⟩
        rw [h] at noGuard
        contradiction
      · intro k i hi d w id args bytes call
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (k,i) hi
        change supported _ i = true at h
        simp only [supported,call] at h
        exact of_decide_eq_true h
  · contradiction

theorem call_refused {args : List Binding} (absent : known.lookup g ≠ some args.length) :
    (resolveCall known {action := .direct d w g args bytes}).action = .direct d w g args bytes := by
  simp [resolveCall,absent]

-- Only walk edges reachable from the selected root. A missing body
-- contributes no summary; a back edge to the root cannot be discharged.
def descendants (bodies : List Body) (entry : Nat) : List Body :=
  let rec walk : Nat → List Nat → List Nat → List Nat
    | 0,_,seen => seen
    | _+1,[],seen => seen
    | fuel+1,front,seen =>
      let next := bodies.flatMap fun b =>
        if front.contains b.id then b.code.filterMap fun (_,i) =>
          match i.action with
          | .direct _ _ g _ _ => if seen.contains g then none else some g
          | _ => none
        else []
      walk fuel next (next ++ seen)
  let seen := walk bodies.length [entry] [entry]
  bodies.filter fun b => b.id != entry && seen.contains b.id

structure Image where
  target : List Nat
  abi : Nat
  entry : Nat
  frames : List Range
  code : Code
  enumInput : Option EnumInput
  deriving DecidableEq

def Module.eligible (m : Module) : List Body :=
  (descendants m.bodies m.entry).filter (fun b => (nth m.refs b.id).any (· matches .callee _))

def Module.image (m : Module) : Image :=
  let bodies := m.bodies
  let input := (bodies.find? (fun b => b.id == m.entry)).bind Body.enumInput
  ⟨m.target,m.abi.ctorIdx,m.entry,m.frames.map FunctionFrame.range,bodies.flatMap Body.code,input⟩

def decode (bytes : Bytes) : Option Image := (decodeModule bytes).map Module.image

theorem decode_linked (ok : decode bytes = some image) :
    ∃ m, readExact maxWireBytes envelope bytes = some m ∧ m.linked ∧ m.image = image := by
  obtain ⟨m,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold decodeModule at h
  obtain ⟨a,ha,eq⟩ := Option.bind_eq_some_iff.mp h
  split at eq
  · next valid => exact ⟨a,ha,valid,congrArg Module.image (Option.some.inj eq)⟩
  · contradiction

end Oath.BIR.Generic.V31
