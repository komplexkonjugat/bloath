import Oath.BIR.Generic.Operations

/- A structural reader for the linked v33 envelope, independent of the
   producer's offsets. The input is a consumer-selected, verified BIR
   module. This reader checks framing and resolves operands for the
   operational model; Blood's typing and ownership verification remain
   prerequisites for lowering. Non-executable tables are immutable bytes. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

def reference : Read Bool := do
  let k ← tag 4
  match k with
  | 0 | 1 => skip (many 4 u64)
  | 2 => skip (many 4 u64); ids 1
  | _ => skip (many 2 u64)
  return k == 0

def baked : Read Baked := do
  match ← tag 12 with
  | 0 => return .literal .unit 0
  | 1 => return .literal .boolean (← tag 2)
  | 2 => return .literal (← scalarKind) (← u64)
  | 3 =>
    let id ← uint
    skip (vector (string *> ids 1))
    return .data (.record id)
  | 4 =>
    let id ← uint
    string
    skip (vector (string *> ids 1))
    return .data (.enumeration id)
  | 5 => return .product (← vector uint).length
  | 6 => return .items (← vector uint).length
  | 7 | 8 => skip u64
  | 10 => string; return .data .text
  | 11 => string
  | _ => pure ()
  return .unsupported

def reprKind : Read Nat := do
  let k ← tag 6
  match k with
  | 1 => flag
  | 3 => skip (tag 11)
  | 4 => skip (tag 4); flag
  | _ => pure ()
  return k

-- A counted load can deep-copy recursive cells. Recover the type graph
-- and the Box marker independently of the compiler's ownership walk.
def fields : Read (List Nat × Bool) := do
  let ts ← vector do
    string
    let ty ← uint
    ids 1
    flag
    return ty
  let ranges ← vector (opt do return (← u64,← u64))
  return (ts,ranges == [some (16,0xffffffffffffffff)])

abbrev Nominal := Nat × Option (List Nat)

-- Compact C handles may narrow on 32-bit targets, including in an
-- array. Exclude a potentially narrowing constructor or field store.
def compactFields (types : List Kind) (ts : List Nat) :=
  ts.any (fun t => (nth types t).any (fun k => k matches .array .. | .record _))

def structDef (types : List Kind) : Read ((Nominal × Bool) × Option (Nat × List Nat)) := do
  let id ← uint
  let (ts,marker) ← fields
  let repr ← reprKind
  ids 1
  let linear ← tag 2
  let interior ← tag 2
  flag
  let box := marker && ts.length == 1 && ts.any (fun t => (nth types t).any (fun k => k matches .buffer _))
  let compact := repr == 5 || repr == 1 && compactFields types ts
  let plain := !box && linear == 0 && interior == 0 && repr != 5
  let layout := if plain && repr == 0 then some (id,ts) else none
  return (((id,if plain then some ts else none),compact),layout)

def enumDef (types : List Kind) : Read ((Nominal × Bool) × Option (Nat × EnumLayout)) := do
  let id ← uint
  let variants ← vector (string *> fields)
  let group ← vector uint
  let repr ← reprKind
  let alignment ← uint
  let linear ← tag 2
  let copy ← tag 2
  let ts := variants.flatMap Prod.fst
  let compact := (repr == 1 || repr == 3) && compactFields types ts
  let plain := group.isEmpty && linear == 0
  let layout := if plain && repr == 0 then some (id,EnumLayout.mk (variants.map Prod.fst) (copy == 1) alignment) else none
  return (((id,if plain then some ts else none),compact),layout)

-- Only add aggregates after their owned fields have been admitted.
-- Cycles and missing layouts cannot enter this least fixed point.
def plainTypes (types : List Kind) (nominals : List Nominal) (drop : Bool := false) : List Bool :=
  let step := fun (known : List Bool) =>
    let ok := fun i => (nth known i).getD false
    types.map fun k => match k with
      | .number _ | .boolean | .unit | .float _ | .text => true
      | .slice _ => !drop
      | .array t n => (!drop && n == 0) || ok t
      | .buffer t => ok t
      | .tuple ts => ts.all ok
      | .record d | .enumeration d => (nominals.lookup d).join.any (fun ts => ts.all ok)
      | .floatLanes .. | .other => false
  let rec close : Nat → List Bool → List Bool
    | 0,seen => seen
    | n+1,seen =>
      let next := step seen
      if next == seen then seen else close n next
  close types.length []

-- BirSlotOwn occurs in both slot declarations and the frame plan.
-- v33 removes CellDrop (3). BirRegOwn still has four constructors.
def slotOwn : Read Nat := do
  let k ← tag 3
  if k = 1 then ids 1
  return k

def regOwn : Read Unit := do
  if (← tag 4) = 2 then ids 1

def slotType (nt j : Nat) : Read (Nat × Nat × Bool) := do
  guard ((← uint) = j)
  string
  let t ← idBelow nt
  let kind ← tag 6
  maybe
  let own ← slotOwn
  flag
  return (t,kind,kind < 2 && (own == 0 || own == 2))

def wired : Read Unit := do
  ids 2
  skip (vector do
    skip (vector (ids 2))
    skip (vector (ids 3 *> skip (tag 3) *> place)))

def mutStep : Read Unit := do
  if (← tag 2) = 1 then ids 1
  skip u64

def tailFields : Read Bool := do
  let arena ← tag 2
  let fails ← opt (enumDef [])
  let services ← vector wired
  let needs ← vector uint
  let caps ← vector (u64 *> numbers *> maybe)
  let muts ← vector (ids 1 *> vector (vector (vector mutStep)))
  skip (opt string)
  skip byte
  flag
  skip (uint 65535)
  expect 1 -- ForkRole.Ordinary
  return arena == 0 && fails.isNone && services.isEmpty && needs.isEmpty &&
    caps.isEmpty && muts.all List.isEmpty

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

inductive EnumRole where
  | borrowed | copied | body | invalid

-- Blood uses ParamValue (2) and Local (0) for a by-value scrutinee,
-- and a Temp (1) for the borrowed form. Never copy a variant payload.
def EnumRole.entry (layout : EnumLayout) (param saved : Nat) : EnumRole → Bool
  | .borrowed => saved == 1
  | .copied => param == 2 && saved == 0 && layout.copy && layout.alignment == 0 &&
      !layout.variants.isEmpty && layout.variants.all List.isEmpty
  | _ => false

structure Block where
  body : List Instruction
  term : Instruction
  enumRole : EnumRole

def blockAt (l : Layout) (nb j : Nat) : Read Block := do
  guard ((← uint) = j)
  string
  let rows ← vector (instruction l)
  let term ← endBlock l nb
  maybe
  -- The two loads must agree before erasure to the same copy action.
  let role : EnumRole := if j = 0 then
    match rows with
    | [(_, .LoadPlace, some (.read ..)), (_, .StorePlace, none),
       (_, .LoadPlace, some (.read ..)), (_, .ExtractEnumTag, none)] => .borrowed
    | [(_, .LoadPlace, some (.copy ..)), (_, .StorePlace, none),
       (_, .LoadPlace, some (.copy ..)), (_, .ExtractEnumTag, none)] => .copied
    | _ => .invalid
  else if rows.any fun (_,op,_) => op matches .Call | .ExtractEnumField then .invalid else .body
  return ⟨rows.map Prod.fst,term,role⟩

-- Slot, nominal definition and all variant arities for a single
-- read-only parameter. Obtain these from the actual v33 tables.
abbrev EnumInput := Nat × Nat × List Nat

structure Function where
  id : Nat
  dims : Dimensions
  blocks : List Block
  readArity : Option Nat
  enumInput : Option EnumInput

def function (types : List Kind) (frame stop : Nat) (consts : List Constant := [])
    (compact : List Nat := []) (droppable : List Bool := []) (enums : EnumLayouts := [])
    (records : RecordLayouts := []) : Read Function := do
  let dims ← opt counted
  let id ← uint
  skip (many 4 flag)
  let budget ← opt (many 3 (opt u64) *> flag)
  skip (opt flag)
  let params ← vector do
    string
    return (← uint,← idBelow types.length,← tag 3)
  skip (idBelow types.length)
  let slots ← (List.range (← count)).mapM (slotType types.length)
  let regs ← vector (idBelow types.length)
  let drops := slots.zipIdx.filterMap fun ((t,_,localSlot),j) =>
    if localSlot && (nth droppable t).getD false then some j else none
  let l := Layout.mk types (slots.map Prod.fst) regs frame stop consts compact drops enums records
  let nb ← count
  let blocks ← (List.range nb).mapM (blockAt l nb)
  let actual := Dimensions.mk regs.length slots.length (blocks.map (·.body.length))
  guard (dims.all (· == actual))
  let clean ← tailFields
  let arity := if clean && budget.isNone && params.all (·.2.2 == 0) then some params.length else none
  let input : Option EnumInput := do
    guard (arity = some 1)
    let [(slot,ty,_)] := params | none
    let (paramTy,param,_) ← nth slots slot
    guard (paramTy = ty)
    let .enumeration decl ← l.slot slot | none
    let layout ← enums.lookup decl
    let b::rest := blocks | none
    guard (rest.all (fun r => r.enumRole matches .body) && blocks.any fun r => r.term.action matches .ret _)
    let [a,u,r,_] := b.body | none
    let .copy (.reg x) .. := a.action | none
    let .copy (.slot tmp) .. := u.action | none
    let .copy (.reg y) .. := r.action | none
    let (t,saved,_) ← nth slots tmp
    guard (b.enumRole.entry layout param saved)
    guard (t = ty ∧ nth regs x = some ty ∧ nth regs y = some ty)
    return (slot,decl,layout.variants.map List.length)
  return ⟨id,actual,blocks,arity,input⟩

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

structure Body where
  id : Nat
  readArity : Option Nat
  code : Code
  enumInput : Option EnumInput := none

def packedFunction (types : List Kind) (consts : List Constant) (compact : List Nat)
    (droppable : List Bool) (enums : EnumLayouts) (records : RecordLayouts) (id frame stop : Nat) : Read Body := do
  expect 178
  let f ← function types frame stop consts compact droppable enums records
  guard (f.id = id)
  skip (opt (frameEffects f))
  let code : Code := f.blocks.zipIdx.flatMap fun (b,j) =>
    (b.body ++ [b.term]).zipIdx.map fun (i,pc) => (⟨id,j,pc⟩,i)
  return ⟨id,f.readArity,code,f.enumInput⟩

def constDef (types : List Kind) (plain : List Bool) (pool : List Baked) (size : Nat) : Read Constant := do
  let id ← uint
  let ty ← uint
  skip (function types 0 size)
  let root ← opt uint
  let blob ← opt (many 4 u64)
  let row ← opt do
    match ← tag 3 with
    | 0 =>
      let n ← uint
      if blob.isNone && root.all (· == n) && (nth plain ty).getD false then
        return (nth pool n).getD Baked.unsupported
    | 1 => skip (tag 15); ids 1; maybe
    | _ => string
    return Baked.unsupported
  return ⟨id,ty,row.getD .unsupported⟩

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

def frameAt (size : Nat) (types : List Kind) (consts : List Constant) (compact : List Nat)
    (droppable : List Bool) (enums : EnumLayouts) (records : RecordLayouts) (id frame : Nat) : Read (Range × Body) := do
  let n ← count
  let bytes ← get
  let first := size - bytes.length
  let stop := first+n
  let some (p,[]) := (packedFunction types consts compact droppable enums records id frame stop).run (bytes.take n) | failure
  set (bytes.drop n)
  return (⟨id,first,stop⟩,p)

-- A raw direct instruction has the full open-request semantics. Resolve
-- it only against a smaller, already closed layer of the same image.
-- In the absence of independent guard proofs only guard-free bodies can
-- enter that layer. In particular a stock Proved tag is insufficient.
abbrev Summaries := List (Nat × Nat)

def resolveCall (known : Summaries) (i : Instruction) : Instruction :=
  match i.action with
  | .direct d width g n _ =>
    if known.lookup g = some n then {i with action := .pureOpaque d width} else i
  | _ => i

def supported (known : Summaries) (i : Instruction) : Bool :=
  match i.action with
  | .direct _ _ g n _ => decide (known.lookup g = some n)
  | .effect .. | .variantRead .. | .borrow .. | .trap .. | .interrupt | .guard _ (.indexMax _) => false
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
      (∀ k i, (k,i) ∈ b.code → ∀ d w id arity bytes, i.action = .direct d w id arity bytes →
        (closeCalls bodies fuel).lookup id = some arity) := by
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
      · intro k i hi d w id arity bytes call
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (k,i) hi
        change supported _ i = true at h
        simp only [supported,call] at h
        exact of_decide_eq_true h
  · contradiction

theorem call_refused (absent : known.lookup g ≠ some n) :
    (resolveCall known {action := .direct d w g n bytes}).action = .direct d w g n bytes := by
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

def envelope : Read Image := do
  let size := (← get).length
  [66,73,82,1,33].forM expect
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
  let pool ← vector baked
  let structs ← vector (structDef types)
  numbers
  let enums ← vector (enumDef types)
  numbers
  let rows := structs.map Prod.fst ++ enums.map Prod.fst
  let records := structs.filterMap Prod.snd
  let layouts := enums.filterMap Prod.snd
  let compact := (rows.filter Prod.snd).map (fun r => r.1.1)
  let plain := if pool.isEmpty then [] else plainTypes types (rows.map Prod.fst)
  let droppable := plainTypes types (rows.map Prod.fst) true
  let consts ← vector (constDef types plain pool size)
  numbers
  let defs ← vector (idBelow refs.length)
  guard (defs.Pairwise (· ≠ ·))
  guard ((← count) = defs.length)
  let frames ← defs.zipIdx.mapM fun (id,j) => frameAt size types consts compact droppable layouts records id j
  skip (vector (ids 2))
  names
  names
  skip (opt abiPlan)
  let bodies := frames.map Prod.snd
  let eligible := (descendants bodies entry).filter (fun b => (nth refs b.id).getD false)
  let known := closeCalls eligible eligible.length
  let code := bodies.flatMap fun b =>
    if b.id = entry || eligible.any (fun x => x.id == b.id) then
      b.code.map fun (k,i) => (k,resolveCall known i)
    else b.code
  let input := (bodies.find? (fun b => b.id == entry)).bind Body.enumInput
  return ⟨platform,abi,entry,frames.map Prod.fst,code,input⟩

def decode (bytes : List Nat) : Option Image := do
  let (p,[]) ← envelope.run bytes | none
  return p

end Oath.BIR.Generic.V31
