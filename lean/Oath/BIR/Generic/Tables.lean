import Oath.BIR.Generic.Rows

/- Linked v31 tables. Type and constant nodes refer only to earlier
   nodes in their own table. Nominal identities are module references
   and can be resolved only after the declarations have been read. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

structure Digest where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def digest : Read Digest := do return ⟨← u64,← u64,← u64,← u64⟩

inductive Reference where
  | callee (symbol : Digest)
  | layout (id : Digest)
  | closure (parent : Digest) (ordinal : Nat)
  | lineage (hi lo : Nat)
  deriving DecidableEq

def reference : Read Reference := do
  match ← tag 4 with
  | 0 => return .callee (← digest)
  | 1 => return .layout (← digest)
  | 2 => return .closure (← digest) (← uint)
  | _ => return .lineage (← u64) (← u64)

def Kind.ordered (prior : Nat) : Kind → Bool
  | .tuple ts => ts.all (· < prior)
  | .array t _ | .slice t | .buffer t | .view t | .mutRef t | .runtimeCell _ t => t < prior
  | .fn ps t | .closure ps t _ => t < prior && ps.all (·.1 < prior)
  | .other => false
  | _ => true

def typeTable : Read (List Kind) := do
  (List.range (← count)).mapM fun i => do
    let t ← typeNode
    guard (t.ordered i)
    return t

abbrev Named := Nat × Bytes
abbrev ConstFields := List (Bytes × Nat)

inductive ConstNode where
  | unit | boolean (value : Bool) | scalar (kind : Kind) (bits : Nat)
  | record (id : Nat) (fields : ConstFields)
  | enumeration (id : Nat) (variant : Bytes) (fields : ConstFields)
  | tuple (items : List Nat) | array (items : List Nat)
  | sliceSummary (len : Nat) | bufSummary (len : Nat) | fnSummary
  | text (value : Bytes) | variantSummary (name : Bytes)

def constNode (prior : Nat) : Read ConstNode := do
  let child := idBelow prior
  let fields := vector do return (← string,← child)
  match ← tag 12 with
  | 0 => return .unit
  | 1 => return .boolean (← bit)
  | 2 => return .scalar (← scalarKind) (← u64)
  | 3 => return .record (← uint) (← fields)
  | 4 => return .enumeration (← uint) (← string) (← fields)
  | 5 => return .tuple (← vector child)
  | 6 => return .array (← vector child)
  | 7 => return .sliceSummary (← u64)
  | 8 => return .bufSummary (← u64)
  | 9 => return .fnSummary
  | 10 => return .text (← string)
  | _ => return .variantSummary (← string)

inductive Representation where
  | normal | c (noPad : Bool) | transparent | tagged (kind : Kind)
  | targetInt (kind : Nat) (signed : Bool) | union

def representation : Read Representation := do
  match ← tag 6 with
  | 0 => return .normal
  | 1 => return .c (← bit)
  | 2 => return .transparent
  | 3 => return .tagged (← scalarKind)
  | 4 => return .targetInt (← tag 4) (← bit)
  | _ => return .union

structure Field where
  name : Bytes
  ty : Nat
  alignment : Nat
  isPrivate : Bool

structure Fields where
  items : List Field
  ranges : List (Option (Nat × Nat))

def Fields.types (f : Fields) := f.items.map Field.ty

def fields (nt : Nat) : Read Fields := do
  let items ← vector do return Field.mk (← string) (← idBelow nt) (← uint) (← bit)
  let ranges ← vector (opt do return (← u64,← u64))
  guard (ranges.isEmpty || ranges.length == items.length)
  return ⟨items,ranges⟩

structure StructDef where
  id : Nat
  fields : Fields
  repr : Representation
  alignment : Nat
  linear : Bool
  interior : Bool
  copy : Bool

structure EnumDef where
  id : Nat
  variants : List (Bytes × Fields)
  group : List Nat
  repr : Representation
  alignment : Nat
  linear : Bool
  copy : Bool

def structDef (nt : Nat) : Read StructDef := do
  return ⟨← uint,← fields nt,← representation,← uint,← bit,← bit,← bit⟩

def enumDef (nt : Nat) : Read EnumDef := do
  let variants := vector do return (← string,← fields nt)
  return ⟨← uint,← variants,← vector uint,← representation,← uint,← bit,← bit⟩

abbrev Nominal := Nat × Option (List Nat)

-- A counted load can deep-copy recursive cells. Recover the v31 Box
-- marker independently of the compiler's ownership walk.
def StructDef.plain (s : StructDef) (types : List Kind) : Bool :=
  let box := s.fields.ranges == [some (16,0xffffffffffffffff)] &&
    s.fields.items.length == 1 && s.fields.types.any (fun t => (nth types t).any (· matches .buffer _))
  !box && !s.linear && !s.interior && !(s.repr matches .union)

def StructDef.layout (types : List Kind) (s : StructDef) : Option (Nat × List Nat) := do
  guard (s.plain types && (s.repr matches .normal))
  return (s.id,s.fields.types)

def EnumDef.plain (e : EnumDef) := e.group.isEmpty && !e.linear
def EnumDef.types (e : EnumDef) := e.variants.flatMap (fun v => v.2.types)

def EnumDef.layout (e : EnumDef) : Option (Nat × EnumLayout) := do
  guard (e.plain && (e.repr matches .normal))
  return (e.id,⟨e.variants.map (fun v => v.2.types),e.copy,e.alignment⟩)

-- Compact C handles may narrow on 32-bit targets, including in an array.
def compactFields (types : List Kind) (ts : List Nat) :=
  ts.any (fun t => (nth types t).any (fun k => k matches .array .. | .record _))

def compactIds (types : List Kind) (structs : List StructDef) (enums : List EnumDef) :=
  let ss := structs.filter (fun s => (s.repr matches .union) ||
    (s.repr matches .c _) && compactFields types s.fields.types)
  let es := enums.filter (fun e => (e.repr matches .c _ | .tagged _) && compactFields types e.types)
  ss.map StructDef.id ++ es.map EnumDef.id

def nominals (types : List Kind) (structs : List StructDef) (enums : List EnumDef) : List Nominal :=
  structs.map (fun s => (s.id,if s.plain types then some s.fields.types else none)) ++
  enums.map (fun e => (e.id,if e.plain then some e.types else none))

-- Only add aggregates after their owned fields have been admitted.
-- Cycles and missing layouts cannot enter this least fixed point.
def plainTypes (types : List Kind) (decls : List Nominal) (drop : Bool := false) : List Bool :=
  let step := fun (known : List Bool) =>
    let ok := fun i => (nth known i).getD false
    types.map fun k => match k with
      | .number _ | .boolean | .unit | .text => true
      | .float w => (FP.ofWidth w).isSome
      | .slice _ => !drop
      | .array t n => (!drop && n == 0) || ok t
      | .buffer t => ok t
      | .tuple ts => ts.all ok
      | .record d | .enumeration d => (decls.lookup d).join.any (fun ts => ts.all ok)
      | _ => false
  let rec close : Nat → List Bool → List Bool
    | 0,seen => seen
    | n+1,seen =>
      let next := step seen
      if next == seen then seen else close n next
  close types.length []

-- Check the reachable part of a baked pool against its declared type.
-- Demand travels backwards from the root; the resulting nodes run in
-- wire order. An unrelated summary in the same pool is immaterial.
structure Pool where
  types : List Kind
  structs : List StructDef
  plain : List Bool
  nodes : List ConstNode

abbrev Demand := List (Nat × Nat)

def Pool.node (p : Pool) (t : Kind) : ConstNode → Option (InitNode × Demand)
  | .unit => do
    guard (t = .unit)
    return (.word 0,[])
  | .boolean b => do
    guard (t = .boolean)
    return (.word b.toNat,[])
  | .scalar k n => do
    guard (t = k ∧ (k matches .number _ | .float _))
    guard (n < 2^(← k.wordWidth))
    return (.word n,[])
  | .text xs => do
    guard (t = .text ∧ validText xs)
    return (.text xs,[])
  | .tuple ids => do
    let .tuple ts := t | none
    guard (ids.length = ts.length)
    return (.make .tuple ids,ids.zip ts)
  | .record id fields => do
    guard (t = .record id)
    let [decl] := p.structs.filter (·.id == id) | none
    let (_,ts) ← decl.layout p.types
    let names := decl.fields.items.map Field.name
    -- Blood resolves named initializers in declaration order, even when
    -- the fields in the pool were written in another order.
    guard (fields.length = names.length ∧ names.Pairwise (· ≠ ·))
    let ids ← names.mapM fun name => fields.lookup name
    return (.make (.record id) ids,ids.zip ts)
  | .array ids => do
    let .array elem n := t | none
    guard (ids.length = n)
    let kind ← nth p.types elem
    guard ((nth p.plain elem).getD false)
    return (.array kind.wordWidth ids,ids.map (·,elem))
  | _ => none

def Pool.collect (p : Pool) (acc : Demand × List (Nat × InitNode)) (entry : ConstNode × Nat) :
    Option (Demand × List (Nat × InitNode)) := do
  let (need,rows) := acc
  let (node,i) := entry
  let some ty := need.lookup i | return acc
  guard ((nth p.plain ty).getD false)
  guard (need.all fun (j,u) => j != i || u == ty)
  let (payload,deps) ← p.node (← nth p.types ty) node
  guard (deps.all (·.1 < i))
  return (deps ++ need.filter (·.1 != i),(i,payload)::rows)

def Pool.compile (p : Pool) (root ty : Nat) : Option Initializer := do
  guard ((nth p.plain ty).getD false)
  let (missing,rows) ← (p.nodes.take (root+1)).zipIdx.reverse.foldlM p.collect ([(root,ty)],[])
  guard missing.isEmpty
  return ⟨root,rows⟩

inductive AbiParam where
  | scalar (kind : Kind) | boolean | enumeration (id : Nat)
  | slice (kind : Kind) | handle (id : Nat) (mutable : Bool)

inductive AbiOut where
  | unit | scalar (kind : Kind) | boolean | enumeration (id : Nat)
  | handle (id : Nat) | buffer (kind : Kind) | text

structure Export where
  key : Nat
  name : Bytes
  cName : Bytes
  params : List (Bytes × AbiParam)
  result : AbiOut
  outNames : Bytes × Bytes

structure AbiPlan where
  namePrefix : Bytes
  exports : List Export
  handles : List Named
  enums : List Named

def names : Read (List Named) := vector do return (← uint,← string)

def abiParam : Read AbiParam := do
  match ← tag 5 with
  | 0 => return .scalar (← scalarKind)
  | 1 => return .boolean
  | 2 => return .enumeration (← uint)
  | 3 => return .slice (← scalarKind)
  | _ => return .handle (← uint) (← bit)

def abiOut : Read AbiOut := do
  match ← tag 7 with
  | 0 => return .unit
  | 1 => return .scalar (← scalarKind)
  | 2 => return .boolean
  | 3 => return .enumeration (← uint)
  | 4 => return .handle (← uint)
  | 5 => return .buffer (← scalarKind)
  | _ => return .text

def abiPlan : Read AbiPlan := do
  let params := vector do return (← string,← abiParam)
  let exports := vector do
    return Export.mk (← uint) (← string) (← string) (← params) (← abiOut) (← string,← string)
  return ⟨← string,← exports,← names,← names⟩

end Oath.BIR.Generic.V31
