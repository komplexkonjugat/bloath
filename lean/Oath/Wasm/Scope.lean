import Oath.Wasm.Module

/- Reconstruct the index spaces of this module, including the imported
   prefixes. Scope checking is independent of operand-stack typing. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

namespace Module

def funcImports (m : Module) : List Nat :=
  m.imports.filterMap fun i => match i.kind with | .func t => some t | _ => none

def globalImports (m : Module) : List GlobalType :=
  m.imports.filterMap fun i => match i.kind with | .global t => some t | _ => none

def allTables (m : Module) : List Table :=
  (m.imports.filterMap fun i => match i.kind with | .table t => some t | _ => none) ++ m.tables

def allMemories (m : Module) : List Limits :=
  (m.imports.filterMap fun i => match i.kind with | .memory t => some t | _ => none) ++ m.memories

def allGlobals (m : Module) := m.globalImports ++ m.globals.map Prod.fst
def allFunctions (m : Module) := m.funcImports ++ m.functions

def signatureAt (m : Module) (i : Nat) : Option Signature := do
  lookup m.types (← lookup m.allFunctions i)

def exportOK (m : Module) (e : Export) : Bool :=
  match e.kind with
  | .func => (m.signatureAt e.index).isSome
  | .table => (lookup m.allTables e.index).isSome
  | .memory => (lookup m.allMemories e.index).isSome
  | .global => (lookup m.allGlobals e.index).isSome

def unique : List Export → Bool
  | [] => true
  | e::es => !(es.any (fun x => x.name == e.name)) && unique es

def constant (m : Module) : Instr → Option Val
  | .int32 _ => some .i32
  | .int64 _ => some .i64
  | .float32 _ => some .f32
  | .float64 _ => some .f64
  | .simd 12 (.raw _) => some .v128
  | .refNull t => some t
  | .refFunc i => if (m.signatureAt i).isSome then some .funcRef else none
  | .globalGet i => do
    let g ← lookup m.globalImports i
    guard (!g.writable)
    return g.ty
  | _ => none

def elementOK (m : Module) (e : Element) : Bool :=
  e.items.all (fun x => m.constant x == some e.ty) &&
    match e.mode with
    | .passive | .declared => true
    | .active t off =>
      (lookup m.allTables t).any (fun table => table.elem == e.ty) && m.constant off == some .i32

def dataOK (m : Module) (d : Data) : Bool :=
  match d.mode with
  | .passive => true
  | .declared => false
  | .active i off => (lookup m.allMemories i).isSome && m.constant off == some .i32

def declared (m : Module) (i : Nat) :=
  m.exports.any (fun e => e.kind == .func && e.index == i) ||
  m.globals.any (fun g => g.2 == .refFunc i) ||
  m.elements.any (fun e => e.items.contains (.refFunc i))

def layout (m : Module) : Bool :=
  m.functions.length == m.code.length && m.allMemories.length ≤ 1 &&
  m.dataCount.all (· == m.data.length) && unique m.exports &&
  m.start.all (fun i => m.signatureAt i == some ⟨[],[]⟩)

def declarations (m : Module) : Bool :=
  m.allFunctions.all (fun t => (lookup m.types t).isSome) &&
  m.globals.all (fun g => m.constant g.2 == some g.1.ty) &&
  m.elements.all m.elementOK && m.data.all m.dataOK

end Module

-- Use the current signature to locate the first body-local slot. Even
-- a zero-sized local group consumes its type in the binary format.
def groupType : List (Nat × Val) → Nat → Option Val
  | [],_ => none
  | (n,t)::rest,i => if i < n then some t else groupType rest (i-n)

def localType (sig : Signature) (b : Body) (i : Nat) : Option Val :=
  if i < sig.params.length then lookup sig.params i else groupType b.locals (i-sig.params.length)

inductive Index where
  | type (i : Nat) | func (i : Nat) | slot (i : Nat) | global (i : Nat)
  | memory (i : Nat) | table (i : Nat) | data (i : Nat) | element (i : Nat)

inductive Object where
  | type (t : Signature) | func (t : Signature) | slot (t : Val) | global (g : GlobalType)
  | memory (m : Limits) | table (t : Table) | data (d : Data) | element (e : Element)

def Module.resolve (m : Module) (sig : Signature) (b : Body) : Index → Option Object
  | .type i => .type <$> lookup m.types i
  | .func i => .func <$> m.signatureAt i
  | .slot i => .slot <$> localType sig b i
  | .global i => .global <$> lookup m.allGlobals i
  | .memory i => .memory <$> lookup m.allMemories i
  | .table i => .table <$> lookup m.allTables i
  | .data i => .data <$> lookup m.data i
  | .element i => .element <$> lookup m.elements i

def Instr.indices : Instr → List Index
  | .block (.signature i) | .loop (.signature i) | .branchIf (.signature i) => [.type i]
  | .call i | .refFunc i => [.func i]
  | .indirect t i => [.type t,.table i]
  | .localGet i | .localSet i | .localTee i => [.slot i]
  | .globalGet i | .globalSet i => [.global i]
  | .access .. | .size | .grow | .memoryCopy | .memoryFill
  | .simd _ (.memory _) | .simd _ (.memoryLane ..) => [.memory 0]
  | .memoryInit d => [.data d,.memory 0]
  | .dataDrop d => [.data d]
  | .tableGet i | .tableSet i | .tableSize i | .tableGrow i | .tableFill i => [.table i]
  | .tableInit e i => [.element e,.table i]
  | .elemDrop e => [.element e]
  | .tableCopy i j => [.table i,.table j]
  | _ => []

namespace Module

def compatible (m : Module) : Instr → Bool
  | .globalSet i => (lookup m.allGlobals i).any GlobalType.writable
  | .indirect _ i => (lookup m.allTables i).any (fun t => t.elem == .funcRef)
  | .memoryInit _ | .dataDrop _ => m.dataCount.isSome
  | .tableInit e i => (lookup m.elements e).any fun elem =>
      (lookup m.allTables i).any (fun t => t.elem == elem.ty)
  | .tableCopy i j => (lookup m.allTables i).any fun a =>
      (lookup m.allTables j).any (fun b => a.elem == b.elem)
  | .refFunc i => m.declared i
  | _ => true

def opOK (m : Module) (sig : Signature) (b : Body) (op : Instr) : Bool :=
  m.compatible op && op.indices.all (fun ix => (m.resolve sig b ix).isSome)

def bodyOK (m : Module) (pair : Nat × Body) : Bool :=
  (lookup m.types pair.1).any fun sig =>
    pair.2.locals.foldl (fun n g => n + g.1) sig.params.length < 2^32 &&
      pair.2.ops.all (m.opOK sig pair.2)

def rows (m : Module) := m.functions.zip m.code

def checked (m : Module) : Bool :=
  (m.layout && m.declarations) && (m.exports.all m.exportOK && m.rows.all m.bodyOK)

end Module

def decode (input : Bytes) : Option Module := (parse input).filter Module.checked

variable {input : Bytes} {m : Module}

theorem exact_bytes (ok : decode input = some m) :
    ∃ xs, input = magic ++ xs ∧ Framed 0 {} xs m :=
  parse_exact (Option.filter_eq_some_iff.mp ok).1

theorem checked (ok : decode input = some m) :
    (m.layout = true ∧ m.declarations = true) ∧
    (∀ e ∈ m.exports, m.exportOK e = true) ∧ (∀ r ∈ m.rows, m.bodyOK r = true) := by
  have h : m.checked = true := (Option.filter_eq_some_iff.mp ok).2
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp b
  exact ⟨Bool.and_eq_true_iff.mp a,List.all_eq_true.mp c,List.all_eq_true.mp d⟩

theorem paired (ok : decode input = some m) :
    m.functions.length = m.code.length ∧ m.allMemories.length ≤ 1 := by
  have h := (checked ok).1.1
  unfold Module.layout at h
  simp only [Bool.and_eq_true_iff] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1.1.1,of_decide_eq_true h.1.1.1.2⟩

def Scoped (m : Module) (sig : Signature) (b : Body) :=
  ∀ op ∈ b.ops, m.compatible op = true ∧
    ∀ ix ∈ op.indices, ∃ obj, m.resolve sig b ix = some obj

theorem body_scope {t : Nat} {b : Body} (ok : m.bodyOK (t,b) = true) :
    ∃ sig, lookup m.types t = some sig ∧ Scoped m sig b := by
  unfold Module.bodyOK at ok
  dsimp only at ok
  cases e : lookup m.types t with
  | none => rw [e] at ok; contradiction
  | some sig =>
    rw [e] at ok
    refine ⟨sig,rfl,?_⟩
    intro op mem
    have all : b.ops.all (m.opOK sig b) = true := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨valid,indices⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all op mem)
    exact ⟨valid,fun ix h => Option.isSome_iff_exists.mp (List.all_eq_true.mp indices ix h)⟩

theorem index_closure (ok : decode input = some m) {t : Nat} {b : Body} (row : (t,b) ∈ m.rows) :
    ∃ sig, lookup m.types t = some sig ∧ Scoped m sig b :=
  body_scope ((checked ok).2.2 _ row)

theorem function_index {i : Nat} {sig : Signature} (h : m.signatureAt i = some sig) :
    i < m.allFunctions.length ∧
      ∃ t, lookup m.allFunctions i = some t ∧ t < m.types.length ∧ lookup m.types t = some sig := by
  obtain ⟨t,slot,ty⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨lookup_bound slot,t,slot,lookup_bound ty,ty⟩

theorem calls {sig : Signature} {b : Body} (h : Scoped m sig b) {i : Nat} (op : .call i ∈ b.ops) :
    ∃ callee, m.signatureAt i = some callee := by
  obtain ⟨_,e⟩ := (h _ op).2 (.func i) (.head _)
  exact (Option.map_eq_some_iff.mp e).imp fun _ p => p.1

theorem locals {sig : Signature} {b : Body} (h : Scoped m sig b) {i : Nat} {op : Instr}
    (mem : op ∈ b.ops) (slot : Index.slot i ∈ op.indices) :
    ∃ t, localType sig b i = some t := by
  obtain ⟨_,e⟩ := (h _ mem).2 _ slot
  exact (Option.map_eq_some_iff.mp e).imp fun _ p => p.1

end Oath.Wasm
