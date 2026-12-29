import Oath.Wasm.Instructions

namespace Oath.Wasm
set_option backward.match.sparseCases false

structure Signature where
  params : List Val
  results : List Val
  deriving DecidableEq

structure Limits where
  lower : Nat
  upper : Option Nat
  deriving DecidableEq

structure Table where
  elem : Val
  limits : Limits
  deriving DecidableEq

structure GlobalType where
  ty : Val
  writable : Bool
  deriving DecidableEq

inductive ImportKind where
  | func (type : Nat)
  | table (desc : Table)
  | memory (limits : Limits)
  | global (desc : GlobalType)

structure Import where
  owner : Bytes
  field : Bytes
  kind : ImportKind

inductive ExportKind where
  | func | table | memory | global
  deriving DecidableEq

structure Export where
  name : Bytes
  kind : ExportKind
  index : Nat

inductive Mode where
  | passive
  | declared
  | active (index : Nat) (offset : Instr)

structure Element where
  mode : Mode
  ty : Val
  items : List Instr

structure Data where
  mode : Mode
  bytes : Bytes

-- Locals stay run-length encoded even for declarations near the u32
-- limit. The parameter prefix comes from the particular function type.
structure Body where
  locals : List (Nat × Val)
  ops : List Instr
  deriving DecidableEq

structure Module where
  types : List Signature := []
  imports : List Import := []
  functions : List Nat := []
  tables : List Table := []
  memories : List Limits := []
  globals : List (GlobalType × Instr) := []
  exports : List Export := []
  start : Option Nat := none
  elements : List Element := []
  dataCount : Option Nat := none
  code : List Body := []
  data : List Data := []

def signature : Read Signature := do
  expect 0x60
  return ⟨← vec valueType,← vec valueType⟩

def limits (cap : Nat) : Read Limits := do
  let flag ← byte
  guard (flag ≤ 1)
  let lo ← u32
  guard (lo ≤ cap)
  if flag = 0 then return ⟨lo,none⟩
  let hi ← u32
  guard (lo ≤ hi ∧ hi ≤ cap)
  return ⟨lo,some hi⟩

def table : Read Table := do return ⟨← refType,← limits 0xffffffff⟩
def memory := limits 65536

def globalType : Read GlobalType := do
  let ty ← valueType
  let mutability ← byte
  guard (mutability ≤ 1)
  return ⟨ty,mutability == 1⟩

def importKind : Read ImportKind := do
  match ← byte with
  | 0 => return .func (← u32)
  | 1 => return .table (← table)
  | 2 => return .memory (← memory)
  | 3 => return .global (← globalType)
  | _ => failure

def readImport : Read Import := do return ⟨← name,← name,← importKind⟩

def exportKind : Read ExportKind := do
  match ← byte with
  | 0 => return .func
  | 1 => return .table
  | 2 => return .memory
  | 3 => return .global
  | _ => failure

def readExport : Read Export := do return ⟨← name,← exportKind,← u32⟩

-- Core constant expressions have one producer. Its type and any
-- imported global or function are checked once all declarations exist.
def initializer : Read Instr := do
  let op ← instruction
  expect 0x0b
  return op

def global : Read (GlobalType × Instr) := do return (← globalType,← initializer)

def element : Read Element := do
  let flag ← u32
  guard (flag < 8)
  let mode ← match flag % 4 with
    | 0 => pure (Mode.active 0 (← initializer))
    | 1 => pure Mode.passive
    | 2 => pure (Mode.active (← u32) (← initializer))
    | _ => pure Mode.declared
  if flag < 4 then
    if flag ≠ 0 then expect 0
    let indices ← vec u32
    return ⟨mode,.funcRef,indices.map Instr.refFunc⟩
  let ty ← if flag = 4 then pure Val.funcRef else refType
  return ⟨mode,ty,← vec initializer⟩

def dataSegment : Read Data := do
  let mode ← match ← u32 with
    | 0 => pure (Mode.active 0 (← initializer))
    | 1 => pure Mode.passive
    | 2 => pure (Mode.active (← u32) (← initializer))
    | _ => failure
  return ⟨mode,← blob⟩

def body : Read Body := do
  let groups ← vec (do return (← u32,← valueType))
  return ⟨groups,← expression⟩

def functionBody : Read Body := fun input => do
  let (n,rest) ← u32 input
  frame n body rest

theorem body_exact {bytes rest : Bytes} {b : Body} (h : functionBody bytes = some (b,rest)) :
    ∃ payload, u32 bytes = some (payload.length,payload ++ rest) ∧ body payload = some (b,[]) := by
  obtain ⟨⟨n,tail⟩,len,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨payload,rfl,rfl,exactBody⟩ := frame_exact ok
  exact ⟨payload,len,exactBody⟩

def readSection (id : Nat) (m : Module) : Read Module := do
  match id with
  | 0 =>
    let _ ← name
    set ([] : Bytes)
    return m
  | 1 => return {m with types := ← vec signature}
  | 2 => return {m with imports := ← vec readImport}
  | 3 => return {m with functions := ← vec u32}
  | 4 => return {m with tables := ← vec table}
  | 5 => return {m with memories := ← vec memory}
  | 6 => return {m with globals := ← vec global}
  | 7 => return {m with exports := ← vec readExport}
  | 8 => return {m with start := some (← u32)}
  | 9 => return {m with elements := ← vec element}
  | 10 => return {m with code := ← vec functionBody}
  | 11 => return {m with data := ← vec dataSegment}
  | 12 => return {m with dataCount := some (← u32)}
  | _ => failure

-- Data count precedes code. A custom section can occur anywhere and
-- leaves the order of the surrounding standard sections unchanged.
def order (prev id : Nat) : Option Nat :=
  let k := if id = 12 then 10 else if id ≥ 10 then id+1 else id
  if id = 0 then some prev else if id ≤ 12 && prev < k then some k else none

def sections : Nat → Nat → Module → Bytes → Option Module
  | 0,_,_,_ => none
  | _+1,_,m,[] => some m
  | fuel+1,prev,m,id::rest => do
    let next ← order prev id
    let (n,xs) ← u32 rest
    let (m',tail) ← frame n (readSection id m) xs
    sections fuel next m' tail

def magic : Bytes := [0,0x61,0x73,0x6d,1,0,0,0]

def parse (input : Bytes) : Option Module := do
  let (head,xs) ← fixed 8 input
  if head = magic then sections (xs.length+1) 0 {} xs else none

/-- Every section occupies exactly its declared payload. The last
    section must leave the empty suffix; only custom payloads are opaque. -/
inductive Framed : Nat → Module → Bytes → Module → Prop where
  | done : Framed prev m [] m
  | more {id : Nat} {payload : Bytes} :
      order prev id = some next →
      u32 rest = some (payload.length,payload ++ tail) →
      readSection id m payload = some (m',[]) →
      Framed next m' tail out → Framed prev m (id::rest) out

theorem sections_exact {fuel prev : Nat} {m out : Module} {xs : Bytes}
    (h : sections fuel prev m xs = some out) : Framed prev m xs out := by
  induction fuel generalizing prev m xs with
  | zero => contradiction
  | succ fuel ih =>
    cases xs with
    | nil => cases h; exact .done
    | cons id rest =>
      rw [sections] at h
      obtain ⟨next,ord,afterId⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨n,xs⟩,len,afterLen⟩ := Option.bind_eq_some_iff.mp afterId
      obtain ⟨⟨m',tail⟩,ok,afterFrame⟩ := Option.bind_eq_some_iff.mp afterLen
      obtain ⟨payload,rfl,rfl,read⟩ := frame_exact ok
      exact .more ord len read (ih afterFrame)

theorem parse_exact {input : Bytes} {m : Module} (h : parse input = some m) :
    ∃ xs, input = magic ++ xs ∧ Framed 0 {} xs m := by
  obtain ⟨⟨head,xs⟩,e,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next eq =>
    subst head
    exact ⟨xs,(fixed_exact e).1,sections_exact h⟩
  · contradiction

end Oath.Wasm
