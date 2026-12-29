import Oath.Wasm.Scope

/- A closed entry binds the exported definition and every required body
   to this final module. Imported functions are legal declarations, but
   cannot supply a missing body in a closed entry. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

structure Definition where
  index : Nat
  typeIndex : Nat
  sig : Signature
  body : Body
  deriving DecidableEq

structure Entry where
  root : Nat
  members : List Definition
  deriving DecidableEq

def Module.exported (m : Module) (key : Bytes) : Option Nat := do
  let e ← m.exports.find? (fun row => row.name == key && row.kind == .func)
  return e.index

def Module.definition (m : Module) (i : Nat) : Option Definition :=
  if i < m.funcImports.length then none else do
    let (t,b) ← lookup m.rows (i-m.funcImports.length)
    let sig ← lookup m.types t
    return ⟨i,t,sig,b⟩

-- A table can change. Overapproximate indirect calls by every function
-- of the requested signature, including duplicate type declarations.
-- Dynamic table contents still require an execution-time check.
def Module.targets (m : Module) : Instr → List Nat
  | .call i | .refFunc i => [i]
  | .indirect t _ =>
    (List.range m.allFunctions.length).filter fun i => m.signatureAt i == lookup m.types t
  | _ => []

def contains (fs : List Definition) (i : Nat) := fs.any (fun f => f.index == i)

def enqueue (seen : List Definition) (pending : List Nat) (i : Nat) :=
  if contains seen i || pending.contains i then pending else i::pending

-- Spend one unit per newly visited definition. A recursive call already
-- has a binding when its own outgoing edges are added to the work list.
def Module.visit (m : Module) : Nat → List Nat → List Definition → Option (List Definition)
  | _,[],seen => some seen.reverse
  | 0,_::_,_ => none
  | fuel+1,i::rest,seen => do
    let f ← m.definition i
    let seen := f::seen
    let todo := f.body.ops.foldl (fun pending op => (m.targets op).foldl (enqueue seen) pending) rest
    m.visit fuel todo seen

def Entry.valid (m : Module) (key : Bytes) (e : Entry) : Bool :=
  (decide (m.exported key = some e.root) && contains e.members e.root &&
    m.start.all (contains e.members)) &&
  e.members.all (fun f => decide (m.definition f.index = some f) &&
    f.body.ops.all (fun op => (m.targets op).all (contains e.members)))

def Module.entry (m : Module) (key : Bytes) : Option Entry := do
  let root ← m.exported key
  let pending := m.start.elim [root] (enqueue [] [root])
  let members ← m.visit m.functions.length pending []
  return ⟨root,members⟩

def readEntry (input key : Bytes) : Option Entry := do
  let m ← decode input
  (m.entry key).filter (Entry.valid m key)

-- Consumer-supplied bindings include the type numbers, parameter types,
-- local groups and instructions. A changed call or local can still be
-- in bounds while designating a different subject.
def checkEntry (input key : Bytes) (expected : Entry) : Bool :=
  decide (readEntry input key = some expected)

theorem lookup_mem {xs : List α} {i : Nat} {x : α} (h : lookup xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons _ xs ih =>
    cases i with
    | zero => cases h; exact .head _
    | succ i => exact .tail _ (ih h)

variable {input key : Bytes} {m : Module} {e : Entry}

theorem definition_scope {i : Nat} {f : Definition} (ok : decode input = some m)
    (found : m.definition i = some f) :
    m.funcImports.length ≤ i ∧ f.index = i ∧
      lookup m.rows (i-m.funcImports.length) = some (f.typeIndex,f.body) ∧
      lookup m.types f.typeIndex = some f.sig ∧ Scoped m f.sig f.body := by
  unfold Module.definition at found
  split at found
  · contradiction
  · next le =>
    obtain ⟨⟨t,b⟩,row,afterRow⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨sig,ty,h⟩ := Option.bind_eq_some_iff.mp afterRow
    cases h
    obtain ⟨_,eq,scope⟩ := index_closure ok (lookup_mem row)
    cases Option.some.inj (ty.symm.trans eq)
    exact ⟨Nat.le_of_not_lt le,rfl,row,ty,scope⟩

def Entry.Binds (e : Entry) (i : Nat) := ∃ f ∈ e.members, f.index = i

theorem member {i : Nat} (h : contains e.members i = true) : e.Binds i := by
  obtain ⟨f,mem,eq⟩ := List.any_eq_true.mp h
  exact ⟨f,mem,Nat.eq_of_beq_eq_true eq⟩

def Entry.Closed (e : Entry) (m : Module) (key : Bytes) :=
  m.exported key = some e.root ∧ e.Binds e.root ∧ (∀ i, m.start = some i → e.Binds i) ∧
  ∀ f ∈ e.members, m.definition f.index = some f ∧ Scoped m f.sig f.body ∧
    ∀ op ∈ f.body.ops, ∀ i ∈ m.targets op, e.Binds i

theorem entry_closure (h : readEntry input key = some e) :
    ∃ m, decode input = some m ∧ e.Closed m key := by
  obtain ⟨m,ok,accept⟩ := Option.bind_eq_some_iff.mp h
  have valid : e.valid m key = true := (Option.filter_eq_some_iff.mp accept).2
  obtain ⟨roots,all⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨exported,start⟩ := Bool.and_eq_true_iff.mp roots
  obtain ⟨root,mem⟩ := Bool.and_eq_true_iff.mp exported
  refine ⟨m,ok,of_decide_eq_true root,member mem,
    fun i hi => member ((Option.all_eq_true ..).mp start i hi),?_⟩
  intro f hf
  obtain ⟨found,edges⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all f hf)
  have actual : m.definition f.index = some f := of_decide_eq_true found
  refine ⟨actual,(definition_scope ok actual).2.2.2.2,?_⟩
  intro op hop i hi
  exact member (List.all_eq_true.mp (List.all_eq_true.mp edges op hop) i hi)

theorem bound_entry (h : checkEntry input key e = true) :
    ∃ m, decode input = some m ∧ e.Closed m key :=
  entry_closure (of_decide_eq_true h)

theorem shifted {expected : Entry} (actual : readEntry input key = some e)
    (changed : e ≠ expected) : checkEntry input key expected = false :=
  decide_eq_false fun h => changed (Option.some.inj (actual.symm.trans h))

end Oath.Wasm
