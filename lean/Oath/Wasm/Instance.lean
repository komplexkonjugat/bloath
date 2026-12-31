import Oath.Wasm.Validation
import Oath.Wasm.Memory

/- A closed instance has no host-supplied memory, globals or tables.
   Function imports outside the selected closure need no implementation.
   Initializers run in section order, before the start function. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

def literal : Instr → Option Value
  | .int32 n => some (intWord .i32 n)
  | .int64 n => some (intWord .i64 n)
  | .float32 x => some (word .f32 x)
  | .float64 x => some (word .f64 x)
  | .simd 12 (.raw bs) => some (word .v128 (little bs))
  | .refNull t => some (word t 0)
  | .refFunc i => some (word .funcRef (i+1))
  | _ => none

structure Slots where
  ty : Val
  size : Nat
  get : Fin size → Value

namespace Slots

def empty (t : Table) : Slots := ⟨t.elem,t.limits.lower,fun _ => word t.elem 0⟩

def read (s : Slots) (i : Nat) : Option Value :=
  if h : i < s.size then some (s.get ⟨i,h⟩) else none

def write (s : Slots) (start : Nat) (vs : Stack) : Option Slots :=
  if start+vs.length ≤ s.size && vs.all (·.ty == s.ty) then
    some {s with get := (fun i =>
      if h : start ≤ i.val ∧ i.val < start+vs.length then
        vs.get ⟨i.val-start,Nat.sub_lt_left_of_lt_add h.1 h.2⟩
      else s.get i)}
  else none

end Slots

structure Instance where
  module : Module
  memory : Option Memory
  globals : List Value
  tables : List Slots
  data : List Bytes
  poisoned : Bool := false
  -- The most recent full i32 stores of this invocation, newest first.
  stores : List (Nat × Nat) := []

namespace Instance

def tableWrite (s : Instance) (t start : Nat) (vs : Stack) : Option Instance := do
  let tab ← lookup s.tables t
  let tab ← tab.write start vs
  return {s with tables := s.tables.set t tab}

def elements (s : Instance) (e : Element) : Option Instance := do
  let .active t off := e.mode | return s
  s.tableWrite t (← literal off).bits (← e.items.mapM literal)

def install (s : Instance) (d : Data) : Option Instance := do
  let .active 0 off := d.mode | return s
  let mem ← s.memory
  let mem ← mem.init d.bytes (← literal off).bits 0 d.bytes.length
  return {s with memory := some mem}

def create (m : Module) : Option Instance := do
  guard (m.validated && m.imports.all fun i => i.kind matches .func _)
  let mem ← match m.memories with
    | [] => some none
    | [l] => some <$> Memory.allocate l
    | _ => none
  let globals ← m.globals.mapM fun g => literal g.2
  let data := m.data.map fun d => if d.mode matches .passive then d.bytes else []
  let s : Instance := {module := m, memory := mem, globals, tables := m.tables.map Slots.empty, data}
  m.data.foldlM install (← m.elements.foldlM elements s)

def typesOK (s : Instance) : Bool :=
  types s.globals == s.module.allGlobals.map GlobalType.ty &&
  s.tables.map (fun t => (t.ty,t.size)) ==
    s.module.allTables.map (fun t => (t.elem,t.limits.lower)) &&
  s.data.length == s.module.data.length &&
  match s.memory, s.module.allMemories with
  | none,[] => true
  | some mem,[l] => l.lower ≤ mem.pages && mem.limit == l.upper.elim 65536 id
  | _,_ => false

def setGlobal (s : Instance) (i : Nat) (v : Value) : Option Instance := do
  let g ← lookup s.module.allGlobals i
  guard (g.writable && g.ty == v.ty && (lookup s.globals i).isSome)
  return {s with globals := s.globals.set i v}

-- A null reference, an out-of-range slot or a signature mismatch traps.
-- Type equality is structural, even across distinct type indices.
def indirect (s : Instance) (ty table i : Nat) : Option Nat := do
  let t ← lookup s.tables table
  let v ← t.read i
  let n+1 := v.bits | none
  let sig ← lookup s.module.types ty
  guard (t.ty == .funcRef && v.ty == .funcRef && s.module.signatureAt n == some sig)
  return n

end Instance

-- Isolate operands below a block's parameters. A branch to a loop
-- restarts its body with the parameters; other branches leave the label.
structure Label where
  saved : Stack
  after : List Instr
  result : Types
  restart : Option (Types × List Instr)

def Label.target (l : Label) := l.restart.elim l.result Prod.fst

structure Frame where
  fn : Definition
  code : List Instr
  locals : List (Nat × Value)
  stack : Stack := []
  labels : List Label := []

namespace Frame

-- Declared local groups remain compressed. A local has its specified
-- initial value only after resolving a real declaration in this frame.
def get (f : Frame) (i : Nat) : Option Value := do
  let t ← localType f.fn.sig f.fn.body i
  if let some v := f.locals.lookup i then
    guard (v.ty == t)
    return v
  guard (f.fn.sig.params.length ≤ i)
  return word t 0

def set (f : Frame) (i : Nat) (v : Value) : Option Frame := do
  guard (localType f.fn.sig f.fn.body i == some v.ty)
  return {f with locals := (i,v)::f.locals.filter (fun p => p.1 != i)}

def make (m : Module) (i : Nat) (args : Stack) : Option Frame := do
  let fn ← m.definition i
  guard (types args == fn.sig.params)
  return {fn, code := fn.body.ops, locals := args.zipIdx.map Prod.swap}

-- Validate the residual instruction stream and all saved continuations.
-- A suspended caller expects the callee's results above its saved stack.
def regions (m : Module) (fn : Definition) (ts : Types) (code : List Instr) : List Label → Bool
  | [] =>
    let out := fn.sig.effect.push
    Validation.check m fn.sig fn.body ⟨Validation.live ts,out,[out],[]⟩ code
  | l::ls =>
    let jumps := (l::ls).map Label.target ++ [fn.sig.effect.push]
    let check := fun vs => Validation.check m fn.sig fn.body ⟨Validation.live vs,l.result,jumps,[]⟩
    check ts code && l.restart.all (fun r => check r.1 r.2) &&
      regions m fn (l.result ++ types l.saved) l.after ls

def typed (m : Module) (pending : Types) (f : Frame) : Bool :=
  m.definition f.fn.index == some f.fn &&
    f.locals.all (fun p => localType f.fn.sig f.fn.body p.1 == some p.2.ty) &&
    (List.range f.fn.sig.params.length).all (fun i => (f.get i).isSome) &&
    regions m f.fn (pending ++ types f.stack) f.code f.labels

def callers (m : Module) (out pending : Types) : List Frame → Bool
  | [] => pending == out
  | f::fs => f.typed m pending && callers m out f.fn.sig.effect.push fs

end Frame

inductive Fault where
  | unreachable | memory | arithmetic | indirect | table
  deriving DecidableEq

inductive Control where
  | run (frame : Frame) (callers : List Frame)
  | returned (values : Stack)
  | trapped (fault : Fault)

structure State where
  store : Instance
  out : Types
  control : Control

def State.typed (s : State) : Bool :=
  s.store.typesOK &&
  match s.control with
  | .run f fs => !s.store.poisoned && Frame.callers s.store.module s.out [] (f::fs)
  | .returned vs => !s.store.poisoned && decide (types vs = s.out)
  | .trapped _ => s.store.poisoned

def State.abort (s : State) (fault : Fault) : State :=
  {s with store := {s.store with poisoned := true},control := .trapped fault}

private def prepare (s : Instance) (key : Bytes) (args : Stack) (initial : Bool) : Option State := do
  let entry ← s.module.entry key
  guard (entry.valid s.module key)
  let f ← Frame.make s.module entry.root args
  let control ← match initial,s.module.start with
    | true,some i => do pure (Control.run (← Frame.make s.module i []) [f])
    | _,_ => some (Control.run f [])
  return ⟨{s with stores := []},f.fn.sig.effect.push,control⟩

def Instance.invoke (s : Instance) (key : Bytes) (args : Stack) (initial : Bool) : Option State :=
  if s.poisoned then none else (prepare s key args initial).filter State.typed

def start (input key : Bytes) (args : Stack) : Option State := do
  let m ← decode input
  (← Instance.create m).invoke key args true

def State.reuse (s : State) (key : Bytes) (args : Stack) : Option State := do
  let .returned _ := s.control | none
  s.store.invoke key args false

theorem invoke_typed {s : Instance} {key : Bytes} {args : Stack} {initial : Bool} {t : State}
    (h : s.invoke key args initial = some t) : s.poisoned = false ∧ t.typed = true := by
  unfold Instance.invoke at h
  split at h
  · contradiction
  · next healthy => exact ⟨Bool.eq_false_iff.mpr healthy,(Option.filter_eq_some_iff.mp h).2⟩

theorem start_typed {input key : Bytes} {args : Stack} {s : State}
    (h : start input key args = some s) : s.typed = true ∧ ∃ m, validate input = some m := by
  obtain ⟨m,decoded,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨store,created,invoked⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨(invoke_typed invoked).2,m,Option.filter_eq_some_iff.mpr ⟨decoded,?_⟩⟩
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some_iff.mp created
  unfold guard at checked
  split at checked
  · next passed => exact (Bool.and_eq_true_iff.mp passed).1
  · contradiction

theorem poison_blocks {s : Instance} (bad : s.poisoned = true) (key : Bytes) (args : Stack)
    (initial : Bool) : s.invoke key args initial = none := by
  unfold Instance.invoke
  rw [ite_eq_left bad]

theorem abort_poison (s : State) (fault : Fault) (key : Bytes) (args : Stack) :
    (s.abort fault).store.poisoned = true ∧ (s.abort fault).reuse key args = none ∧
      (s.abort fault).store.globals = s.store.globals :=
  ⟨rfl,rfl,rfl⟩

end Oath.Wasm
