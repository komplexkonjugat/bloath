import Oath.BIR.Generic.Frames

/- A Call row has only a definition id. Recover the actual slot numbers
   and check both ends of the signature before giving it a local step.
   The same rule handles forward references, self calls and back edges. -/
namespace Oath.BIR.Generic.V31
set_option backward.match.sparseCases false

def Function.layout (f : Function) (t : Tables) : Layout :=
  { types := t.types, regs := f.regs, slots := f.slots.map Slot.ty, slotKinds := f.slots.map Slot.kind
    records := t.records, enums := t.enums, compact := t.compact, frame := 0, stop := 0 }

-- A zero-bit input admits just the unit word. Borrowed aggregates must
-- contain plain leaves; a buffer reference or a loan cannot cross here.
def Layout.input (l : Layout) (ty : Nat) : Option Input := do
  let k ← nth l.types ty
  match k with
  | .unit => return .leaf (.word 0)
  | .number t => return .leaf (.word t.bits)
  | .float _ => return .leaf (.word (← k.wordWidth))
  | .boolean => return .leaf (.word 1)
  | .text => return .leaf .text
  | .tuple .. | .record .. =>
    let (form,items) ← l.parts k
    return .fields form (← items.mapM l.leaf)
  | .slice elem => return .slice (← l.elementWidth elem true) none
  | .array elem n => return .slice (← l.elementWidth elem true) (some n)
  | _ => none

def Layout.actual (l : Layout) (ty : Nat) : Argument → Option (Loc × FieldPath)
  | .value r _ => do
    guard (nth l.regs r = some ty)
    return (.reg r,[])
  | .place p _ => do
    guard (!l.inout p.slot)
    let root ← l.slot p.slot
    let path ← l.path root p.path
    match p.path.getLast? with
    | none => guard (nth l.slots p.slot = some ty)
    | some (.field _ t) => guard (t = ty)
    | _ => none
    return (.slot p.slot,path)

def parameterKind : Input → Nat
  | .leaf (.word _) => 2 -- ParamValue
  | .leaf .text | .fields .. | .slice .. => 4 -- ParamBorrow

-- An integer or Boolean Move is a by-value transfer to a ParamSink. A moved
-- aggregate or a mutable place cannot be handled by copying a word.
def Argument.transfers (l : Layout) (p : Parameter) (t : Input) (kind : Nat) (a : Argument) : Bool :=
  (a.readOnly l && p.convention == 0 && kind == parameterKind t) ||
  (p.convention == 2 && kind == 3 && (a matches .value _ 2) &&
    (t matches .leaf (.word _)) && (nth l.types p.ty).any (· matches .number _ | .boolean))

def Layout.binding (l : Layout) (slots : List Slot) (a : Argument) (p : Parameter) :
    Option Binding := do
  let slot ← nth slots p.slot
  let input ← l.input p.ty
  guard (slot.id = p.slot ∧ slot.ty = p.ty ∧ a.transfers l p input slot.kind = true)
  let (src,path) ← l.actual p.ty a
  return ⟨src,path,p.slot,input⟩

def Function.returns (f : Function) : Bool :=
  f.blocks.all fun b => match b.terminator with
    | .ret r _ => nth f.regs r == some f.result
    | _ => true

def Function.signature (f : Function) (l : Layout) (dst : Nat) (args : List Argument) : Prop :=
  nth l.regs dst = some f.result ∧ f.returns = true ∧ f.attrs.budget.isNone = true ∧
    f.tail.clean = true ∧ args.length = f.params.length ∧ (f.params.map Parameter.slot).Pairwise (· ≠ ·)

instance (f : Function) (l : Layout) (dst : Nat) (args : List Argument) :
    Decidable (f.signature l dst args) := by unfold Function.signature; infer_instance

def resultWidth : Input → Nat
  | .leaf (.word w) => w
  | _ => 0

def Function.call (f : Function) (l : Layout) (dst : Nat) (args : List Argument) (bytes : Bytes) :
    Option Action := do
  guard (f.signature l dst args)
  let result ← l.input f.result
  let bindings ← (args.zip f.params).mapM fun (a,p) => l.binding f.slots a p
  return .direct dst (resultWidth result) f.id bindings bytes

end Oath.BIR.Generic.V31
