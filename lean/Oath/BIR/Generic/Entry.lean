import Oath.BIR.Generic.Decode

/- The pin reader deals only in linked v31 data. In particular a vector
   records its actual layout identity. Blood also checks the nominal origin
   while it still has the compiler signature table. A descriptor grants no
   execution or equality theorem. -/
namespace Oath.BIR.Generic.Entry
open V31
set_option backward.match.sparseCases false

inductive Atom where
  | unit | boolean | number (t : Integer) | float (width : Nat)
  deriving DecidableEq

inductive Shape where
  | value | moved | slice | array (size : Nat) | vector (layout : Digest)
  deriving DecidableEq

structure Input where
  shape : Shape
  atom : Atom
  deriving DecidableEq

def Shape.convention : Shape → Nat
  | .value | .slice | .array _ => 0
  | .vector _ => 1
  | .moved => 2

def Shape.slot : Shape → Nat
  | .value => 2
  | .moved => 3
  | .slice | .array _ => 4
  | .vector _ => 5

def Shape.extent : Shape → Nat
  | .array n => n
  | _ => 0

def atom : Kind → Option Atom
  | .unit => some .unit
  | .boolean => some .boolean
  | .number t => some (.number t)
  | .float n => some (.float n)
  | _ => none

def describe (m : V31.Module) (p : Parameter) : Option Input := do
  let k ← nth m.types p.ty
  let elem := fun i => (nth m.types i).bind atom
  match k with
  | .slice i => return ⟨.slice,← elem i⟩
  | .array i n => return ⟨.array n,← elem i⟩
  | .record id =>
    let some (.layout hash) := nth m.refs id | none
    let [r] := m.structs.filter (·.id == id) | none
    let [field] := r.fields.items | none
    guard (!r.linear && !r.copy && !r.interior && (r.repr matches .normal) &&
      r.alignment == 0 && field.alignment == 0 && r.fields.ranges.all Option.isNone)
    let some (.buffer i) := nth m.types field.ty | none
    return ⟨.vector hash,← elem i⟩
  | _ => return ⟨if p.convention = 2 then .moved else .value,← atom k⟩

def parameter (m : V31.Module) (f : V31.Function) (p : Parameter) : Option Input := do
  let t ← describe m p
  let s ← nth f.slots p.slot
  guard (p.slot = s.id ∧ p.ty = s.ty ∧ p.convention = t.shape.convention ∧ s.kind = t.shape.slot)
  return t

structure Signature where
  abi : EntryAbi
  target : List Nat
  inputs : List Input
  result : Atom
  deriving DecidableEq

def Signature.structured (s : Signature) :=
  s.abi == .library && !s.inputs.isEmpty && s.inputs.length ≤ 64 &&
    s.inputs.any (fun i => i.shape != .value) && s.inputs.all (fun i => i.shape != .moved) &&
    (s.inputs.map (·.shape.extent)).sum ≤ 1048576

-- Both the structured pin reader and the safety reader use the unique
-- name of the consumer's linked entry, before applying their ABI rules.
def named (m : V31.Module) (name : List Nat) :=
  decide (m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)])

def select (m : V31.Module) (name : List Nat) : Option Signature := do
  guard (m.abi != .program)
  guard (named m name)
  let [frame] := m.frames.filter (fun a => a.fn.id == m.entry) | none
  let f := frame.fn
  guard (f.tail.fails.isNone && f.tail.needs.isEmpty && f.tail.services.isEmpty)
  guard ((f.params.map Parameter.slot).Pairwise (· ≠ ·))
  let s : Signature := ⟨m.abi,m.target,← f.params.mapM (parameter m f),← atom (← nth m.types f.result)⟩
  guard ((!m.usesArena && !m.usesProcess) || s.inputs.any (fun t => t.shape matches .vector _))
  if m.abi = .library then guard s.structured
  else guard (s.inputs.all fun i => i.shape == .value || i.shape == .moved)
  return s

def recover (wire name : List Nat) := (decodeModule wire).bind fun m => select m name

-- A consumer can keep the exact image alongside the reviewed descriptor.
-- Checking both avoids any reliance on an injectivity assumption for hashes.
structure Pin where
  name : List Nat
  wire : List Nat
  signature : Signature
  witness : List Nat
  deriving DecidableEq

def Pin.check (pin : Pin) (wire : List Nat) :=
  pin.signature.structured && decide (wire = pin.wire ∧
    recover wire pin.name = some pin.signature ∧
    pin.witness = List.replicate pin.signature.inputs.length 0)

variable {wire : List Nat}

theorem Pin.bound {pin : Pin} (ok : pin.check wire = true) :
    wire = pin.wire ∧ pin.signature.structured = true ∧
    pin.witness = List.replicate pin.signature.inputs.length 0 ∧
    ∃ m, decodeModule wire = some m ∧ select m pin.name = some pin.signature := by
  obtain ⟨structured,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bytes,linked,live⟩ := of_decide_eq_true rest
  exact ⟨bytes,structured,live,Option.bind_eq_some_iff.mp linked⟩

theorem Pin.changed {pin : Pin} (diff : wire ≠ pin.wire) : pin.check wire = false :=
  Bool.eq_false_iff.mpr fun ok => diff (bound ok).1

theorem Pin.wrong_signature {pin : Pin} (actual : recover wire pin.name = some s)
    (wrong : s ≠ pin.signature) : pin.check wire = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,m,d,read⟩ := bound ok
  rw [recover,d,Option.bind_some,read] at actual
  exact wrong (Option.some.inj actual).symm

theorem Pin.wrong_witness {pin : Pin} (diff : pin.witness ≠ List.replicate pin.signature.inputs.length 0) :
    pin.check wire = false := Bool.eq_false_iff.mpr fun ok => diff (bound ok).2.2.1

theorem Pin.wrong_mutability {pin : Pin} (actual : recover wire pin.name = some s)
    (diff : s.inputs.map (fun t => t.shape.convention) ≠
        pin.signature.inputs.map (fun t => t.shape.convention)) :
    pin.check wire = false :=
  wrong_signature actual (fun eq => diff (congrArg (fun t : Signature =>
    t.inputs.map (fun i => i.shape.convention)) eq))

variable {m : V31.Module} {f : V31.Function} {p : Parameter} {t : Input}

theorem convention (ok : parameter m f p = some t) :
    p.convention = t.shape.convention ∧
    ∃ s, nth f.slots p.slot = some s ∧ p.slot = s.id ∧ p.ty = s.ty ∧ s.kind = t.shape.slot := by
  unfold parameter at ok
  obtain ⟨u,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
  unfold guard at rest
  split at rest
  · rename_i h
    change some u = some t at rest
    cases rest
    exact ⟨h.2.2.1,s,slot,h.1,h.2.1,h.2.2.2⟩
  · contradiction

theorem wrong_convention (wrong : p.convention ≠ t.shape.convention) : parameter m f p ≠ some t :=
  fun ok => wrong (convention ok).1

theorem wrong_slot (slot : nth f.slots p.slot = some s) (wrong : s.kind ≠ t.shape.slot) :
    parameter m f p ≠ some t := by
  intro ok
  obtain ⟨_,_,seen,_,_,kind⟩ := convention ok
  rw [slot] at seen
  cases seen
  exact wrong kind

end Oath.BIR.Generic.Entry
