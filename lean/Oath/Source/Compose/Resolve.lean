import Oath.Source.Compose.Loops

namespace Oath.Source.Compose.Indexed
open Aggregate
open BIR.Generic.V31 (Module)
set_option backward.match.sparseCases false

-- A place computes its index before the other operand and is read at
-- consumption. Restrict this scheduling rule to independent, total
-- integer operations. Reconstruct their safety from the empty ledger.
private def separate (v : Value) : Value → Bool
  | a@(.app _ vs) => decide (a ≠ v) && separate v vs
  | .cons a b => separate v a && separate v b
  | _ => true

private def pending (read : Value) (load : Aggregate.Flow → Aggregate.Flow) :
    Nat → Bounds.Ledger → Aggregate.Flow → Option Aggregate.Flow
  | 0,_,_ => none
  | n+1,fs,t => do
    let .perform o (.calc op) [a,b] next none := t | none
    if a = read then
      guard (op matches .binary _ .land | .binary _ .lor | .binary _ .xor)
      return load t
    guard (separate read a && separate read b)
    if op matches .checked .. then guard (Bounds.justified fs (.calc op) [a,b])
    let tail ← pending read load n (Bounds.record fs (.calc op) [a,b]) (next ())
    return .perform o (.calc op) [a,b] (fun _ => tail)

private def place : Nat → Aggregate.Flow → Aggregate.Flow
  | 0,_ => .outside
  | n+1,.perform o (.calc op) args next root =>
    .perform o (.calc op) args (fun _ => place n (next ())) root
  | n+1,.perform o (.read seq) args next root =>
    let load := fun t => Aggregate.Flow.perform o (.read seq) args (fun _ => t) root
    (pending (apply (.read seq) args) load n [] (next ())).getD .outside
  | _+1,_ => .outside

-- Each ensures binder denotes the same returned value. Blood allocates
-- one anonymous result slot for them all. Check the original slot, then
-- present that shared binding to the ordinary frame/ownership checker.
private def resultSlots (s : Selection) (p : Source.Program) (m : Module) :
    Option (Source.Program × Module) := do
  let c ← s.index
  let mut bodies := []
  let mut frames := m.frames
  for b in p.bodies do
    let d ← c.resolve (.root b.sig.symbol)
    let .function f := d.decl.item | none
    let count := (f.contracts.filter fun k => k matches .ensures (some _) _).length
    if count == 0 then
      bodies := b::bodies
    else
      let n := b.sig.inputs.length
      guard (b.slots == n+count)
      let [(id,_)] := m.names.filter (·.2 == Scalar.linkedName b.sig.symbol) | none
      let [row] := frames.filter (·.fn.id == id) | none
      let slot ← byIndex row.fn.slots n
      guard (slot.kind == 0 && slot.localId.isNone && slot.ty == row.fn.result)
      let slots := row.fn.slots.set n {slot with localId := some n}
      frames := frames.map fun r => if r.fn.id == id then {r with fn := {r.fn with slots}} else r
      let steps := b.steps.filter fun
        | .bind a => a.slot ≤ n
        | _ => true
      bodies := {b with steps}::bodies
  return ({p with bodies := bodies.reverse},{m with frames})

structure Lowering where
  slots : Nat
  locals : Nat → Nat → Option Nat
  arity : Nat
  body : Aggregate.Flow

def Lowering.layout (l : Lowering) (m : Module) : Layout :=
  ⟨⟨m.image.code,l.locals⟩,l.slots⟩

def mixed (s : Selection) (m : Module) : Option Lowering := do
  let p := (← resolve s).program
  guard ((m.abi = .library ∨ m.abi = .report) ∧ !m.usesProcess)
  let (bindings,frames) ← resultSlots s p m
  let ls ← tables s bindings {frames with abi := .library}
  let db ← mixedSource s p ls.layouts.names (place maxDepth)
  let f ← db.lookup s.entry
  let [row] := m.frames.filter (·.fn.id == m.entry) | none
  return ⟨row.fn.slots.length,(ls.context m).locals,f.params,startFlow db ls.callees f⟩

-- Share the numbered, typechecked Control continuation for integer
-- loops, including break/continue and the two different range latches.
-- Reify it with Datum operands. No machine fields enter this recursion.
private def value : Scalar.Value → Value
  | .arg _ i => .input i
  | .lit t n => .word (n % 2^t.width)
  | .app op a b => apply (.calc op) [value a,value b]

private def cells (vs : Control.Transfer) := vs.map fun (i,v) => (i,value v)

def flow : Control.Flow → Aggregate.Flow
  | .perform o op a b next => .perform o (.calc op) [value a,value b] (fun _ => flow (next ()))
  | .test v yes no => .test (value v) (fun _ => flow (yes ())) (fun _ => flow (no ()))
  | .loop j _ init body => .loop j (cells init) (fun _ => flow (body ()))
  | .again j vs => .again j (cells vs)
  | .ret v => .ret (value v)
  | .fail k o => .fail k (some o)
  | .call .. | .outside => .outside

def integer (s : Selection) (m : Module) : Option Lowering := do
  let [(fn,f)] ← Control.source s | none
  guard (fn == s.entry)
  let l ← Scalar.signatureLayout s m m.entry f.params f.result
  return ⟨l.slots.length,fun _ _ => none,f.params.length,flow f.body⟩

end Oath.Source.Compose.Indexed
