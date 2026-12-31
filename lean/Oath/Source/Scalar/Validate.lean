import Oath.Source.Scalar.Resolve
import Oath.Source.Scalar.Intervals
import Oath.BIR.Generic.Decode
import Oath.BIR.Generic.Link

/- Walk each reachable branch of the original linked function. Source
   operations and tests must be consumed in order. Only transport,
   literal materialization, jumps and branches on known Boolean literals
   can advance the BIR frame without consuming a source operation. -/
namespace Oath.Source.Scalar
open Oath.BIR (Frame Loc)
open Oath.BIR.Generic (Action Code Integer Site fetch)
open Oath.BIR.Generic.V31 (Module)
set_option backward.match.sparseCases false

structure Layout where
  entry : Nat
  regs : List TypeOf
  slots : List TypeOf
  result : TypeOf

def Layout.get (l : Layout) : Loc → Option TypeOf
  | .reg i => byIndex l.regs i
  | .slot i => byIndex l.slots i

private def typeOf : BIR.Generic.V31.Kind → Option TypeOf
  | .unit => some .unit
  | .boolean => some .boolean
  | .number t => do
    guard ([8,16,32,64].contains t.bits)
    return .number t
  | _ => none

private def qualified (s : Symbol) : Bytes :=
  let pkg := if s.package.isEmpty then bytes "oath_input" else s.package
  pkg ++ [58] ++ List.intercalate [46] s.path

-- Require the entry ABI, target and actual parameter slots, even for
-- unused inputs. Scalar entry inputs occupy consecutive slots in v33.
private def tables (s : Selection) (f : Function) (m : Module) :
    Option (List TypeOf × List TypeOf) := do
  let target := if s.target = .linux64 then "x86_64-unknown-linux-gnu" else "wasm32-unknown-unknown"
  -- Safety plans link a library, contract evidence links a report.
  -- Both checks concern the selected BIR entry, before any ABI wrapper.
  guard ((m.abi = .report ∨ m.abi = .library) ∧ m.target = bytes target ∧ !m.usesArena ∧ !m.usesProcess)
  guard (m.names.filter (·.1 == m.entry) = [(m.entry,qualified s.entry)])
  let [row] := m.frames.filter (·.fn.id == m.entry) | none
  let g := row.fn
  let ty := fun i => (byIndex m.types i).bind typeOf
  guard (g.tail.clean && g.attrs.budget.isNone && g.returns && ty g.result == some f.result)
  guard (g.params.length == f.params.length)
  for ((a,p),i) in (f.params.zip g.params).zipIdx do
    let b ← byIndex g.slots i
    guard (p.slot == i && b.id == i && b.ty == p.ty && ty p.ty == some a.ty)
    guard (if a.moved then p.convention == 2 && b.kind == 3 else p.convention == 0 && b.kind == 2)
  return (← g.regs.mapM ty,← g.slots.mapM (ty ·.ty))

def layout (s : Selection) (f : Function) (m : Module) : Option Layout :=
  (tables s f m).map fun (regs,slots) => ⟨m.entry,regs,slots,f.result⟩

-- Reuse the same target, name, ABI, parameter and return checks for
-- every definition in a closure. Only the signature enters this check.
def signatureLayout (s : Selection) (m : Module) (id : Nat) (ps : List Parameter) (t : TypeOf) :=
  layout s ⟨ps,t,[],unit,[]⟩ {m with entry := id}

def linkedName := qualified

def Pure.tag : Pure → Nat
  | .wrapAdd => 5 | .wrapSub => 6 | .wrapMul => 7
  | .land => 9 | .lor => 10 | .xor => 11
  | .eq => 21 | .ne => 22 | .lt => 23 | .le => 24 | .gt => 25 | .ge => 26

def Op.action (op : Op) (d x y : Nat) (inferred : Bool) : Action :=
  match op with
  | .checked t k => .guard (.arithmetic d t k x y) (if inferred then .proved else .checked)
  | .binary t k => .binary d t k.tag x y
  | .cast t u => .cast d t u x
  | .complement ty => .complement d ty.width x

inductive Row where
  | literal (dst n : Nat)
  | copy (dst src : Loc) (take : Bool)
  | calc (op : Op) (dst x y : Nat) (inferred : Bool)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Nat)

def Row.action : Row → Action
  | .literal d n => .literal d n
  | .copy d r k => .copy d r k
  | .calc op d x y inferred => op.action d x y inferred
  | .jump j => .jump j
  | .branch c y n => .branch c y n
  | .ret r => .ret r
  | .trap k => .trap k

-- The hint from the source only proposes a row. Check equality with
-- the entire live Action, including widths, modes and register indices.
def propose (tree : Tree) : Action → Option Row
  | .literal d v => some (.literal d v)
  | .copy d r k => some (.copy d r k)
  | .jump j => some (.jump j)
  | .branch c y n => some (.branch c y n)
  | .ret r => some (.ret r)
  | .trap k => some (.trap k)
  | a => do
    let .perform op .. := tree | none
    match a with
    | .guard (.arithmetic d _ _ x y) b => return .calc op d x y (decide (b = .proved))
    | .binary d _ _ x y => return .calc op d x y false
    | .complement d _ x | .cast d _ _ x => return .calc op d x x false
    | _ => none

abbrev Store := Frame Value

-- Proved is a claim requiring a proof on this path. In particular
-- reaching the second operand of || can establish a nonzero divisor.
def nonzero (facts : Facts) (t : Integer) (v : Value) : Bool :=
  let test := fun op => Value.app (.binary t op) v (.lit (.number t) 0)
  decide ((test .eq,false) ∈ facts ∨ (test .ne,true) ∈ facts ∨ (test .gt,true) ∈ facts)

def justified (facts : Facts) (b : Value) : Op → Bool
  | .checked t .div | .checked t .rem => !t.signed && nonzero facts t b
  | _ => false

def guarded (facts : Facts) (a b : Value) (op : Op) :=
  justified facts b op || Intervals.allows facts a b op

abbrev Go := Store → Facts → Tree → Bool

def known : Value → Option Nat
  | .lit .boolean a => some (a % 2)
  | _ => none

def branch (go : Go) (s : Store) (facts : Facts) (tr : Tree) (v : Value) (y n : Nat) : Bool :=
  match known v with
  | some a => go (s.goto (if a = 1 then y else n)) facts tr
  | none =>
    match tr with
    | .branch c yes no =>
      -- At most ten symbolic choices on any path. Constant joins
      -- follow one edge and do not spend a fork.
      if v = c ∧ facts.length < 10 then
        go (s.goto y) ((c,true)::facts) (yes ()) && go (s.goto n) ((c,false)::facts) (no ())
      else false
    | _ => false

def accept (l : Layout) (go : Go) (s : Store) (facts : Facts) (tr : Tree) : Row → Bool
  | .literal d n =>
    match l.get (.reg d) with
    | some t => if n < 2^t.width then go (s.write (.reg d) (.lit t n)) facts tr else false
    | none => false
  | .copy d r take =>
    match s.get r with
    | some v => if l.get d = some v.ty then go (s.write d v (if take then some r else none)) facts tr else false
    | none => false
  | .jump j => go (s.goto j) facts tr
  | .calc op d x y inf =>
    match tr with
    | .perform k a b next =>
      if k = op ∧ s.get (.reg x) = some a ∧ s.get (.reg y) = some b ∧
         a.ty = op.input ∧ b.ty = op.input ∧ l.get (.reg d) = some op.output ∧
         (inf = false ∨ guarded facts a b op = true) then
        go (s.write (.reg d) (.app op a b)) facts (next ())
      else false
    | .branch .. | .ret .. | .fail .. | .outside => false
  | .branch c y n =>
    match s.get (.reg c) with
    | some v => if v.ty = .boolean then branch go s facts tr v y n else false
    | none => false
  | .ret r =>
    match tr with
    | .ret v => decide (s.get (.reg r) = some v ∧ v.ty = l.result)
    | .perform .. | .branch .. | .fail .. | .outside => false
  | .trap k =>
    match tr with
    | .fail j => decide (k = j ∧ k ≤ 8)
    | .perform .. | .branch .. | .ret .. | .outside => false

def site (l : Layout) (s : Store) : Site := ⟨l.entry,s.block,s.pc⟩

def walk (p : Code) (l : Layout) : Nat → Go
  | 0 => fun _ _ _ => false
  | n+1 => fun s facts tr =>
    match fetch p (site l s) with
    | none => false
    | some i =>
      match propose tr i.action with
      | none => false
      | some r => if r.action = i.action then accept l (walk p l n) s facts tr r else false

def initial (f : Function) : Store :=
  ⟨0,0,fun
    | .slot i => (byIndex f.params i).map fun p => .arg p.ty i
    | .reg _ => none⟩

def validates (p : Code) (l : Layout) (f : Function) : Bool :=
  walk p l (min (p.length+1) 1024) (initial f) [] f.tree

def check (s : Selection) (wire : Bytes) : Bool := Id.run do
  let some f := source s | return false
  let some m := BIR.Generic.V31.decodeModule wire | return false
  let some l := layout s f m | return false
  return validates m.image.code l f

end Oath.Source.Scalar
