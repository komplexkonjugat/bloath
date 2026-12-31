import Oath.Source.Numeric.Resolve

/- Only the decoded action proposes register numbers. Check the
   operation, all operands, their shapes and the result against the
   independently recovered source. A transport never consumes a source
   computation, even if its operand would be an arithmetic identity. -/
namespace Oath.Source.Numeric
open BIR (Loc)
open BIR.Generic (Action Code FP Simd Site fetch)
open BIR.Generic.V31 (Module)
set_option backward.match.sparseCases false

structure Layout where
  entry : Nat
  regs : List Ty
  slots : List Ty
  result : Ty

def Layout.get (l : Layout) : Loc → Option Ty
  | .reg i => byIndex l.regs i
  | .slot i => byIndex l.slots i

private def kind (types : List BIR.Generic.V31.Kind) : BIR.Generic.V31.Kind → Option Ty
  | .unit => some (.word .unit)
  | .boolean => some (.word .boolean)
  | .number t => do guard ([8,16,32,64].contains t.bits); return .word (.number t)
  | .float w => do return .float (← FP.ofWidth w)
  | .floatLanes w n => do return .vector ⟨← FP.ofWidth w,n⟩
  | .array i n => do
    match ← byIndex types i with
    | .float w => return .array ⟨← FP.ofWidth w,n⟩
    | .boolean => return .mask n
    | _ => none
  | _ => none

private def tables (s : Selection) (f : Function) (m : Module) : Option (List Ty × List Ty) := do
  let target := if s.target = .linux64 then "x86_64-unknown-linux-gnu" else "wasm32-unknown-unknown"
  guard ((m.abi = .report ∨ m.abi = .library) ∧ m.target = bytes target ∧ !m.usesArena ∧ !m.usesProcess)
  guard (m.names.filter (·.1 == m.entry) = [(m.entry,Scalar.linkedName s.entry)])
  let [row] := m.frames.filter (·.fn.id == m.entry) | none
  let g := row.fn
  let ty := fun i => (byIndex m.types i).bind (kind m.types)
  guard (g.tail.clean && g.attrs.budget.isNone && g.returns && ty g.result == some f.result)
  guard (g.params.length == f.params.length)
  for ((a,p),i) in (f.params.zip g.params).zipIdx do
    let b ← byIndex g.slots i
    guard (p.slot == i && b.id == i && b.ty == p.ty && ty p.ty == some a.ty)
    if a.moved then guard (p.convention == 2 && b.kind == 3)
    else guard (p.convention == 0 && b.kind == (if a.ty.scalar then 2 else 4))
  return (← g.regs.mapM ty,← g.slots.mapM (ty ·.ty))

def layout (s : Selection) (f : Function) (m : Module) : Option Layout :=
  (tables s f m).map fun (regs,slots) => ⟨m.entry,regs,slots,f.result⟩

def Real.instruction (x y : Nat) : Real → FP.Op
  | .bits f _ => .bitcast f x
  | .neg f => .neg f x
  | .binary f k => .binary f k x y
  | .math f k => .math f k x
  | .toInt f t => .toInt f t x
  | .fromInt f t => .fromInt f t x
  | .convert f g => .convert f g x

def Lane.instruction (x y z : Nat) : Lane → Simd.Op
  | .splat => .splat x
  | .fromArray => .fromArray x
  | .binary k => .binary k x y
  | .select => .select x y z
  | .reduce => .reduceAdd x

inductive Move where
  | plain
  | real (f : FP)
  | lanes (t : Simd) (data : Bytes)

def Move.valid (ty : Ty) : Move → Bool
  | .plain => (ty matches .word _ | .mask _ | .array _)
  | .real f => decide (ty = .float f)
  | .lanes t _ => decide (ty = .vector t ∧ 0 < t.count ∧ t.count ≤ 64)

def Move.action (d r : Loc) (take : Bool) : Move → Action
  | .plain => .copy d r take
  | .real f => .fp d (.move f r take)
  | .lanes t data => .simd d t (.move r take) data

inductive Row where
  | literal (d n : Nat)
  | move (k : Move) (d r : Loc) (take : Bool)
  | real (op : Real) (d x y : Nat)
  | lanes (t : Simd) (op : Lane) (d x y z : Nat) (data : Bytes)
  | array (d w : Nat) (rs : List Nat)
  | int (op : Scalar.Op) (d x y : Nat) (inferred : Bool)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Nat)

def Row.action : Row → Action
  | .literal d n => .literal d n
  | .move k d r take => k.action d r take
  | .real op d x y => .fp (.reg d) (op.instruction x y)
  | .lanes t op d x y z data => .simd (.reg d) t (op.instruction x y z) data
  | .array d w rs => .array d (some w) rs
  | .int op d x y inf => op.action d x y inf
  | .jump j => .jump j
  | .branch c y n => .branch c y n
  | .ret r => .ret r
  | .trap k => .trap k

def propose (tr : Tree) : Action → Option Row
  | .literal d n => some (.literal d n)
  | .copy d r b => some (.move .plain d r b)
  | .fp d (.move f r b) => some (.move (.real f) d r b)
  | .simd d t (.move r b) data => some (.move (.lanes t data) d r b)
  | .fp (.reg d) actual => do
    let .real _ op .. := tr | none
    match actual with
    | .binary _ _ x y => return .real op d x y
    | .bitcast _ x | .neg _ x | .math _ _ x | .fromInt _ _ x | .toInt _ _ x | .convert _ _ x =>
      return .real op d x x
    | .move .. => none
  | .simd (.reg d) t actual data => do
    let .lanes _ _ op .. := tr | none
    match actual with
    | .binary _ x y => return .lanes t op d x y y data
    | .select x y z => return .lanes t op d x y z data
    | .splat x | .fromArray x | .reduceAdd x => return .lanes t op d x x x data
    | .move .. => none
  | .array d (some w) rs => some (.array d w rs)
  | .jump j => some (.jump j)
  | .branch c y n => some (.branch c y n)
  | .ret r => some (.ret r)
  | .trap k => some (.trap k)
  | a => do
    let .int _ op .. := tr | none
    match a with
    | .guard (.arithmetic d _ _ x y) mode => return .int op d x y (decide (mode = .proved))
    | .binary d _ _ x y => return .int op d x y false
    | .cast d _ _ x | .complement d _ x => return .int op d x x false
    | _ => none

abbrev Store := BIR.Frame Value
abbrev Go := Nat → Store → Tree → Bool

def initial (f : Function) : Store :=
  ⟨0,0,fun
    | .slot i => (byIndex f.params i).map fun p => .arg p.ty i
    | .reg _ => none⟩

-- A result can only be used through a checked write, never through an
-- old location carrying the same name.
def independent (o : Nat) : Value → Bool
  | .result _ i => decide (i ≠ o)
  | _ => true

def resume (s : Store) (d : Nat) (t : Ty) (o : Nat) : Store :=
  let prior := {s with get := fun j => (s.get j).filter (independent o)}
  prior.write (.reg d) (.result t o)

def known : Value → Option Nat
  | .lit (.word .boolean) n => some n
  | _ => none

-- A literal, including a copied let binding, has the same bits in
-- every numeric environment. A result name alone supplies no bound.
def shift (op : Scalar.Op) (b : Value) : Bool :=
  match op,b with
  | .checked t .shl,.lit u n | .checked t .shr,.lit u n =>
    decide (u = .word (.number t) ∧ t.signed = false ∧ n < t.bits)
  | _,_ => false

def branchAt (go : Go) (forks : Nat) (s : Store) (tr : Tree) (v : Value) (y n : Nat) : Bool :=
  match known v with
  | some a => go forks (s.goto (if a = 1 then y else n)) tr
  | none =>
    match tr with
    | .test c yes no =>
      if v = c ∧ forks < 12 then
        go (forks+1) (s.goto y) (yes ()) && go (forks+1) (s.goto n) (no ())
      else false
    | _ => false

def accept (l : Layout) (go : Go) (forks : Nat) (s : Store) (tr : Tree)
    (origin : BIR.Origin) : Row → Bool
  | .literal d n =>
    match l.get (.reg d) with
    | some t =>
      if t.scalar ∧ n < 2^t.width then go forks (s.write (.reg d) (.lit t n)) tr else false
    | none => false
  | .move k d r take =>
    match s.get r with
    | some v =>
      if k.valid v.ty ∧ l.get d = some v.ty then
        go forks (s.write d v (if take then some r else none)) tr
      else false
    | none => false
  | .real op d x y =>
    match tr with
    | .real o k a b next =>
      if k = op ∧ op.valid ∧ origin = some o ∧ s.get (.reg x) = some a ∧ s.get (.reg y) = some b ∧
         a.ty = op.input ∧ b.ty = op.input ∧ l.get (.reg d) = some op.output then
        go forks (resume s d op.output o) (next ())
      else false
    | _ => false
  | .lanes t op d x y z _ =>
    match tr with
    | .lanes o u k a b c next =>
      if u = t ∧ k = op ∧ op.valid t ∧ origin = some o ∧ s.get (.reg x) = some a ∧
         s.get (.reg y) = some b ∧ s.get (.reg z) = some c ∧
         (a.ty,b.ty,c.ty) = op.inputs t ∧ l.get (.reg d) = some (op.output t) then
        go forks (resume s d (op.output t) o) (next ())
      else false
    | _ => false
  | .array d w rs =>
    match tr with
    | .array o t vs next =>
      if w = t.format.width ∧ origin = some o ∧ vs.length = t.count ∧
         rs.mapM (fun r => s.get (.reg r)) = some vs ∧
         vs.all (fun v => decide (v.ty = .float t.format)) ∧ l.get (.reg d) = some (.array t) then
        go forks (resume s d (.array t) o) (next ())
      else false
    | _ => false
  | .int op d x y inf =>
    match tr with
    | .int o k a b next =>
      if k = op ∧ origin = some o ∧ s.get (.reg x) = some a ∧ s.get (.reg y) = some b ∧
          a.ty = .word op.input ∧ b.ty = .word op.input ∧ l.get (.reg d) = some (.word op.output) ∧
          (inf = false ∨ shift op b = true) then
        go forks (resume s d (.word op.output) o) (next ())
      else false
    | _ => false
  | .jump j => go forks (s.goto j) tr
  | .branch r y n =>
    match s.get (.reg r) with
    | some v => if v.ty = .word .boolean then branchAt go forks s tr v y n else false
    | none => false
  | .ret r =>
    match tr with
    | .ret v => decide (s.get (.reg r) = some v ∧ v.ty = l.result)
    | _ => false
  | .trap k =>
    match tr with
    | .fail o j => decide (k = j ∧ origin = some o ∧ (k = 4 ∨ k = 5 ∨ k = 8))
    | _ => false

def site (l : Layout) (s : Store) : Site := ⟨l.entry,s.block,s.pc⟩

def walk (p : Code) (l : Layout) : Nat → Go
  | 0 => fun _ _ _ => false
  | n+1 => fun forks s tr =>
    match fetch p (site l s) with
    | none => false
    | some i =>
      match propose tr i.action with
      | none => false
      | some r => if i.action = r.action then accept l (walk p l n) forks s tr i.origin r else false

def validates (p : Code) (l : Layout) (f : Function) :=
  walk p l (min (p.length+1) 2048) 0 (initial f) f.body

def check (s : Selection) (wire : Bytes) : Bool := Id.run do
  let some f := source s | return false
  let some m := BIR.Generic.V31.decodeModule wire | return false
  let some l := layout s f m | return false
  return validates m.image.code l f

end Oath.Source.Numeric
