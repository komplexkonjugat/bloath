import Oath.Wasm.Vector

/- Validation uses a separate stack for each structured region. A dead
   region may pop an unknown type at its floor; concrete values pushed
   after a jump are still checked. Both arms are checked before execution. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

def Module.blockSig (m : Module) : BlockType → Option Signature
  | .empty => some ⟨[],[]⟩
  | .value t => some ⟨[],[t]⟩
  | .signature i => lookup m.types i

def accessType : Nat → Val
  | 0x28 | 0x2c | 0x2d | 0x2e | 0x2f | 0x36 | 0x3a | 0x3b => .i32
  | 0x2a | 0x38 => .f32
  | 0x2b | 0x39 => .f64
  | _ => .i64

-- Used by validation and by the operand splitter during execution.
def effect (m : Module) (sig : Signature) (b : Body) : Instr → Option Effect
  | .nop | .dataDrop _ => some ⟨[],[]⟩
  | .localGet i => do return ⟨[],[← localType sig b i]⟩
  | .localSet i => do return ⟨[← localType sig b i],[]⟩
  | .localTee i => do let t ← localType sig b i; return ⟨[t],[t]⟩
  | .globalGet i => do return ⟨[],[(← lookup m.allGlobals i).ty]⟩
  | .globalSet i => do
    let g ← lookup m.allGlobals i
    guard g.writable
    return ⟨[g.ty],[]⟩
  | .call i => Signature.effect <$> m.signatureAt i
  | .indirect i _ => do
    let e := (← lookup m.types i).effect
    return ⟨.i32::e.pop,e.push⟩
  | .int32 _ => some ⟨[],[.i32]⟩
  | .int64 _ => some ⟨[],[.i64]⟩
  | .float32 _ => some ⟨[],[.f32]⟩
  | .float64 _ => some ⟨[],[.f64]⟩
  | .numeric k => Numeric.effect k
  | .saturating k => if k < 8 then some (Numeric.truncType k) else none
  | .simd k arg => V128.effect k arg
  | .access k _ =>
    if k < 0x36 then some ⟨[.i32],[accessType k]⟩ else some ⟨[accessType k,.i32],[]⟩
  | .size => some ⟨[],[.i32]⟩
  | .grow => some ⟨[.i32],[.i32]⟩
  | .memoryCopy | .memoryInit _ | .memoryFill => some ⟨[.i32,.i32,.i32],[]⟩
  | .select (some t) => some ⟨[.i32,t,t],[t]⟩
  | .refNull t => some ⟨[],[t]⟩
  | .refFunc _ => some ⟨[],[.funcRef]⟩
  | .tableGet i => do return ⟨[.i32],[(← lookup m.allTables i).elem]⟩
  | .tableSet i => do return ⟨[(← lookup m.allTables i).elem,.i32],[]⟩
  | .tableSize _ => some ⟨[],[.i32]⟩
  | _ => none

def isRef (t : Val) := t == .funcRef || t == .externRef

namespace Validation

structure Shape where
  slots : List (Option Val)
  dead : Bool

def live (ts : Types) : Shape := ⟨ts.map some,false⟩
def bottom : Shape := ⟨[],true⟩

def Shape.pop : Shape → Option (Option Val × Shape)
  | ⟨t::ts,d⟩ => some (t,⟨ts,d⟩)
  | ⟨[],true⟩ => some (none,bottom)
  | _ => none

def Shape.consume (s : Shape) : Types → Option Shape
  | [] => some s
  | t::ts => do
    let (a,rest) ← s.pop
    guard (a.all (· == t))
    rest.consume ts

def Shape.push (s : Shape) (ts : Types) : Shape := ⟨ts.map some ++ s.slots,s.dead⟩

def Shape.ends (s : Shape) (ts : Types) : Bool :=
  (s.consume ts).any fun rest => rest.slots.isEmpty

def Shape.select (s : Shape) : Option Shape := do
  let (t,s) ← (← s.consume [.i32]).pop
  let (u,s) ← s.pop
  guard (t.all (fun a => !isRef a && u.all (· == a)) && u.all (fun a => !isRef a))
  return ⟨(t.or u)::s.slots,s.dead⟩

structure Outer where
  saved : Shape
  goal : Types
  params : Types
  needsElse : Bool

structure Context where
  stack : Shape
  goal : Types
  targets : List Types
  outer : List Outer := []

def Context.enter (c : Context) (op : Instr) (s : Signature) : Option Context := do
  let cond := op matches .branchIf _
  let e := s.effect
  let saved ← c.stack.consume (if cond then .i32::e.pop else e.pop)
  let jump := if op matches .loop _ then e.pop else e.push
  return ⟨live e.pop,e.push,jump::c.targets,⟨saved,c.goal,e.pop,cond⟩::c.outer⟩

def Context.advance (c : Context) (m : Module) (sig : Signature) (b : Body)
    (op : Instr) : Option Context := do
  let s := c.stack
  match op with
  | .block t | .loop t | .branchIf t => c.enter op (← m.blockSig t)
  | .otherwise =>
    let p::ps := c.outer | none
    guard (p.needsElse && s.ends c.goal)
    return {c with stack := live p.params, outer := {p with needsElse := false}::ps}
  | .finish =>
    let p::ps := c.outer | none
    let _::targets := c.targets | none
    guard (s.ends c.goal && (!p.needsElse || p.params == c.goal))
    return ⟨p.saved.push c.goal,p.goal,targets,ps⟩
  | .unreachable => return {c with stack := bottom}
  | .ret =>
    let _ ← s.consume sig.effect.push
    return {c with stack := bottom}
  | .br i =>
    let _ ← s.consume (← lookup c.targets i)
    return {c with stack := bottom}
  | .brIf i =>
    let args ← lookup c.targets i
    return {c with stack := (← s.consume (.i32::args)).push args}
  | .brTable is d =>
    let args ← lookup c.targets d
    guard (is.all fun i => lookup c.targets i == some args)
    let _ ← s.consume (.i32::args)
    return {c with stack := bottom}
  | .drop => return {c with stack := (← s.pop).2}
  | .select none => return {c with stack := ← s.select}
  | .refIsNull =>
    let (t,rest) ← s.pop
    guard (t.all isRef)
    return {c with stack := rest.push [.i32]}
  | _ =>
    let e ← effect m sig b op
    return {c with stack := (← s.consume e.pop).push e.push}

def check (m : Module) (sig : Signature) (b : Body) (c : Context) : List Instr → Bool
  | [] => false
  | op::ops =>
    if ops.isEmpty then (op matches .finish) && c.outer.isEmpty && c.stack.ends c.goal
    else (c.advance m sig b op).any fun next => check m sig b next ops

def body (m : Module) (sig : Signature) (b : Body) : Bool :=
  check m sig b ⟨live [],sig.effect.push,[sig.effect.push],[]⟩ b.ops

end Validation

def Module.validated (m : Module) : Bool :=
  m.checked && m.rows.all fun row =>
    (lookup m.types row.1).any fun sig => Validation.body m sig row.2

def validate (input : Bytes) := (decode input).filter Module.validated

theorem validated_body {input : Bytes} {m : Module} {t : Nat} {b : Body}
    (ok : validate input = some m) (row : (t,b) ∈ m.rows) :
    ∃ sig, lookup m.types t = some sig ∧ Scoped m sig b ∧ Validation.body m sig b = true := by
  obtain ⟨decoded,valid⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨sig,ty,scope⟩ := index_closure decoded row
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 _ row
  dsimp only at h
  rw [ty] at h
  exact ⟨sig,ty,scope,h⟩

end Oath.Wasm
