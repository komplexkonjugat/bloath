import Oath.Wasm.Control

/- A failed operand read refuses the transition. A dynamic Wasm fault
   instead takes a real, terminal step with the pre-fault store. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

namespace Cursor

def withStore (c : Cursor) (s : Instance) : Cursor := {c with store := s}

def commit (c : Cursor) (e : Effect) (change : Option Memory)
    (written : Option (Nat × Nat) := none) : Option Plan := do
  let some mem := change | return c.fault .memory
  let stores := written.elim c.store.stores (fun p => p::c.store.stores.take 3)
  let s := {c.store with memory := some mem, stores}
  (c.withStore s).emit e []

def access (c : Cursor) (e : Effect) (mem : Memory) (op : Nat) (arg : MemArg)
    (args : Stack) : Option Plan := do
  let n := 2^scalarAlign op
  if op < 0x36 then
    let [base] := args | none
    let some x := mem.load (base.bits+arg.offset) n | return c.fault .memory
    let sgn := [0x2c,0x2e,0x30,0x32,0x34].contains op
    let t := accessType op
    return ← c.emit e [word t (V128.widen t.width (8*n) x sgn)]
  let [v,base] := args | none
  let addr := base.bits+arg.offset
  c.commit e (mem.store addr n v.bits) (if op = 0x36 then some (addr,v.bits) else none)

def vectorMemory (c : Cursor) (e : Effect) (mem : Memory) (op : Nat) (arg : MemArg)
    (args : Stack) : Option Plan := do
  if op = 11 then
    let [v,a] := args | none
    return ← c.commit e (mem.store (a.bits+arg.offset) 16 v.bits)
  let [a] := args | none
  let n := if op = 0 then 16 else if op ≤ 6 then 8 else if op ≤ 10 then 2^(op-7)
    else if op = 0x5c then 4 else 8
  let some x := mem.load (a.bits+arg.offset) n | return c.fault .memory
  c.emit e [word .v128 (V128.loaded op x)]

def laneMemory (c : Cursor) (e : Effect) (mem : Memory) (op : Nat) (arg : MemArg)
    (i : Nat) (args : Stack) : Option Plan := do
  let [v,a] := args | none
  let addr := a.bits+arg.offset
  let n := 2^((op-0x54)%4)
  if 0x58 ≤ op then return ← c.commit e (mem.store addr n (laneBits (8*n) v.bits i))
  let some x := mem.load addr n | return c.fault .memory
  c.emit e [word .v128 (V128.replaceLane (8*n) v.bits i x)]

def grow (c : Cursor) (mem : Memory) (n : Nat) : Plan :=
  let fail := c.push (word .i32 0xffffffff)
  match mem.grow n with
  | none => .tick fail
  | some larger =>
    let yes := c.withStore {c.store with memory := some larger}
    .growth (yes.push (word .i32 mem.pages)) fail

def perform (c : Cursor) (op : Instr) : Option Plan := do
  let f := c.frame
  let s := c.store
  let e ← effect s.module f.fn.sig f.fn.body op
  let (args,rest) ← operands e.pop f.stack
  match op,args with
  | .nop,[] => c.emit e []
  | .localGet i,[] => c.emit e [← f.get i]
  | .localSet i,[v] => ({c with frame := ← f.set i v} : Cursor).emit e []
  | .localTee i,[v] => ({c with frame := ← f.set i v} : Cursor).emit e [v]
  | .globalGet i,[] => c.emit e [← lookup s.globals i]
  | .globalSet i,[v] => (c.withStore (← s.setGlobal i v)).emit e []
  | .call i,_ => c.call i args rest
  | .indirect ty tab,i::vs =>
    let some j := s.indirect ty tab i.bits | return c.fault .indirect
    c.call j vs rest
  | .numeric k,[a] => c.calculate e rest (Numeric.one k a.bits)
  | .numeric k,[b,a] => c.calculate e rest (Numeric.two k a.bits b.bits)
  | .saturating k,[a] => c.calculate e rest (Numeric.truncate k a.bits true)
  | .access k arg,_ => c.access e (← s.memory) k arg args
  | .simd k (.memory arg),_ => c.vectorMemory e (← s.memory) k arg args
  | .simd k (.memoryLane arg i),_ => c.laneMemory e (← s.memory) k arg i args
  | .simd k arg,_ => c.calculate e rest (← V128.evaluate k arg args)
  | .size,[] => c.emit e [word .i32 (← s.memory).pages]
  | .grow,[n] => return (c.stack rest).grow (← s.memory) n.bits
  | .memoryFill,[n,v,d] => c.commit e ((← s.memory).fill d.bits v.bits n.bits)
  | .memoryCopy,[n,a,d] => c.commit e ((← s.memory).copy d.bits a.bits n.bits)
  | .memoryInit i,[n,a,d] =>
    let bytes ← lookup s.data i
    c.commit e ((← s.memory).init bytes d.bits a.bits n.bits)
  | .dataDrop i,[] =>
    let _ ← lookup s.data i
    (c.withStore {s with data := s.data.set i []}).emit e []
  | .tableGet t,[i] =>
    let some v := (← lookup s.tables t).read i.bits | return c.fault .table
    c.emit e [v]
  | .tableSet t,[v,i] =>
    let some next := s.tableWrite t i.bits [v] | return c.fault .table
    (c.withStore next).emit e []
  | .tableSize t,[] => c.emit e [word .i32 (← lookup s.tables t).size]
  | _,[] => c.emit e [← literal op]
  | _,_ => none

def execute (c : Cursor) (op : Instr) : Option Plan := do
  match op with
  | .unreachable => return c.fault .unreachable
  | .block t => c.enter t false true
  | .loop t => c.enter t true true
  | .branchIf t =>
    let (n,k) ← c.condition
    k.enter t false (n != 0)
  | .otherwise => none
  | .finish => c.finish
  | .br i => c.branch i
  | .brIf i =>
    let (n,k) ← c.condition
    if n = 0 then return .tick k.state
    k.branch i
  | .brTable labels fallback =>
    let (n,k) ← c.condition
    k.branch ((lookup labels n).elim fallback id)
  | .ret => c.leave true
  | .drop =>
    let _::rest := c.frame.stack | none
    return .tick (c.stack rest).state
  | .select ty => c.select ty
  | .refIsNull =>
    let r::rest := c.frame.stack | none
    guard (isRef r.ty)
    return .tick ((c.stack rest).push (word .i32 (r.bits == 0).toNat))
  | _ => c.perform op

theorem write_fault (c : Cursor) (e : Effect) (written : Option (Nat × Nat)) :
    c.commit e none written = some (.tick (c.state.abort .memory)) := rfl

theorem load_fault (c : Cursor) (e : Effect) (m : Memory) (op : Nat) (arg : MemArg)
    (base : Value) (load : op < 0x36)
    (oob : m.size < base.bits+arg.offset+2^scalarAlign op) :
    c.access e m op arg [base] = some (.tick (c.state.abort .memory)) := by
  unfold access
  rw [ite_eq_left load]
  dsimp only
  unfold Memory.load
  rw [dite_eq_right (Nat.not_le_of_lt oob)]
  rfl

end Cursor

def dispatch (s : State) : Option Plan :=
  if s.store.poisoned then none else do
    let .run f fs := s.control | none
    let op::ops := f.code | none
    let c : Cursor := ⟨s.store,s.out,{f with code := ops},fs⟩
    c.execute op

end Oath.Wasm
