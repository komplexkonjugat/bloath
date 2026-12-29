import Oath.Wasm.Encode
import Oath.Wasm.Scalar

namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Code Site Instruction)
set_option backward.match.sparseCases false

structure Program where
  entry : Nat
  functions : List Layout
  code : Code

-- Unit temporaries occur in v32 control flow, but the external and
-- internal signatures here only carry scalar words.
def scalarType (types : List BIR.Generic.V31.Kind) (localOnly : Bool) (i : Nat) :=
  (BIR.Generic.V31.nth types i).any fun
    | .number t => width t.bits
    | .boolean => true
    | .unit => localOnly
    | _ => false

def readProgram (bytes : Bytes) : Option Program := do
  let m ← BIR.Generic.V31.decodeModule bytes
  let fs ← m.frames.mapM fun frame => do
    let f := frame.fn
    guard (f.readArity.isSome && scalarType m.types false f.result &&
      f.params.all (scalarType m.types false ·.ty) &&
      f.slots.all (scalarType m.types true ·.ty) && f.regs.all (scalarType m.types true))
    guard (f.params.map (·.slot) = List.range f.params.length)
    return Layout.mk f.id f.params.length f.slots.length f.regs.length
  return ⟨m.entry,fs,m.image.code⟩

def record (id : Nat) (origin : BIR.Origin) (kind : Nat) : Record :=
  ⟨kind,origin.getD 0xffffffff,id⟩

def handler (r : Record) : List Instr :=
  (r.stores 0).flatMap (fun (addr,x) =>
    [.int32 addr,.int32 (signedWord 32 x),.access 0x36 ⟨2,0⟩]) ++ [.unreachable]

def Statement.ops (l : Layout) (o : BIR.Origin) : Statement → List Instr
  | .put d e => e.ops l ++ [.localSet (l.addr d)]
  | .forget => [.nop]
  | .jump e => e.ops l ++ [.localSet l.pc,.br 1]
  | .call d i xs => xs.map (fun x => .localGet (l.addr x)) ++ [.call i,.localSet (l.addr (.reg d))]
  | .ret r => [.localGet (l.addr (.reg r)),.ret]
  | .fail k => handler (record l.id o k)
  | .check test k next => test.ops l ++ [.numeric 0xa7,.branchIf .empty] ++
      handler (record l.id o k) ++ [.finish] ++ next.ops l o

def ends : BIR.Generic.Action → Bool
  | .jump _ | .branch .. | .switch .. | .ret _ | .trap _ => true
  | _ => false

def blockTest (pc b : Nat) : List Instr :=
  [.localGet pc,i64 b,.numeric 0x51,.branchIf .empty]

def Program.blocks (p : Program) (l : Layout) :=
  (p.code.filter fun (k,_) => k.definition == l.id && k.pc == 0).map (·.1.block)

def Program.rows (p : Program) (l : Layout) (b : Nat) :=
  p.code.filter fun (k,_) => k.definition == l.id && k.block == b

def destination (p : Program) (l : Layout) (b : Nat) :=
  (p.blocks l).contains b && b < 2^64

def links (p : Program) (l : Layout) : BIR.Generic.Action → Bool
  | .jump j => destination p l j
  | .branch _ y n => destination p l y && destination p l n
  | .switch _ cases fallback => destination p l fallback &&
    cases.all fun (a,b) => a < 2^64 && destination p l b
  | .direct _ _ g bs _ => (bs.map (·.src)).all l.has &&
    p.functions.any (fun f => f.id == g && bs.length == f.arity)
  | .ret r => l.has (.reg r)
  | _ => true

def Program.block (p : Program) (l : Layout) (b : Nat) : Option (List Instr) := do
  let rows := p.rows l b
  let code ← rows.zipIdx.mapM fun ((k,i),pc) => do
    guard (k.pc == pc && ends i.action == (pc+1 == rows.length))
    guard (links p l i.action)
    guard (i.origin.all (· < 2^32))
    return (← lower p.functions i.action).ops l i.origin
  return blockTest l.pc b ++ code.flatten ++ [.finish]

-- A branch jumps over its own if label to the single enclosing loop.
-- No fall-through edge may select a successor by its physical position.
def Program.body (p : Program) (l : Layout) : Option Body := do
  let blocks := p.blocks l
  guard (l.arity ≤ l.slots && l.pc < 2^32-1 && l.id < 2^32)
  guard (blocks.contains 0 && blocks.all (· < 2^32))
  let arms ← blocks.mapM (p.block l)
  return ⟨[(l.pc+1-l.arity,.i64)],
    [.loop .empty] ++ arms.flatten ++ [.unreachable,.finish,.unreachable,.finish]⟩

def runName : Bytes := [114,117,110]
def memoryName : Bytes := [109,101,109,111,114,121]

def signatureOf (arity : Nat) : Signature := ⟨List.replicate arity .i64,[.i64]⟩

def Program.build (p : Program) : Option Module := do
  let fs := p.functions
  let root ← number fs p.entry
  guard ((fs.map Layout.id).Nodup ∧ (p.code.map Prod.fst).Nodup)
  guard (p.code.all fun (k,_) => fs.any fun l => l.id == k.definition && (p.blocks l).contains k.block)
  let code ← fs.mapM p.body
  return {types := fs.map fun l => signatureOf l.arity
          functions := List.range fs.length, memories := [⟨1,some 1⟩],
          exports := [⟨runName,.func,root⟩,⟨memoryName,.memory,0⟩], code}

end Oath.Wasm.Structural

namespace Oath.Wasm.Structural.Linear

-- The original scalar certificate pins readProgram and its dependencies.
-- The extended emitter also admits move parameters. Its layout reader
-- checks the parameter's type, slot kind and convention together.
def signatureOK (f : BIR.Generic.V31.Function) :=
  f.tail.clean && f.attrs.budget.isNone &&
    f.params.all (fun a => a.convention == 0 || a.convention == 2) &&
    decide (f.params.map (·.slot) = List.range f.params.length)

end Oath.Wasm.Structural.Linear
