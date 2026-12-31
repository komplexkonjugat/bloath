import Oath.Wasm.Linear.Eval

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
set_option backward.match.sparseCases false

structure Image where
  p : Program
  space : Space
  frames : List (Nat × Plan)

def Image.plan (g : Image) (l : Layout) := (g.frames.lookup l.id).getD ⟨[],[],0⟩

def lane : Nat → Option Lane
  | 8 => some .byte | 16 => some .half | 32 => some .full | 64 => some .wide
  | _ => none

def parameter (m : BIR.Generic.V31.Module) (f : BIR.Generic.V31.Function) (p : BIR.Generic.V31.Parameter) :
    Option Kind := do
  let (_,desc) ← BIR.Opt.Release.parameter m f p
  match desc with
  | .word w => guard (scalarType m.types false p.ty && width w); return .scalar
  | .view size =>
    guard (size.all (· ≤ 536870911))
    return .view size

def localKind (m : BIR.Generic.V31.Module) (i : Nat) : Option Kind := do
  if scalarType m.types true i then return .scalar
  match ← lookup m.types i with
  | .array ty n =>
    let some (.number t) := lookup m.types ty | none
    return .owned (← lane t.bits) n
  | .tuple ts => return .fields ts.length
  | .record id =>
    let defn ← m.structs.find? (·.id == id)
    return .fields defn.fields.items.length
  | .enumeration id =>
    let defn ← m.enums.find? (·.id == id)
    return .fields (defn.variants.foldl (fun n v => max n v.2.items.length) 0)
  | .slice _ => return .view none
  | _ => none

def readFrame (m : BIR.Generic.V31.Module) (f : BIR.Generic.V31.Function) : Option (Layout × Plan) := do
  guard (signatureOK f && scalarType m.types false f.result && f.params.length ≤ f.slots.length)
  let args ← f.params.mapM (parameter m f)
  let slots ← (f.slots.drop f.params.length).mapM fun s => localKind m s.ty
  let regs ← f.regs.mapM (localKind m)
  let views := args.zipIdx.filterMap fun (k,i) => if k matches .view _ then some i else none
  return (⟨f.id,args.length,f.slots.length,f.regs.length⟩,⟨args ++ slots ++ regs,views,0⟩)

-- Propagate maximum simultaneous bytes, then separately check every
-- call edge. Scalar recursive components can have unbounded depth.
def charge (p : Program) (frames : List (Nat × Plan)) : List (Nat × Plan) :=
  frames.map fun (id,d) =>
    let peak := p.code.foldl (fun n (site,row) =>
      if site.definition != id then n else
      match row.action with
      | .direct _ _ callee .. => max n (((frames.lookup callee).map Plan.budget).getD 0)
      | _ => n) 0
    (id,{d with budget := d.size+peak})

def readProgram (source : Bytes) (callerEnd : Nat := pageSize) : Option Image := do
  let m ← BIR.Generic.V31.decodeModule source
  let fs ← m.frames.mapM fun frame => readFrame m frame.fn
  let p : Program := ⟨m.entry,fs.map Prod.fst,m.image.code⟩
  let frames := (List.range fs.length).foldl (fun table _ => charge p table)
    (fs.map fun (l,d) => (l.id,d))
  let total := callerEnd + frames.foldl (fun n pair => max n pair.2.budget) 0
  let pages := (total + (pageSize-1)) / pageSize
  return ⟨p,⟨pages,callerEnd⟩,frames⟩

def pureParams (d : Plan) (l : Layout) :=
  decide (d.views = []) && (List.range l.arity).all (fun i => Scalar d l (.slot i))

def fitsCall (g : Image) (d : Plan) (callee : Layout) :=
  pureParams (g.plan callee) callee && d.size+(g.plan callee).budget ≤ d.budget

def frameOK (s : Space) (d : Plan) (l : Layout) :=
  decide (l.arity ≤ l.slots ∧ d.size ≤ d.budget ∧ s.floor+d.budget ≤ s.top) &&
    d.views.all (fun i => i < l.arity && (d.kind l (.slot i) matches .view _))

theorem read_code {source : Bytes} {endAt : Nat} {g : Image}
    (read : readProgram source endAt = some g) :
    ∃ m, BIR.Generic.V31.decodeModule source = some m ∧
      g.p.entry = m.entry ∧ g.p.code = m.image.code := by
  obtain ⟨m,hit,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq; exact ⟨m,hit,rfl,rfl⟩

end Oath.Wasm.Structural.Linear
