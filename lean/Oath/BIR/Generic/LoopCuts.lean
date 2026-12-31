import Oath.BIR.Generic.LoopOps

/- Derive the cut candidates from the entry's v33 rows. The trace will
   check every use against fetch, including both arms of each branch.
   An underestimated live set therefore makes reconstruction fail. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

abbrev Blocks := List V31.Block

def successors (b : V31.Block) : List Nat :=
  match b.term.action with
  | .jump j => [j]
  | .branch _ y n => [y,n]
  | _ => []

private def edges (bs : Blocks) (i : Nat) : List Nat :=
  ((V31.nth bs i).map successors).getD []

-- Only an edge to an active ancestor is a backedge. Each new block
-- incurs at most two pushes for successors and one for the exit marker.
private def dfs (bs : Blocks) : Nat → List (Nat × Nat × Bool) → List Nat → List Nat →
    List (Nat × Nat) → Option (List (Nat × Nat))
  | _,[],seen,_,back => if seen.length = bs.length then some back else none
  | 0,_::_,_,_,_ => none
  | fuel+1,(src,i,exit)::todo,seen,active,back =>
    if exit then dfs bs fuel todo seen (active.erase i) back
    else if active.contains i then dfs bs fuel todo seen active ((src,i)::back)
    else if seen.contains i then dfs bs fuel todo seen active back
    else
      let next := (edges bs i).map fun j => (i,j,false)
      dfs bs fuel (next ++ (i,i,true)::todo) (i::seen) (i::active) back

private def reach (bs : Blocks) (skip : Nat) : Nat → List Nat → List Nat
  | 0,seen => seen
  | n+1,seen =>
    let more := (seen ++ (seen.flatMap (edges bs)).filter (· != skip)).eraseDups
    if more == seen then seen else reach bs skip n more

def before (row : V31.Row) (live : List Nat) : List Nat :=
  match row.instruction.action with
  | .copy (.slot i) _ _ | .drop i => live.erase i
  | .copy _ (.slot i) _ | .guard (.load _ i ..) _ | .guard (.store i ..) _ => live.insert i
  | _ => live

def writes (row : V31.Row) : Option Nat :=
  match row.instruction.action with
  | .copy (.slot i) _ _ | .copy _ (.slot i) true | .drop i | .guard (.store i ..) _ => some i
  | _ => none

-- Every upward-exposed read has a simple path. Propagate on the full
-- graph so a nested loop can forward a slot used only by its parent.
private def liveIn (bs : Blocks) : Nat → List (List Nat) → List (List Nat)
  | 0,live => live
  | n+1,live =>
    let next := bs.map fun b => b.rows.foldr before
      ((successors b).flatMap fun j => (V31.nth live j).getD []).eraseDups
    if next == live then live else liveIn bs n next

def kind : Ty → Kind
  | .bool => .bit
  | .bytes n => .bytes n
  | t => .num t

def plans (bs : Blocks) (slots : List Kind) (params : List (Nat × Ty)) : Option (List Cut) := do
  guard (0 < bs.length ∧ bs.length ≤ 2048)
  let back ← dfs bs (3*bs.length+1) [(0,0,false)] [] [] []
  if back.isEmpty then return []
  guard (back.length ≤ 8 ∧ (back.map Prod.snd).Pairwise (· ≠ ·))
  let live := liveIn bs bs.length (List.replicate bs.length [])
  let changed := bs.flatMap fun b => b.rows.filterMap writes
  back.mapM fun (latch,header) => do
    guard (header ≠ 0 ∧ header ≠ latch)
    let [pre] := bs.filter (fun b => b.id != latch && (successors b).contains header) | none
    guard (pre.term.action = .jump header ∧ (← V31.nth bs latch).term.action = .jump header)
    let body := reach bs header bs.length [header]
    guard (!(reach bs header bs.length [0]).contains latch && body.contains latch)
    guard (body.any fun i => (V31.nth bs i).any fun b => b.term.action matches .ret _)
    let need ← V31.nth live header
    let captures := params.zipIdx.filterMap fun ((j,t),i) =>
      if need.contains j && !changed.contains j then some (j,i,t) else none
    let arrays := slots.zipIdx.filterMap fun (t,j) =>
      if let .flags n := t then if need.contains j then some (j,n) else none else none
    let cells := slots.zipIdx.filterMap fun (t,j) =>
      if need.contains j && (captures.lookup j).isNone && (arrays.lookup j).isNone then some (j,t) else none
    return ⟨pre.id,header,latch,captures,arrays,cells⟩

def slotKind (ts : List V31.Kind) (i : Nat) : Option Kind := do
  let k ← V31.nth ts i
  match k with
  | .array elem n =>
    if V31.nth ts elem = some .boolean then
      guard (0 < n ∧ n ≤ 8)
      return .flags n
    guard (n ≤ 1048576 ∧ V31.nth ts elem = some (.number ⟨8,false⟩))
    return .bytes n
  | _ => return kind (← Scalar.typeOf k)

-- Layout.regs supplies scalar widths for literals. Both array kinds
-- reserve an extent there; the projection retains the actual word width.
def typeOf (ts : List V31.Kind) (i : Nat) : Option Ty := do
  match ← slotKind ts i with
  | .flags n | .bytes n => return .bytes n
  | .num t => return t
  | .bit => return .bool

structure Plan where
  signature : Layout
  cuts : List Cut

def layout (m : V31.Module) (name : List Nat) : Option Plan := do
  guard (m.abi = .report ∧ m.usesArena = false ∧ m.usesProcess = false)
  let [entry] := m.frames | none
  let f := entry.fn
  guard (f.id = m.entry ∧ m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)])
  guard (f.tail.clean && f.attrs.budget.isNone && f.returns)
  let scalar := fun i => (V31.nth m.types i).bind Scalar.typeOf
  let params ← Scalar.entryParams f scalar
  let regs ← f.regs.mapM (typeOf m.types)
  let slots ← f.slots.mapM fun s => slotKind m.types s.ty
  let cuts ← plans f.blocks slots params
  guard (!cuts.isEmpty || regs.any fun t => t matches .bytes _)
  return ⟨⟨m.entry,regs,← scalar f.result,params⟩,cuts⟩

end Oath.BIR.Generic.Loops
