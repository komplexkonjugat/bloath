import Oath.Wasm.Wrappers.Gates

/- Keep the unrelated definitions in their original slots. One cold
   function follows them. Specialize a private entry by its immediate
   caller's blame site, not by a call string: even recursive cycles need
   at most one such body per direct call. The public entries have no
   caller, and check the raw ABI before allocating the first frame. -/
namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR (Origin)
set_option backward.match.sparseCases false

abbrev Caller := Option (Nat × Origin)
abbrev Target := Nat × Nat × Origin

structure Table where
  handler : Nat
  calls : List Target
  exports : List EntrySpec

def table (g : Image) (offset : Nat) (entries : List EntrySpec) : Table :=
  let edges := g.p.code.filterMap fun (k,row) =>
    match row.action with
    | .direct _ _ id .. => (number g.p.functions id).map fun i => (i,k.definition,row.origin)
    | _ => none
  ⟨offset,edges.eraseDups,entries⟩

def Table.call (b : Table) (key : Target) := b.handler+1+b.calls.idxOf key
def Table.root (b : Table) (e : EntrySpec) := b.handler+1+b.calls.length+b.exports.idxOf e

def fault (a : Caller) (id : Nat) (o : Origin) (k : Nat) :=
  let site := if k = 4 then a.getD (id,o) else (id,o)
  record site.1 site.2 k

def code (b : Table) (a : Caller) (l : Layout) (o : Origin) : Cmd → List Instr
  | .fail k => raise b.handler (fault a l.id o k)
  | .check s k q => gateCode s b.handler (fault a l.id o k) ++ code b a l o q
  | .call s i dst n => (Cmd.call s (b.call (i,l.id,o)) dst n).code l o
  | .next s => (Cmd.next s).code l o
  | .jump s => (Cmd.jump s).code l o
  | .ret s => (Cmd.ret s).code l o

def readyAt (b : Table) (a : Caller) (l : Layout) (c : Site) (o : Origin)
    (rest : List Instr) (head : Point) : Cmd → Bool
  | .fail k => raiseOK c rest b.handler (fault a l.id o k)
  | .check s k q =>
    gateOK c (code b a l o q ++ rest) s b.handler (fault a l.id o k) &&
      readyAt b a l c o rest head q
  | .call s i dst n =>
    decide ((i,l.id,o) ∈ b.calls) &&
      (Cmd.call s (b.call (i,l.id,o)) dst n).readyAt l c o rest head
  | .next s => (Cmd.next s).readyAt l c o rest head
  | .jump s => (Cmd.jump s).readyAt l c o rest head
  | .ret s => (Cmd.ret s).readyAt l c o rest head

def armCode (g : Image) (b : Table) (a : Caller) (l : Layout) (block : Nat) : Option (List Instr) := do
  let rows := g.p.rows l block
  let body ← rows.zipIdx.mapM fun ((k,i),pc) => do
    guard (k.pc == pc && ends i.action == (pc+1 == rows.length))
    guard (links g.p l i.action && i.origin.all (· < 2^32))
    return code b a l i.origin (← translate g l i.action)
  return blockTest ((g.plan l).physical l).pc block ++ body.flatten ++ [.finish]

def bodyOf (g : Image) (b : Table) (a : Caller) (e : Option EntrySpec) (l : Layout) : Option Body := do
  let d := g.plan l
  let p := d.physical l
  let blocks := g.p.blocks l
  guard (frameOK g.space d l && p.pc < 2^32-1 && l.id < 2^32)
  guard (blocks.contains 0 && blocks.all (· < 2^32))
  let arms ← blocks.mapM (armCode g b a l)
  return ⟨[(p.pc+1-p.arity,.i64)],prologue g l b.handler e ++ ops (spChange 0x7d d.size) ++
    [.loop .empty] ++ arms.flatten ++ [.unreachable,.finish,.unreachable,.finish]⟩

def scan (g : Image) (b : Table) (a : Caller) (l : Layout) (h : Point) (c : Site) (block : Nat) :
    Nat → Nat → List Instr → Bool
  | 0,_,_ => false
  | fuel+1,pc,ins =>
    (BIR.Generic.fetch g.p.code ⟨l.id,block,pc⟩).any fun row =>
      (translate g l row.action).any fun cmd =>
        let body := code b a l row.origin cmd
        let tail := ins.drop body.length
        links g.p l row.action && decide (ins = body ++ tail) && readyAt b a l c row.origin tail h cmd &&
          (cmd.continues == false || scan g b a l h c block fuel (pc+1) tail)

def armOK (g : Image) (b : Table) (a : Caller) (l : Layout) (h : Point) (block : Nat) :=
  (seek ((g.plan l).physical l).pc block (g.p.blocks l) h).any fun q =>
    scan g b a l h q.site block (g.p.rows l block).length 0 q.ops

def headerAt (g : Image) (b : Table) (e : Option EntrySpec) (l : Layout) (m : Module)
    (f : Definition) : Option Point := do
  let c := (top m f).site
  let start := prologue g l b.handler e
  let alloc := spChange 0x7d (g.plan l).size
  let .loop .empty::tail := f.body.ops.drop (start.length + (ops alloc).length) | none
  let loop := Instr.loop .empty::tail
  guard (f.body.ops = start ++ (ops alloc ++ loop))
  guard (c.ready f.body.ops [] && prologueOK g l b.handler c (ops alloc ++ loop) e &&
    ready c loop alloc && c.ready loop [])
  (Point.mk c tail).inside true true

def bodyOK (g : Image) (b : Table) (m : Module) (a : Caller) (e : Option EntrySpec)
    (l : Layout) (i : Nat) :=
  let d := g.plan l
  let p := d.physical l
  (m.definition i).any fun f =>
    (headerAt g b e l m f).any fun h =>
      let c := (top m f).site
      frameOK g.space d l && (m.definition f.index == some f) && p.matchesFn c &&
        (List.range (p.pc+1)).all (fun j => decide (c.ty j = some .i64)) &&
        (g.p.blocks l).contains 0 && (g.p.blocks l).all (armOK g b a l h)

def exportLayout (g : Image) (e : EntrySpec) := g.p.functions.find? (·.id == e.id)

def exportOK (g : Image) (b : Table) (m : Module) (e : EntrySpec) :=
  (exportLayout g e).any fun l =>
    (m.entry e.symbol).any fun entry =>
      consistent (g.plan l) l e && entry.valid m e.symbol && decide (entry.root = b.root e) &&
        entry.members.all (fun f => b.handler ≤ f.index &&
          (f.index < b.handler+1+b.calls.length || f.index == entry.root)) &&
        bodyOK g b m none (some e) l entry.root

def linkedOK (g : Image) (b : Table) (m : Module) :=
  g.space.valid && coldOK m b.handler &&
    (b.calls.all fun key => g.p.functions.all fun l =>
      decide (number g.p.functions l.id ≠ some key.1) ||
        bodyOK g b m (some key.2) none l (b.call key)) &&
    b.exports.all (exportOK g b m)

def pieces (g : Image) (b : Table) : Option (List (Signature × Body)) := do
  let privateFns ← b.calls.mapM fun key => do
    let l ← lookup g.p.functions key.1
    return (signatureOf ((g.plan l).physical l).arity,← bodyOf g b (some key.2) none l)
  let publicFns ← b.exports.mapM fun e => do
    let l ← exportLayout g e
    return (signatureOf ((g.plan l).physical l).arity,← bodyOf g b none (some e) l)
  return (signatureOf 3,cold)::(privateFns ++ publicFns)

-- Already framed, already indexed. Never send these bytes through the
-- structural instruction encoder: valid bodies can use other opcodes or
-- non-minimal LEB encodings. Reserve the private global for checked code.
structure Sibling where
  name : Option Bytes
  sig : Signature
  bytes : Bytes

def Sibling.read (s : Sibling) : Option Body := do
  let (f,[]) ← functionBody s.bytes | none
  guard (f.ops.all fun op => !(op matches .globalSet _ | .globalGet _))
  return f

def moduleAt (g : Image) (b : Table) (others : List Sibling) (prefixBodies : List Body)
    (checked : List (Signature × Body)) : Module :=
  let types := others.map Sibling.sig ++ checked.map Prod.fst
  let names := others.zipIdx.filterMap fun (s,i) => s.name.map (fun n => Export.mk n .func i)
  {types, functions := List.range types.length, memories := [⟨g.space.pages,some g.space.pages⟩]
   globals := [(⟨.i64,true⟩,.int64 g.space.top)]
   exports := names ++ b.exports.map (fun e => ⟨e.symbol,.func,b.root e⟩) ++ [⟨memoryName,.memory,0⟩]
   code := prefixBodies ++ checked.map Prod.snd}

def build (g : Image) (entries : List EntrySpec) (others : List Sibling) : Option Module := do
  guard (!entries.isEmpty && decide ((entries.map (·.id)).Nodup ∧ (g.p.functions.map Layout.id).Nodup ∧
    (g.p.code.map Prod.fst).Nodup))
  let b := table g others.length entries
  let siblings ← others.mapM Sibling.read
  let checked ← pieces g b
  let m := moduleAt g b others siblings checked
  guard (siblings.all fun f => f.ops.all fun op => (m.targets op).all (· < others.length))
  return m

def sections (m : Module) (limits : Limits) (ty : GlobalType) (init : Bytes) :=
  let pages := uleb 5 limits.lower
  magic ++ sectionBytes 1 (vecBytes signatureBytes m.types) ++
    sectionBytes 3 (vecBytes (uleb 5) m.functions) ++ sectionBytes 5 ([1,1] ++ pages ++ pages) ++
    sectionBytes 6 ([1,valByte ty.ty,ty.writable.toNat] ++ init ++ [0x0b]) ++
    sectionBytes 7 (vecBytes exportBytes m.exports)

def encode (m : Module) (others : List Sibling) : Option Bytes := do
  let [limits] := m.memories | none
  let [(ty,init)] := m.globals | none
  let start := sections m limits ty (← Linear.instruction init)
  let bodies ← (m.code.drop others.length).mapM writeBody
  return start ++ sectionBytes 10 (uleb 5 m.code.length ++ others.flatMap Sibling.bytes ++ bodies.flatten)

def emit (g : Image) (entries : List EntrySpec) (others : List Sibling) : Option Bytes := do
  let m ← build g entries others
  let bs ← encode m others
  guard (decide (validate bs = some m) && linkedOK g (table g others.length entries) m)
  return bs

def check (g : Image) (entries : List EntrySpec) (others : List Sibling) (bs : Bytes) :=
  decide (emit g entries others = some bs)

def compile (source : Bytes) (names : List BIR.Generic.V31.Named) (others : List Sibling)
    (callerEnd : Nat := pageSize) : Option Bytes := do
  let m ← BIR.Generic.V31.decodeModule source
  let entries ← names.mapM (BIR.Opt.Release.exportAt m)
  emit (← Linear.readProgram source callerEnd) entries others

end Oath.Wasm.Structural.Wrappers
