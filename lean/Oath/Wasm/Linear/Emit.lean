import Oath.Wasm.Linear.Domain
import Oath.Wasm.Linear.Lower

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Origin)
set_option backward.match.sparseCases false

def Image.block (g : Image) (l : Layout) (b : Nat) : Option (List Instr) := do
  let rows := g.p.rows l b
  let code ← rows.zipIdx.mapM fun ((k,i),pc) => do
    guard (k.pc == pc && ends i.action == (pc+1 == rows.length))
    guard (links g.p l i.action && i.origin.all (· < 2^32))
    return (← translate g l i.action).code l i.origin
  return blockTest ((g.plan l).physical l).pc b ++ code.flatten ++ [.finish]

def setup (s : Space) (d : Plan) (l : Layout) :=
  prefixOps (tests s d l) ++ ops (spChange 0x7d d.size)

def Image.body (g : Image) (l : Layout) : Option Body := do
  let d := g.plan l
  let p := d.physical l
  let blocks := g.p.blocks l
  guard (frameOK g.space d l && p.pc < 2^32-1 && l.id < 2^32)
  guard (blocks.contains 0 && blocks.all (· < 2^32))
  let arms ← blocks.mapM (g.block l)
  return ⟨[(p.pc+1-p.arity,.i64)],setup g.space d l ++
    [.loop .empty] ++ arms.flatten ++ [.unreachable,.finish,.unreachable,.finish]⟩

def moduleOf (g : Image) (root : Nat) (code : List Body) : Module :=
  {types := g.p.functions.map fun l => signatureOf ((g.plan l).physical l).arity
   functions := List.range g.p.functions.length, memories := [⟨g.space.pages,some g.space.pages⟩]
   globals := [(⟨.i64,true⟩,.int64 g.space.top)]
   exports := [⟨runName,.func,root⟩,⟨memoryName,.memory,0⟩],code}

def Image.build (g : Image) : Option Module := do
  let p := g.p
  let root ← number p.functions p.entry
  guard (g.space.valid && decide ((p.functions.map Layout.id).Nodup ∧ (p.code.map Prod.fst).Nodup))
  guard (p.code.all fun (k,_) => p.functions.any fun l => l.id == k.definition && (p.blocks l).contains k.block)
  return moduleOf g root (← p.functions.mapM g.body)

def instruction : Instr → Option Bytes
  | .globalGet i => some (0x23::uleb 5 i)
  | .globalSet i => some (0x24::uleb 5 i)
  | .memoryCopy => some [0xfc,10,0,0]
  | .memoryFill => some [0xfc,11,0]
  | op => opBytes op

def writeBody (b : Body) : Option Bytes := do
  let locals := vecBytes (fun (n,t) => uleb 5 n ++ [valByte t]) b.locals
  return lengthen (locals ++ (← b.ops.mapM instruction).flatten)

def encode (m : Module) : Option Bytes := do
  let [limits] := m.memories | none
  let [(ty,init)] := m.globals | none
  let bodies ← m.code.mapM writeBody
  let pages := uleb 5 limits.lower
  return magic ++ sectionBytes 1 (vecBytes signatureBytes m.types) ++
    sectionBytes 3 (vecBytes (uleb 5) m.functions) ++ sectionBytes 5 ([1,1] ++ pages ++ pages) ++
    sectionBytes 6 ([1,valByte ty.ty,ty.writable.toNat] ++ (← instruction init) ++ [0x0b]) ++
    sectionBytes 7 (vecBytes exportBytes m.exports) ++ sectionBytes 10 (vecBytes id bodies)

def conditional (c : Site) (tail : List Instr) (e : Record) (after : List Instr) :=
  ((Point.mk c tail).inside false true).any (fun q =>
    decide (q.ops = handler e ++ [.finish]) && trapReady q.site [.finish] e) &&
  passes c tail after

def Cmd.readyAt (l : Layout) (c : Site) (o : Origin) (rest : List Instr) (head : Point) :
    Cmd → Bool
  | .next s => ready c (.nop::rest) s && c.ready (.nop::rest) [] && c.ready rest []
  | .jump s => ready c (.br 1::rest) s && c.ready (.br 1::rest) [] &&
    decide (jumpTarget c = some head) && head.site.ready head.ops []
  | .ret s => ready c (.ret::rest) s && c.ready (.ret::rest) [.i64]
  | .call s i dst n =>
    let tail := Instr.localSet dst::rest
    ready c (.call i::tail) s && c.ready (.call i::tail) (List.replicate n .i64) &&
      c.ready tail [.i64] && c.ready rest [] && decide (c.m.signatureAt i = some (signatureOf n))
  | .fail k => trapReady c rest (record l.id o k)
  | .check s k q =>
    let after := q.code l o ++ rest
    let tail := handler (record l.id o k) ++ .finish::after
    ready c (.branchIf .empty::tail) s && c.ready (.branchIf .empty::tail) [.i32] &&
      conditional c tail (record l.id o k) after && q.readyAt l c o rest head

def walk (g : Image) (l : Layout) (head : Point) (c : Site) (b : Nat) :
    Nat → Nat → List Instr → Bool
  | 0,_,_ => false
  | fuel+1,pc,code =>
    (BIR.Generic.fetch g.p.code ⟨l.id,b,pc⟩).any fun row =>
      (translate g l row.action).any fun cmd =>
        let body := cmd.code l row.origin
        let tail := code.drop body.length
        links g.p l row.action && decide (code = body ++ tail) && cmd.readyAt l c row.origin tail head &&
          (cmd.continues == false || walk g l head c b fuel (pc+1) tail)

def blockOK (g : Image) (l : Layout) (head : Point) (b : Nat) :=
  (seek ((g.plan l).physical l).pc b (g.p.blocks l) head).any fun q =>
    walk g l head q.site b (g.p.rows l b).length 0 q.ops

def header (g : Image) (l : Layout) (m : Module) (f : Definition) : Option Point := do
  let d := g.plan l
  let c := (top m f).site
  let .loop .empty::tail := f.body.ops.drop (setup g.space d l).length | none
  let start := Instr.loop .empty::tail
  let alloc := spChange 0x7d d.size
  guard (f.body.ops = setup g.space d l ++ start)
  guard (c.ready f.body.ops [] && prefixOK c (ops alloc ++ start) (tests g.space d l) &&
    ready c start alloc && c.ready start [])
  (Point.mk c tail).inside true true

def functionOK (g : Image) (m : Module) (l : Layout) :=
  let d := g.plan l
  let p := d.physical l
  (number g.p.functions l.id).any fun i =>
    (m.definition i).any fun f =>
      (header g l m f).any fun h =>
        let c := (top m f).site
        frameOK g.space d l && (m.definition f.index == some f) && p.matchesFn c &&
          (List.range (p.pc+1)).all (fun i => decide (c.ty i = some .i64)) &&
          (g.p.blocks l).contains 0 && (g.p.blocks l).all (blockOK g l h)

def staticOK (g : Image) (m : Module) :=
  g.space.valid && g.p.functions.all (functionOK g m) && mounted g.p m

def emit (g : Image) : Option Bytes := do
  let m ← g.build
  let bs ← encode m
  guard (decide (validate bs = some m) && staticOK g m)
  return bs

def compile (source : Bytes) (callerEnd : Nat := pageSize) :=
  (readProgram source callerEnd).bind emit

def check (g : Image) (bs : Bytes) := decide (emit g = some bs)

theorem emitted {g : Image} {bs : Bytes} (h : emit g = some bs) :
    ∃ m, g.build = some m ∧ encode m = some bs ∧ decode bs = some m ∧
      m.validated = true ∧ staticOK g m := by
  obtain ⟨m,build,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bytes,enc,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨test,eq⟩ := guarded done
  cases eq
  obtain ⟨verified,ok⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨dec,valid⟩ := Option.filter_eq_some_iff.mp (of_decide_eq_true verified)
  exact ⟨m,build,enc,dec,valid,ok⟩

theorem binding {g : Image} {bs other : Bytes} (h : emit g = some bs)
    (accepted : check g other) : other = bs :=
  Option.some.inj ((of_decide_eq_true accepted).symm.trans h)

theorem compiled {source bs : Bytes} {callerEnd : Nat} (ok : compile source callerEnd = some bs) :
    ∃ image g m, BIR.Generic.V31.decodeModule source = some image ∧
      readProgram source callerEnd = some g ∧ g.p.entry = image.entry ∧ g.p.code = image.image.code ∧
      emit g = some bs ∧ g.build = some m ∧ encode m = some bs ∧ decode bs = some m ∧
      m.validated = true := by
  obtain ⟨g,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨image,decoded,id,code⟩ := read_code read
  obtain ⟨m,built,enc,dec,valid,_⟩ := emitted h
  exact ⟨image,g,m,decoded,read,id,code,h,built,enc,dec,valid⟩

end Oath.Wasm.Structural.Linear
