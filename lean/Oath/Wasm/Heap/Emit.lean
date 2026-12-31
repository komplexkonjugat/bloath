import Oath.Wasm.Heap.Lower

namespace Oath.Wasm.Structural.Heap
open Linear
set_option backward.match.sparseCases false

def Command.code (e : Record) : Command → List Instr
  | .next body => ops body ++ [.nop]
  | .ret body => ops body ++ [.ret]
  | .service args op body => ops args ++ [.nop,.call op] ++ ops body ++ [.nop]
  | .test cond body => ops cond ++ [.branchIf .empty] ++ handler e ++ [.finish] ++ ops body ++ [.nop]

def tailOK (c : Site) (rest : List Instr) (body : Seq) :=
  ready c (.nop::rest) body && c.ready (.nop::rest) [] && c.ready rest []

def Command.ok (c : Site) (rest : List Instr) (e : Record) : Command → Bool
  | .next body => tailOK c rest body
  | .ret body => ready c (.ret::rest) body && c.ready (.ret::rest) [.i64]
  | .service args op body =>
    let tail := ops body ++ .nop::rest
    ready c (.nop::.call op::tail) args && c.ready (.nop::.call op::tail) [.i64,.i64,.i64] &&
      c.ready (.call op::tail) [.i64,.i64,.i64] && c.ready tail [.i64] && tailOK c rest body
  | .test cond body =>
    let after := ops body ++ .nop::rest
    let tail := handler e ++ .finish::after
    ready c (.branchIf .empty::tail) cond && c.ready (.branchIf .empty::tail) [.i32] &&
      conditional c tail e after && tailOK c rest body

structure Part where
  top : Nat
  trap : Record
  cmd : Command

def body : List Part → List Instr
  | [] => [.finish]
  | a::as => a.cmd.code a.trap ++ body as

def readyAt (c : Site) : List Part → Bool
  | [] => true
  | a::as => decide (c.ty a.top = some .i64 ∧ c.ty (a.top+1) = some .i64) &&
      a.cmd.ok c (body as) a.trap && readyAt c as

def successor (k : BIR.Generic.Site) (j : Option Nat) : BIR.Generic.Site :=
  ⟨k.definition,j.getD k.block,if j.isSome then 0 else k.pc+1⟩

def trace (p : Program) : Nat → BIR.Generic.Site → Map → Option (List Part)
  | 0,_,_ => none
  | fuel+1,k,d => do
    let row ← BIR.Generic.fetch p.code k
    let q ← lower d row.action
    let more ← q.after.elim (some []) (trace p fuel (successor k q.jump))
    return ⟨d.top,record k.definition row.origin 3,q.cmd⟩::more

structure Image where
  p : Program
  arity : Nat

def readProgram (source : Bytes) : Option Image := do
  let m ← BIR.Generic.V31.decodeModule source
  let frame ← m.frames.find? (·.fn.id == m.entry)
  let f := frame.fn
  guard (signatureOK f && scalarType m.types false f.result && f.params.length ≤ f.slots.length)
  guard (f.params.all fun a => (parameter m f a).any (· matches .scalar))
  return ⟨⟨m.entry,[],m.image.code⟩,f.params.length⟩

def Image.count (g : Image) :=
  (g.p.code.filter fun (k,_) => k.definition == g.p.entry).length
def Image.parts (g : Image) :=
  trace g.p g.count ⟨g.p.entry,0,0⟩ (arguments g.arity)
def Image.layout (g : Image) : Layout := ⟨g.p.entry,g.arity,g.arity,0⟩

def moduleOf (g : Image) (parts : List Part) : Wasm.Module :=
  {types := [signatureOf 3,signatureOf g.arity], imports, functions := [1]
   memories := [⟨pages,some pages⟩]
   globals := [(⟨.i64,true⟩,.int64 (pages*pageSize))]
   exports := [⟨runName,.func,3⟩,⟨memoryName,.memory,0⟩]
   code := [⟨[(2*parts.length,.i64)],body parts⟩]}

def importBytes (i : Import) := lengthen i.owner ++ lengthen i.field ++ [0,0]

def encode (m : Wasm.Module) : Option Bytes := do
  let bodies ← m.code.mapM writeBody
  let [(ty,init)] := m.globals | none
  return magic ++ sectionBytes 1 (vecBytes signatureBytes m.types) ++
    sectionBytes 2 (vecBytes importBytes m.imports) ++ sectionBytes 3 (vecBytes (uleb 5) m.functions) ++
    sectionBytes 5 [1,1,pages,pages] ++
    sectionBytes 6 ([1,valByte ty.ty,ty.writable.toNat] ++ (← Linear.instruction init) ++ [0x0b]) ++
    sectionBytes 7 (vecBytes exportBytes m.exports) ++ sectionBytes 10 (vecBytes id bodies)

def linked (g : Image) (m : Wasm.Module) (parts : List Part) :=
  (m.definition 3).any fun f =>
    let c := (top m f).site
    decide (m.exported runName = some 3 ∧ f.body.ops = body parts) &&
    (m.definition f.index == some f) && g.layout.matchesFn c &&
    c.ready f.body.ops [] && readyAt c parts

def emit (g : Image) : Option Bytes := do
  let parts ← g.parts
  let m := moduleOf g parts
  let bs ← encode m
  guard (decide (validate bs = some m) && linked g m parts)
  return bs

def compile (source : Bytes) := (readProgram source).bind emit
def check (g : Image) (candidate : Bytes) := decide (emit g = some candidate)

variable {g : Image} {bs source : Bytes}

theorem emitted (h : emit g = some bs) :
    ∃ parts, g.parts = some parts ∧
      let m := moduleOf g parts
      encode m = some bs ∧ decode bs = some m ∧ m.validated ∧ linked g m parts := by
  obtain ⟨parts,hit,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,enc,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ok,eq⟩ := guarded rest
  cases eq
  obtain ⟨valid,link⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨dec,good⟩ := Option.filter_eq_some_iff.mp (of_decide_eq_true valid)
  exact ⟨parts,hit,enc,dec,good,link⟩

theorem binding {other : Bytes} (h : emit g = some bs) (ok : check g other) : other = bs :=
  Option.some.inj ((of_decide_eq_true ok).symm.trans h)

theorem compiled (h : compile source = some bs) :
    ∃ m g target, BIR.Generic.V31.decodeModule source = some m ∧ readProgram source = some g ∧
      g.p.entry = m.entry ∧ g.p.code = m.image.code ∧ emit g = some bs ∧
      encode target = some bs ∧ decode bs = some target ∧ target.validated := by
  obtain ⟨g,read,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hit,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,rest⟩ := guarded rest
  obtain ⟨_,eq⟩ := guarded rest
  cases eq
  obtain ⟨_,_,enc,dec,valid,_⟩ := emitted ok
  exact ⟨_,_,_,hit,read,rfl,rfl,ok,enc,dec,valid⟩

end Oath.Wasm.Structural.Heap
