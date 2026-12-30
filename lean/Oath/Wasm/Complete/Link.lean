import Oath.Wasm.Complete.Registers
import Oath.Wasm.Complete.Services

/- A link has a CFG component with arbitrary direct calls and a list
   of independent trace roots. Their definition IDs are local to the
   input links. Their export symbols share one final namespace.

   Service indices (if needed), untouched definitions, cold handler,
   private specializations, CFG exports, then trace exports. -/
namespace Oath.Wasm.Structural.Complete
open Wrappers (Sibling EntrySpec Table)
open Linear (Image Space Ram)
set_option backward.match.sparseCases false

inductive Fragment where
  | heap | registers
  deriving DecidableEq

structure Leaf where
  kind : Fragment
  p : Program
  entry : EntrySpec
  widths : List Nat

inductive Trace where
  | heap (parts : List Heap.Part)
  | registers (body : Float.Body)

def Leaf.heap (a : Leaf) : Heap.Image := ⟨a.p,a.widths.length⟩
def Leaf.fp (a : Leaf) : Float.Image := ⟨a.p,a.widths⟩
def Leaf.layout (a : Leaf) := a.fp.layout
def plain : Linear.Plan := ⟨[],[],0⟩

def Leaf.trace (a : Leaf) : Option Trace :=
  match a.kind with
  | .heap => Trace.heap <$> a.heap.parts
  | .registers => Trace.registers <$> a.fp.body

def Trace.code (i : Nat) : Trace → List Instr
  | .heap ps => Services.code i ps
  | .registers b => b.ops

def Trace.locals : Trace → Nat
  | .heap ps => 2*ps.length
  | .registers b => b.count+1

def Leaf.tests (a : Leaf) (s : Space) (i : Nat) :=
  Wrappers.guards s plain a.layout i a.entry.params

def Leaf.body (a : Leaf) (s : Space) (i : Nat) (t : Trace) : Body :=
  ⟨[(t.locals,.i64)],Linear.prefixOps [Wrappers.latch] ++
    (a.tests s i ++ .nop::t.code i)⟩

-- A trace has exactly one defined call target, the common handler.
-- Only heap traces admit the three additional open service calls.
def Trace.allowed (i k : Nat) : Trace → Bool
  | .heap _ => k == i || k < 3
  | .registers _ => k == i

def shadow (m : Module) : Module :=
  {m with memories := [⟨1,some 1⟩],globals := []}

def Trace.ready (a : Leaf) (i : Nat) (c : Site) : Trace → Bool
  | .heap ps => decide (c.m.imports = Heap.imports ∧ c.m.types.head? = some (signatureOf 3)) &&
      Services.readyAt i c ps
  | .registers b =>
    let d := {c with m := shadow c.m}
    b.ops.all Registers.register && (store d.m).typesOK &&
      (d.m.definition d.fn.index == some d.fn) && Float.slots d a.widths.length b.count &&
      d.ready Float.exitOps [.i64] && Linear.ready d Float.exitOps b.code

def Leaf.link (a : Leaf) (s : Space) (i : Nat) (m : Module) (k : Nat) (t : Trace) :=
  (m.definition k).any fun f =>
    let c := (top m f).site
    let body := t.code i
    decide (m.exported a.entry.symbol = some k ∧ f.body = a.body s i t) &&
      (m.definition f.index == some f) && a.layout.matchesFn c &&
      Wrappers.consistent plain a.layout a.entry &&
      (f.body.ops.all fun op => (m.targets op).all fun j => t.allowed i j) &&
      c.ready f.body.ops [] && Wrappers.latchOK c (a.tests s i ++ .nop::body) &&
      Wrappers.guardsOK s plain a.layout i c (.nop::body) a.entry.params &&
      c.ready (.nop::body) [] && c.ready body [] && t.ready a i c

structure Bundle where
  cfg : Image
  entries : List EntrySpec
  leaves : List Leaf
  others : List Sibling

def Bundle.service (p : Bundle) := p.leaves.any (·.kind == .heap)
def Bundle.base (p : Bundle) := if p.service then 3 else 0
def Bundle.table (p : Bundle) :=
  -- Keep the full code for source execution, but specialize callees
  -- only for call sites in the selected closure.
  let g := p.cfg
  let rows := g.p.code.filter fun (k,_) => g.p.functions.any (·.id == k.definition)
  Wrappers.table {g with p := {g.p with code := rows}} (p.base+p.others.length) p.entries

def Bundle.eligible (p : Bundle) :=
  !(p.entries.isEmpty && p.leaves.isEmpty) &&
    decide ((p.entries.map (·.id)).Nodup ∧ (p.cfg.p.functions.map Layout.id).Nodup) &&
    (!p.service || (p.cfg.space.pages == Heap.pages && p.cfg.space.floor ≤ Heap.literals &&
      p.cfg.frames.all fun (_,d) => Heap.heapStop + d.budget ≤ p.cfg.space.top))

structure Parts where
  original : List Body
  linear : List (Signature × Body)
  traces : List Trace

def Bundle.place (p : Bundle) (d : Parts) := p.base+p.others.length+d.linear.length

def Bundle.file (p : Bundle) (d : Parts) : File :=
  let names := (p.others.zipIdx p.base).filterMap fun (s,i) =>
    s.name.map (fun n => Export.mk n .func i)
  let cfg := p.entries.map (fun e => Export.mk e.symbol .func (p.table.root e))
  let extras := (p.leaves.zipIdx (p.place d)).map fun (a,k) => Export.mk a.entry.symbol .func k
  let bodies := (p.leaves.zip d.traces).map fun (a,t) =>
    (signatureOf a.widths.length,a.body p.cfg.space p.table.handler t)
  ⟨p.service,p.cfg.space.pages,names ++ cfg ++ extras ++ [⟨memoryName,.memory,0⟩],
    p.others,d.original,d.linear ++ bodies⟩

def Bundle.isolated (p : Bundle) (d : Parts) :=
  let m := (p.file d).module
  d.original.all fun b => b.ops.all fun op => (m.targets op).all fun k =>
    p.base ≤ k && k < p.table.handler

def Bundle.linked (p : Bundle) (d : Parts) (m : Module) :=
  Wrappers.linkedOK p.cfg p.table m &&
    ((p.leaves.zipIdx (p.place d)).zip d.traces).all fun ((a,k),t) =>
      a.link p.cfg.space p.table.handler m k t

-- Source lowering and annotated layout are separate from binary
-- production. Neither phase invokes parse, decode or validate on the
-- generated code. A malformed original sibling fails at its own reader.
def Bundle.lower (p : Bundle) : Option Parts := do
  let original ← p.others.mapM Sibling.read
  let linear ← Wrappers.pieces p.cfg p.table
  let traces ← p.leaves.mapM Leaf.trace
  return ⟨original,linear,traces⟩

def Bundle.wellFormed (p : Bundle) (d : Parts) :=
  let f := p.file d
  p.eligible && p.isolated d && f.fits && f.typed && p.linked d f.module

def emit (p : Bundle) : Option Bytes := do
  let d ← p.lower
  guard (p.wellFormed d)
  return (p.file d).encode

def check (p : Bundle) (input : Bytes) :=
  p.lower.any fun d =>
    let f := p.file d
    p.wellFormed d && (validate input).any fun m =>
      decide (m = f.module) && p.linked d m && decide (input = f.encode)

-- The support relation is indexed by the lowered rows and layouts,
-- never by output bytes or a verdict of either binary checker.
structure Supported (p : Bundle) (d : Parts) : Prop where
  siblings : p.others.mapM Sibling.read = some d.original
  cfg : Wrappers.pieces p.cfg p.table = some d.linear
  traces : p.leaves.mapM Leaf.trace = some d.traces
  eligible : p.eligible
  isolated : p.isolated d
  fits : (p.file d).fits
  typed : (p.file d).typed
  linked : p.linked d (p.file d).module

variable {p : Bundle} {d : Parts} {bs : Bytes} {a : Leaf}

theorem Supported.lower (h : Supported p d) : p.lower = some d := by
  rw [Bundle.lower,h.siblings,Option.bind_eq_bind,Option.bind_some,h.cfg,
    Option.bind_eq_bind,Option.bind_some,h.traces,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem Supported.layout (h : Supported p d) : p.wellFormed d := by
  simp only [Bundle.wellFormed,h.eligible,h.isolated,h.fits,h.typed,h.linked,Bool.and_self]

theorem Supported.valid (h : Supported p d) : (p.file d).module.validated :=
  File.validation h.siblings h.typed

theorem Supported.decoded (h : Supported p d) : decode (p.file d).encode = some (p.file d).module :=
  (validator_complete h.siblings h.fits h.typed).1

theorem completeness (h : Supported p d) :
    let f := p.file d
    emit p = some f.encode ∧ parse f.encode = some f.module ∧ decode f.encode = some f.module ∧
      validate f.encode = some f.module ∧ check p f.encode := by
  have val := (validator_complete h.siblings h.fits h.typed).2
  refine ⟨?_,serialization h.siblings h.fits,h.decoded,val,?_⟩
  · rw [emit,h.lower,Option.bind_eq_bind,Option.bind_some,h.layout]; rfl
  · rw [check,h.lower]
    change (p.wellFormed d && (validate (p.file d).encode).any _) = true
    rw [h.layout,val]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,h.linked⟩,decide_eq_true rfl⟩⟩

theorem emitted (ok : emit p = some bs) : ∃ d, Supported p d ∧ bs = (p.file d).encode := by
  obtain ⟨d,lower,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨layout,eq⟩ := guarded more
  cases eq
  obtain ⟨_,orig,tail⟩ := Option.bind_eq_some_iff.mp lower
  obtain ⟨_,lin,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,trace,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  simp only [Bundle.wellFormed,Bool.and_eq_true_iff] at layout
  obtain ⟨⟨⟨⟨eligible,iso⟩,fits⟩,typed⟩,link⟩ := layout
  exact ⟨_,⟨orig,lin,trace,eligible,iso,fits,typed,link⟩,rfl⟩

theorem exact_binding : check p bs ↔ emit p = some bs := by
  constructor
  · intro test
    obtain ⟨d,get,more⟩ := any_some test
    obtain ⟨good,ok⟩ := Bool.and_eq_true_iff.mp more
    obtain ⟨_,_,hit⟩ := any_some ok
    cases of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
    rw [emit,get,Option.bind_eq_bind,Option.bind_some,good]; rfl
  · intro ok
    obtain ⟨_,h,rfl⟩ := emitted ok
    exact (completeness h).2.2.2.2

theorem preserved (h : Supported p d) :
    let f := p.file d
    let m := f.module
    m.code.take p.others.length = d.original ∧
    m.types.tail.take p.others.length = p.others.map Sibling.sig ∧
    (∃ start tail, f.encode = start ++ sectionBytes 10
      (uleb 5 m.code.length ++ (p.others.flatMap Sibling.bytes ++ tail))) ∧
    ∀ b ∈ d.original, ∀ op ∈ b.ops, ∀ k ∈ m.targets op, p.base ≤ k ∧ k < p.table.handler := by
  refine ⟨List.take_left' (Wrappers.sibling_count h.siblings),
    List.take_left' (List.length_map _),?_,?_⟩
  · exact ⟨magic ++ (p.file d).header,_,by rw [List.append_assoc]; rfl⟩
  · intro b hb op ho k hk
    have range := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.isolated _ hb) _ ho) _ hk
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp range).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp range).2⟩

end Oath.Wasm.Structural.Complete
