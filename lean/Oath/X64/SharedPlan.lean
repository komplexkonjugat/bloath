import Oath.X64.SharedBounds

/- A link selects one BIR root. Follow only calls of selected frames
   before computing any layout, storage requirement or constant pool.
   The v32 reader checks the container; typing, ownership, dominance
   and the authority for Proved annotations remain source obligations. -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Generic
open Oath.BIR.Opt.Release (Export Platform)
set_option backward.match.sparseCases false

def dependencies (f : V31.Function) : List Nat :=
  f.blocks.flatMap fun b => b.rows.filterMap fun r => match r.op with
    | .Call _ g _ => some g
    | _ => none

def reach (m : V31.Module) : Nat → List Nat → List Nat
  | 0,seen => seen
  | n+1,seen =>
    let next := m.frames.flatMap fun f =>
      if seen.contains f.fn.id then dependencies f.fn else []
    let more := next.eraseDups.filter fun i => !seen.contains i
    if more.isEmpty then seen else reach m n (more ++ seen)

def selected (m : V31.Module) :=
  let ids := reach m m.frames.length [m.entry]
  {m with frames := m.frames.filter fun f => ids.contains f.fn.id}

theorem isolation (h : f ∈ (selected m).frames) :
    f ∈ m.frames ∧ (reach m m.frames.length [m.entry]).contains f.fn.id = true :=
  List.mem_filter.mp h

inductive Plan where
  | storage (p : Storage.Plan)
  | heap (p : Heap.Plan)
  | numeric (p : Numeric.Plan)

def Plan.base : Plan → Storage.Plan
  | .storage p => p
  | .heap p => p.toPlan
  | .numeric p => p.toPlan

def Plan.pool : Plan → Octets
  | .heap p => p.pool.bytes
  | _ => []

def Plan.entry (p : Plan) : Export := p.base.exportFn
def Plan.program (p : Plan) := p.base.program

def plan (m : V31.Module) : Option Plan :=
  let v := selected m
  (Storage.plan v).map Plan.storage <|> (Heap.plan v).map Plan.heap <|>
    (Numeric.plan v).map Plan.numeric

-- A loader-patched pool address is available at [R10+16] even
-- across allocator calls. Only the pool offset goes in a text field.
def literal (off delta n : Nat) : Asm :=
  [.fixed (field [0x49] 0x8b ⟨1,0,2⟩ (disp := 16)),
   modReg 0x81 0 0 [0x48] delta,save 0 off,mov 0 n,save 0 (off+8)]

def heapRow (p : Heap.Plan) (l : Storage.Layout) (k : Site) (a : Action) : Option Asm := do
  match a with
  | .strConst d xs =>
    let off ← Heap.text l d
    let delta ← Heap.Pool.find 0 xs p.pool
    guard (BIR.Generic.validText xs && delta+xs.length ≤ p.pool.bytes.length)
    return literal off delta xs.length ++ [jump (.site {k with pc := k.pc+1})]
  | _ => Heap.row imports p l k a

def Plan.row (p : Plan) (l : Storage.Layout) (k : Site) (a : Action) := match p with
  | .storage s => Storage.row s l k a
  | .heap s => heapRow s l k a
  | .numeric s => Numeric.row s l k a

def Plan.header (p : Plan) (l : Storage.Layout) := match p with
  | .storage s => Storage.header s l
  | .heap s => Heap.header s l
  | .numeric s => Numeric.header s l

def Plan.leave (p : Plan) (l : Storage.Layout) := match p with
  | .storage s => some ([Part.mark (.fault l.fn.id 3)] ++ raise l.fn.id 3 ++
      Structural.leave s.program l.fn)
  | .heap s => Heap.epilogue s l
  | .numeric s => Numeric.epilogue s l

def Plan.labelled (p : Plan) (x : Site × Instruction) : Option Asm := do
  let l ← p.base.find x.1.definition
  return Part.mark (.site x.1) :: (← p.row l x.1 x.2.action)

def Plan.order (p : Plan) :=
  p.base.layouts.filter (fun l => l.fn.id == p.program.entry) ++
  p.base.layouts.filter (fun l => l.fn.id != p.program.entry)

-- Check the domain of every lowering rule, including cold blocks.
def Plan.supports (p : Plan) :=
  p.order.all (fun l => (p.header l).isSome && (p.leave l).isSome) &&
  p.program.code.all (fun x => (p.labelled x).isSome)

def Plan.asm (p : Plan) :=
  (p.order.filterMap p.header).flatten ++ (p.program.code.filterMap p.labelled).flatten ++
    (p.order.filterMap p.leave).flatten

def Plan.symbols (p : Plan) : Option Labels := do
  let locals ← layout bodyPC p.asm
  guard (imports.labels.all fun (k,_) => (address locals k).isNone)
  return imports.labels ++ locals

def Plan.fits (p : Plan) (m : V31.Module) :=
  let src := (selected m).image
  decide (p.program.entry = m.entry ∧ p.entry.id = m.entry ∧
    m.names.lookup m.entry = some p.entry.symbol ∧ p.entry.symbol ≠ [] ∧
    p.program.code = src.code ∧ p.pool.length ≤ poolSize) &&
  p.base.layouts.all (Storage.fits p.program) &&
  p.symbols.any fun ls =>
    decide (address ls (.entry m.entry) = some bodyPC) &&
      limits ls (starts bodyPC p.asm) bodyPC p.asm

def Supported (m : V31.Module) : Prop := (plan m).any Plan.supports = true
def WellFormed (m : V31.Module) : Prop :=
  (m.linked && decide (m.target = Platform.linux.name) && (plan m).all (·.fits m)) = true

instance (m : V31.Module) : Decidable (Supported m) := by unfold Supported; infer_instance
instance (m : V31.Module) : Decidable (WellFormed m) := by unfold WellFormed; infer_instance

def build (p : Plan) : Option Numeric.Binary := do
  let ls ← p.symbols
  return object ls (← place ls bodyPC p.asm)

def compile (m : V31.Module) : Option (Plan × Numeric.Binary) := do
  guard (m.linked && decide (m.target = Platform.linux.name))
  let p ← plan m
  guard (p.supports && p.fits m)
  return (p,← build p)

def emitElf (m : V31.Module) : Option Bytes := do
  let (p,t) ← compile m
  return serialize t.listing.bytes p.pool

theorem assemble_total {p : Plan} (ok : p.fits m = true) :
    ∃ t, build p = some t ∧ Linked p.asm t ∧ t.listing.bytes.length ≤ bodySize ∧
      address t.listing.symbols (.entry m.entry) = some bodyPC := by
  obtain ⟨ls,syms,both⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨addr,lim⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨pieces,h,cap,edges⟩ := close_edges lim
  exact ⟨object ls pieces,by simp only [build,syms,bind,Option.bind,h]; rfl,
    linked h edges,cap,of_decide_eq_true addr⟩

theorem compile_total (support : Supported m) (wf : WellFormed m) :
    ∃ p t, compile m = some (p,t) := by
  obtain ⟨p,h,s⟩ := (Option.any_eq_true ..).mp support
  obtain ⟨env,all⟩ := Bool.and_eq_true_iff.mp wf
  have fits := (Option.all_eq_true ..).mp all p h
  obtain ⟨t,code,_⟩ := assemble_total fits
  exact ⟨p,t,by simp only [compile,env,guard,ite_true,bind,Option.bind,h,s,fits,Bool.and_self,code]; rfl⟩

end Oath.X64.Structural.DSO
