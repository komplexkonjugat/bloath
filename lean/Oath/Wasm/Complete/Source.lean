import Oath.Wasm.Complete.Rows

/- The consumer chooses the roots, their public names and the original
   framed siblings. Bind all three lowering paths to one decoded link.
   The closure determines which frames need layouts. Source execution
   continues to use the original code, including its call-site origins. -/
namespace Oath.Wasm.Structural.Complete
open BIR.Generic
open BIR.Opt.Release (exportAt)
open Wrappers (Sibling EntrySpec)
set_option backward.match.sparseCases false

structure Selection where
  functions : List V31.Named
  traces : List (Fragment × V31.Named)
  others : List Sibling
  callerEnd : Nat := pageSize

def Selection.roots (s : Selection) := s.functions ++ s.traces.map Prod.snd

def expand (m : V31.Module) : Nat → List Nat → List Nat → List Nat
  | 0,_,seen | _+1,[],seen => seen
  | fuel+1,front,seen =>
    let next := (m.frames.flatMap fun f => if front.contains f.fn.id then
      BIR.Generic.Recursion.targets f.fn else []).eraseDups.filter (!seen.contains ·)
    expand m fuel next (next ++ seen)

def Selection.frames (s : Selection) (m : V31.Module) :=
  let seeds := s.functions.map Prod.fst
  let ids := expand m m.frames.length seeds seeds
  m.frames.filter (fun f => ids.contains f.fn.id)

def leafAt (m : V31.Module) (code : Code) (r : Fragment × V31.Named) : Option Leaf := do
  let f ← m.frames.find? (·.fn.id == r.2.1)
  let e ← exportAt m r.2
  guard (Linear.signatureOK f.fn && f.fn.params.length ≤ f.fn.slots.length)
  let word : Bool := match r.1 with
    | .heap => scalarType m.types false f.fn.result &&
        f.fn.params.all (fun a => scalarType m.types false a.ty)
    | .registers => Float.wordType m.types f.fn.result &&
        f.fn.params.all (fun a => Float.wordType m.types a.ty)
  guard word
  let widths ← e.params.mapM fun
    | (_, .word w) => some w
    | _ => none
  return ⟨r.1,⟨e.id,[],code⟩,e,widths⟩

abbrev FramePlan := Layout × Linear.Plan

def arrange (s : Selection) (m : V31.Module) (code : Code) (fs : List FramePlan)
    (es : List EntrySpec) (leaves : List Leaf) : Bundle :=
  let program : Program := ⟨m.entry,fs.map Prod.fst,code⟩
  let plans := (List.range fs.length).foldl (fun ps _ => Linear.charge program ps)
    (fs.map fun (l,d) => (l.id,d))
  let peak := plans.foldl (fun n pair => max n pair.2.budget) 0
  let pages := if leaves.any (·.kind == .heap) then Heap.pages
    else (s.callerEnd + peak + (pageSize-1)) / pageSize
  ⟨⟨program,⟨pages,s.callerEnd⟩,plans⟩,es,leaves,s.others⟩

def Selection.read (s : Selection) (m : V31.Module) : Option Bundle := do
  guard (s.roots.map Prod.fst).Nodup
  let code := m.image.code
  let fs ← (s.frames m).mapM fun f => Linear.readFrame m f.fn
  let es ← s.functions.mapM (exportAt m)
  let leaves ← s.traces.mapM (leafAt m code)
  return arrange s m code fs es leaves

def readProgram (src : Bytes) (s : Selection) := V31.decodeModule src >>= s.read
def compile (src : Bytes) (s : Selection) := readProgram src s >>= emit
def accept (src : Bytes) (s : Selection) (bs : Bytes) :=
  (readProgram src s).any fun p => check p bs

variable {src bs : Bytes} {s : Selection} {m : V31.Module} {p : Bundle} {d : Parts}
  {a : Leaf} {r : Fragment × V31.Named}

theorem selected (h : leafAt m m.image.code r = some a) :
    exportAt m r.2 = some a.entry ∧ a.kind = r.1 ∧ a.p.entry = a.entry.id ∧
      a.p.code = m.image.code := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,name,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,tail⟩ := guarded tail
  obtain ⟨_,tail⟩ := guarded tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  exact ⟨name,rfl,rfl,rfl⟩

theorem memberOfMap {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {y : β}
    (ok : xs.mapM f = some ys) (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases ok; contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,rest,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rcases List.mem_cons.mp mem with rfl|sub
    · exact ⟨_,.head _,one⟩
    obtain ⟨_,inside,read⟩ := ih rest sub
    exact ⟨_,.tail _ inside,read⟩

structure Bound (s : Selection) (m : V31.Module) (p : Bundle) : Prop where
  original : p.others = s.others
  code : p.cfg.p.code = m.image.code
  frames : ∃ fs, (s.frames m).mapM (fun f => Linear.readFrame m f.fn) = some fs ∧
    p.cfg.p.functions = fs.map Prod.fst
  symbols : s.functions.mapM (exportAt m) = some p.entries
  traces : s.traces.mapM (leafAt m m.image.code) = some p.leaves

theorem Selection.bound (h : s.read m = some p) : Bound s m p := by
  obtain ⟨_,more⟩ := guarded h
  obtain ⟨_,frames,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,exports,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,traces,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨rfl,rfl,⟨_,frames,rfl⟩,exports,traces⟩

theorem Bound.leaf (h : Bound s m p) (inside : a ∈ p.leaves) :
    (∃ r ∈ s.traces, exportAt m r.2 = some a.entry ∧ a.kind = r.1) ∧
      a.p.entry = a.entry.id ∧ a.p.code = m.image.code := by
  obtain ⟨r,mem,row⟩ := memberOfMap h.traces inside
  obtain ⟨name,kind,rest⟩ := selected row
  exact ⟨⟨r,mem,name,kind⟩,rest⟩

theorem binding : accept src s bs ↔ compile src s = some bs := by
  unfold accept compile
  cases readProgram src s with
  | none => exact ⟨nofun,nofun⟩
  | some p => exact exact_binding

theorem compiled (ok : compile src s = some bs) :
    ∃ m p d, V31.decodeModule src = some m ∧ s.read m = some p ∧ Bound s m p ∧
      Supported p d ∧ bs = (p.file d).encode := by
  obtain ⟨_,read,built⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,decoded,input⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,h,eq⟩ := emitted built
  exact ⟨_,_,_,decoded,input,Selection.bound input,h,eq⟩

end Oath.Wasm.Structural.Complete
