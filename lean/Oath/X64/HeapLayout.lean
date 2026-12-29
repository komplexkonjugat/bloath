import Oath.X64.HeapService

/- The storage planner owns offsets and stack probes. Opaque homes have
   no projectable arms. The side table records the scalar element width
   of each buffer, including the single-field Vec wrapper. -/
namespace Oath.X64.Structural.Heap
open Oath.BIR (Loc)
open Oath.BIR.Generic
open Storage (Format Table)
abbrev Layout := Storage.Layout
set_option backward.match.sparseCases false

def vector : Format := .product 24 0 []
def string : Format := .product 16 0 []

def width (m : V31.Module) (ts : Table) (k : V31.Kind) : Option Nat := do
  let t ← match k with
    | .record id => do
      let [i] ← (m.structs.filterMap (V31.StructDef.layout m.types)).lookup id | none
      V31.nth m.types i
    | _ => some k
  let .buffer elem := t | none
  let .word w ← ts.lookup elem | none
  guard (scalar w)
  return w

-- A view is an ABI value only. Products containing views or heap
-- descriptors would require a recursive ownership and cleanup plan.
def plain : Format → Bool
  | .view _ | .product _ _ [] => false
  | _ => true

def resolveType (m : V31.Module) (ts : Table) (k : V31.Kind) : Option Format := do
  if k = .text then return string
  if (width m ts k).isSome then return vector
  let f ← Storage.resolveType m ts k
  if let .product _ _ arms := f then
    guard (!arms.isEmpty && arms.all fun (_,ids) => ids.all fun i => (ts.lookup i).any plain)
  return f

def formats (m : V31.Module) : Table :=
  let rec loop : Nat → Table → Table
    | 0,ts => ts
    | n+1,ts =>
      let next := m.types.zipIdx.foldl (fun acc (k,i) =>
        if (acc.lookup i).isSome then acc else
        match resolveType m acc k with
        | some t => (i,t)::acc
        | none => acc) ts
      if next.length == ts.length then ts else loop n next
  loop m.types.length []

abbrev Owners := List (Loc × Nat)

def owners (m : V31.Module) (ts : Table) (f : V31.Function) : Owners :=
  let slots := f.slots.zipIdx.map fun (s,i) => (Loc.slot i,s.ty)
  let regs := f.regs.zipIdx.map fun (ty,i) => (Loc.reg i,ty)
  (slots ++ regs).filterMap fun (x,i) => do
    return (x,← width m ts (← V31.nth m.types i))

abbrev Pool := List (List Nat)

def Pool.bytes (pool : Pool) : Octets := pool.flatten.map Nat.toUInt8

def Pool.find (base : Nat) (xs : List Nat) : Pool → Option Nat
  | [] => none
  | ys::pool => if xs = ys then some base else Pool.find (base+ys.length) xs pool

structure Plan extends Storage.Plan where
  buffers : List (Nat × Owners)
  pool : Pool

def Plan.width (p : Plan) (l : Layout) (x : Loc) : Option Nat := do
  (← p.buffers.lookup l.fn.id).lookup x

def Plan.home (p : Plan) (l : Layout) (x : Loc) (w : Nat) : Option Nat := do
  let a ← l.get x
  guard (a.fmt = vector ∧ p.width l x = some w ∧ scalar w = true)
  return a.off

def Plan.allocations (p : Plan) (l : Layout) : Option (List (Nat × Nat)) :=
  (l.homes.filter fun (_,a) => decide (a.fmt = vector)).mapM fun (x,_) => do
    let w ← p.width l x
    return (← p.home l x w,w)

def constants (code : BIR.Generic.Code) : Pool :=
  code.filterMap fun (_,i) => match i.action with
    | .strConst _ xs => some xs
    | _ => none

def plan (m : V31.Module) : Option Plan := do
  let fs ← m.frames.mapM fun ff => do return (ff.fn,← Storage.abi m ff.fn)
  let out := fs.foldl (fun n f => max n ((Storage.channels f.2).length-6)) 0
  let ts := formats m
  let ls ← fs.mapM fun (f,ps) => do
    let l ← Storage.arrange ts out f ps
    -- Preserve both result channels across cleanup calls.
    return {l with fn := {l.fn with regs := l.fn.regs ++ [65,65]}}
  let p : Program := ⟨m.entry,ls.map (·.fn),m.image.code⟩
  guard (ls.all fun l => Storage.fits p l && l.fn.id < 2^32 &&
    l.homes.all fun (_,a) => a.endAt+16 ≤ (l.fn.frame p).locals)
  let entry ← ls.find? fun l => l.fn.id == m.entry
  let name ← m.names.lookup m.entry
  let buffers := fs.map fun (f,_) => (f.id,owners m ts f)
  return ⟨⟨p,ts,ls,⟨m.entry,name,entry.params⟩⟩,buffers,constants p.code⟩

def read (bir : V31.Bytes) : Option Plan := do
  let m ← V31.decodeModule bir
  guard (m.target = BIR.Opt.Release.Platform.linux.name)
  plan m

theorem linked (ok : read bir = some p) :
    ∃ m, V31.decodeModule bir = some m ∧ V31.decode bir = some m.image ∧
      m.target = BIR.Opt.Release.Platform.linux.name ∧ plan m = some p ∧
      p.program.code = m.image.code ∧ p.program.entry = m.entry ∧ p.pool = constants m.image.code ∧
      ∀ l ∈ p.layouts, Storage.fits p.program l = true ∧
        ∀ x a, (x,a) ∈ l.homes → a.endAt+16 ≤ (l.fn.frame p.program).locals := by
  obtain ⟨m,decode,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · next target =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨m,decode,Option.map_eq_some_iff.mpr ⟨_,decode,rfl⟩,target,h,?_⟩
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next valid =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine ⟨rfl,rfl,rfl,?_⟩
      intro l mem
      have hit := List.all_eq_true.mp valid _ mem
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hit
      exact ⟨hit.1.1,fun x a ha => hit.2 (x,a) ha⟩
    · contradiction
  · contradiction

end Oath.X64.Structural.Heap
