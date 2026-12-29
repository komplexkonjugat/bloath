import Oath.X64.Flow

/- Private frame layout for the structural emitter. The ABI only sees
   scalar words and immutable (address,count) pairs. Aggregate offsets
   are internal to a function and never depend on a host C layout. -/
namespace Oath.X64.Structural.Storage
open Oath.BIR (Loc)
open Oath.BIR.Generic
open Oath.BIR.Opt.Release (Param)
set_option backward.match.sparseCases false

def stride (bits : Nat) := max 1 (bits/8)

inductive Format where
  | word (width : Nat)
  | owned (width count : Nat)
  | view (size : Option Nat)
  | product (header capacity : Nat) (arms : List (Form × List Nat))
  deriving DecidableEq

def Format.size : Format → Nat
  | .word _ => 8
  | .owned w n => 8*((stride w*n+7)/8)
  | .view _ => 16
  | .product h n _ => h+n

def Format.sequence : Format → Option Shape
  | .owned w n => some ⟨w,.owned n⟩
  | .view n => some ⟨32,.slice n⟩
  | _ => none

-- Only actual scalar locations have a width accepted by scalar rows.
def Format.bits : Format → Nat
  | .word w => w
  | _ => 65

abbrev Table := List (Nat × Format)

def product (ts : Table) (header : Nat) (arms : List (Form × List Nat)) : Option Format := do
  let sizes ← arms.mapM fun (_,ids) => do
    let fields ← ids.mapM fun i => ts.lookup i
    return (fields.map Format.size).sum
  return .product header (sizes.foldl max 0) arms

def resolveType (m : V31.Module) (ts : Table) : V31.Kind → Option Format
  | .unit => some (.word 0)
  | .boolean => some (.word 1)
  | .number t => if scalar t.bits then some (.word t.bits) else none
  | .array ty n => do
    let .word w ← ts.lookup ty | none
    guard (scalar w)
    return .owned w n
  | .slice ty => do
    guard (ts.lookup ty = some (.word 32))
    return .view none
  | .view ty => do
    match ← ts.lookup ty with
    | .owned 32 n => return .view (some n)
    | .view n => return .view n
    | _ => none
  | .tuple ids => product ts 0 [(.tuple,ids)]
  | .record id => do
    let ids ← (m.structs.filterMap (V31.StructDef.layout m.types)).lookup id
    product ts 0 [(.record id,ids)]
  | .enumeration id => do
    let e ← (m.enums.filterMap V31.EnumDef.layout).lookup id
    product ts 8 (e.variants.zipIdx.map fun (ids,k) => (.variant id k,ids))
  | _ => none

-- Resolve a finite DAG once. A cyclic or unknown type never acquires
-- a size. Sharing a sublayout does not expand a tree of copies.
def formats (m : V31.Module) : Table :=
  let pass := fun (ts : Table) => m.types.zipIdx.foldl (fun acc (k,i) =>
    if (acc.lookup i).isSome then acc else
    match resolveType m acc k with
    | some t => (i,t)::acc
    | none => acc) ts
  let rec loop : Nat → Table → Table
    | 0,ts => ts
    | n+1,ts =>
      let next := pass ts
      if next.length == ts.length then ts else loop n next
  loop m.types.length []

structure Place where
  off : Nat
  fmt : Format

def Place.endAt (p : Place) := p.off+p.fmt.size

def Place.children (p : Place) (ts : Table) (f : Form) : Option (List Place) := do
  let .product header _ arms := p.fmt | none
  let ids ← arms.lookup f
  let fields ← ids.mapM fun i => ts.lookup i
  let (_,xs) := fields.foldl (fun (n,acc) t => (n+t.size,Place.mk n t::acc))
    (p.off+header,[])
  return xs.reverse

def Place.project (p : Place) (ts : Table) : FieldPath → Option Place
  | [] => some p
  | (f,i)::path => do
    let q ← V31.nth (← p.children ts f) i
    guard (p.off ≤ q.off ∧ q.endAt ≤ p.endAt)
    q.project ts path

theorem projection (h : Place.project p ts path = some q) :
    p.off ≤ q.off ∧ q.endAt ≤ p.endAt := by
  induction path generalizing p with
  | nil => cases h; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons pair path ih =>
    rcases pair with ⟨f,i⟩
    rw [Place.project] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next limits =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨Nat.le_trans limits.1 (ih h).1,Nat.le_trans (ih h).2 limits.2⟩
    · contradiction

structure Layout where
  fn : Proc
  params : List (Nat × Param)
  homes : List (Loc × Place)

def Layout.get (l : Layout) (loc : Loc) := l.homes.lookup loc

def lanes : Param → Nat
  | .word _ => 1
  | .view _ => 2

abbrev Inputs := List (Nat × Param)

def abi (m : V31.Module) (f : V31.Function) : Option Inputs :=
  f.params.mapM (BIR.Opt.Release.parameter m f)

theorem parameter (h : abi m f = some inputs) (mem : arg ∈ f.params) :
    ∃ t ∈ inputs, BIR.Opt.Release.parameter m f arg = some t := by
  suffices ∀ xs ys, List.mapM (BIR.Opt.Release.parameter m f) xs = some ys →
      arg ∈ xs → ∃ t ∈ ys, BIR.Opt.Release.parameter m f arg = some t from
    this _ _ h mem
  intro xs
  induction xs with
  | nil => intro _ _ bad; contradiction
  | cons x xs ih =>
    intro ys ok inside
    rw [List.mapM_cons] at ok
    obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp inside with rfl|later
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨_,member,eq⟩ := ih _ rest later
      exact ⟨_,List.mem_cons_of_mem _ member,eq⟩

def channels (ps : Inputs) := ps.flatMap fun (s,t) => List.replicate (lanes t) s

-- Keep the scalar prefix at Proc.offset for reuse of the scalar ALU,
-- branches and epilogue. Additional qwords follow all named locations.
def arrange (ts : Table) (out : Nat) (f : V31.Function) (ps : Inputs) : Option Layout := do
  let .word result ← ts.lookup f.result | none
  guard (scalar result && (ps.map Prod.fst).eraseDups.length == ps.length)
  let slots ← f.slots.mapM fun s => do
    let t ← ts.lookup s.ty
    if let some (.view n) := ps.lookup s.id then return Format.view n
    return t
  let regs ← f.regs.mapM fun i => ts.lookup i
  let keys := (slots.zipIdx.map fun (t,i) => (Loc.slot i,t)) ++
    (regs.zipIdx.map fun (t,i) => (Loc.reg i,t))
  let start := 8*(out+keys.length)
  let (stop,homes) := keys.zipIdx.foldl (fun (endPos,acc) ((loc,t),i) =>
    match t with
    | .word _ => (endPos,(loc,Place.mk (8*(out+i)) t)::acc)
    | _ => (endPos+t.size,(loc,Place.mk endPos t)::acc)) (start,[])
  guard (stop+16+8*out < 2^31)
  let pad := List.replicate ((stop-start)/8) 65
  return ⟨⟨f.id,channels ps,slots.map Format.bits,regs.map Format.bits ++ pad,result⟩,ps,homes⟩

structure Plan where
  program : Program
  types : Table
  layouts : List Layout
  exportFn : BIR.Opt.Release.Export

def Plan.find (p : Plan) (id : Nat) := p.layouts.find? fun l => l.fn.id == id

def apart (a b : Place) := a.endAt ≤ b.off || b.endAt ≤ a.off

def fits (p : Program) (l : Layout) :=
  let n := (l.fn.frame p).locals
  n+8+8*p.outgoing < 2^31 && l.homes.all fun (x,a) =>
    8*p.outgoing ≤ a.off && a.endAt ≤ n && a.off % 8 == 0 && a.fmt.size % 8 == 0 &&
    (if a.fmt matches .word _ then a.off == l.fn.offset p x else true) &&
    l.homes.all fun (y,b) => decide (x = y) || apart a b

theorem contained (ok : fits p l = true) (mem : (x,a) ∈ l.homes) :
    8*p.outgoing ≤ a.off ∧ a.endAt ≤ (l.fn.frame p).locals ∧
      ∀ y b, (y,b) ∈ l.homes → x ≠ y → a.endAt ≤ b.off ∨ b.endAt ≤ a.off := by
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,apart] at hit
  exact ⟨hit.1.1.1.1.1,hit.1.1.1.1.2,fun y b h ne => (hit.2 _ h).resolve_left ne⟩

def plan (m : V31.Module) : Option Plan := do
  let fs ← m.frames.mapM fun ff => do return (ff.fn,← abi m ff.fn)
  let out := fs.foldl (fun n f => max n ((channels f.2).length-6)) 0
  let ts := formats m
  let ls ← fs.mapM fun (f,ps) => arrange ts out f ps
  let p : Program := ⟨m.entry,ls.map (·.fn),m.image.code⟩
  guard (ls.all (fits p))
  let entry ← ls.find? fun l => l.fn.id == m.entry
  let name ← m.names.lookup m.entry
  return ⟨p,ts,ls,⟨m.entry,name,entry.params⟩⟩

def read (bir : V31.Bytes) : Option Plan := do
  let m ← V31.decodeModule bir
  guard (m.target = BIR.Opt.Release.Platform.linux.name)
  plan m

theorem linked (ok : read bir = some p) :
    ∃ m, V31.decodeModule bir = some m ∧ V31.decode bir = some m.image ∧
      m.target = BIR.Opt.Release.Platform.linux.name ∧ plan m = some p ∧
      p.program.code = m.image.code ∧ p.program.entry = m.entry ∧
      ∀ l ∈ p.layouts, fits p.program l = true := by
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
      exact ⟨rfl,rfl,List.all_eq_true.mp valid⟩
    · contradiction
  · contradiction

end Oath.X64.Structural.Storage
