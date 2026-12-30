import Oath.Source.Package

/- Types are interned in dependency order. A reference here is an index
   into the source type table, never an id supplied by a linked image. -/
namespace Oath.Source
set_option backward.match.sparseCases false

inductive Target where
  | wasm32 | linux64
  deriving DecidableEq

def Target.pointer : Target → Nat | .wasm32 => 4 | .linux64 => 8
def Target.limit (t : Target) := 2 ^ (8*t.pointer-1) - 1

abbrev Idx := Nat

structure Member where
  name : Bytes
  ty : Idx
  hidden : Bool := false
  deriving DecidableEq

structure Arm where
  name : Bytes
  fields : List Member
  positional : Bool
  deriving DecidableEq

inductive Form where
  | unit | boolean | text
  | int (bits : Nat) (signed : Bool)
  | float (bits : Nat)
  | lanes (bits count : Nat) (mask : Bool)
  | array (elem : Idx) (length : Nat)
  | slice (elem : Idx)
  | view (elem : Idx)
  | buffer (elem : Idx)
  | vec (elem buffer : Idx)
  | tuple (items : List Idx)
  | record (id : Symbol) (args : List Idx) (fields : List Member) (copy : Bool)
  | enumeration (id : Symbol) (args : List Idx) (arms : List Arm) (copy : Bool)
  deriving DecidableEq

-- A comparison produces simd<bool, count>. Intern its byte lanes
-- independently of the floating-point type that produced them.
def Form.mask (count : Nat) : Form := .lanes 8 count true

def Form.children : Form → List Idx
  | .array i _ | .slice i | .view i | .buffer i => [i]
  | .vec i b => [i,b]
  | .tuple ts => ts
  | .record _ args fs _ => args ++ fs.map Member.ty
  | .enumeration _ args arms _ => args ++ arms.flatMap (fun a => a.fields.map Member.ty)
  | _ => []

structure Part where
  offset : Nat
  size : Nat
  align : Nat
  deriving DecidableEq

structure Niche where
  offset : Nat
  width : Nat
  first : Nat
  count : Nat
  deriving DecidableEq

structure VariantPlan where
  -- none denotes the payload supplying the niche, not a missing arm.
  discriminant : Option Nat
  payload : Nat
  fields : List Part
  deriving DecidableEq

structure Plan where
  size : Nat
  align : Nat
  fields : List Part := []
  tag : Option Part := none
  variants : List VariantPlan := []
  stride : Option (Nat × Nat) := none
  niche : Option Niche := none
  drop : Bool := false
  deriving DecidableEq

structure Cell where
  form : Form
  plan : Plan
  deriving DecidableEq

abbrev Types := List Cell

def Part.fits (size : Nat) (p : Part) : Bool :=
  p.align > 0 && p.offset % p.align == 0 && p.offset + p.size ≤ size

def Plan.parts (p : Plan) :=
  p.fields ++ p.tag.toList ++ p.variants.flatMap VariantPlan.fields

def Plan.valid (target : Target) (p : Plan) : Bool :=
  [1,2,4,8,16].contains p.align && p.size % p.align == 0 &&
  p.size + (p.align-1) ≤ target.limit && p.parts.all (Part.fits p.size) &&
  p.stride.all (fun (n,s) => n*s == p.size) &&
  p.variants.all (fun a => a.payload ≤ p.size && a.discriminant.all fun n =>
    p.tag.any fun k => n < 2^(8*k.size))

def Plan.element (p : Plan) (i : Nat) : Option Nat := do
  let (n,s) ← p.stride
  guard (i < n)
  return i*s

private def up (n a : Nat) := (n+a-1)/a*a

private def before (x y : Plan × Nat) : Bool :=
  if x.1.align != y.1.align then x.1.align > y.1.align
  else if x.1.size != y.1.size then x.1.size > y.1.size
  else if x.1.niche.isSome != y.1.niche.isSome then x.1.niche.isSome
  else x.2 ≤ y.2

-- Only default structs reorder. Keep offsets indexed by source field
-- number even when the memory order differs.
def productPlan (ps : List Plan) (record : Bool) : Option Plan := do
  let order := if record then ordered before ps.zipIdx else ps.zipIdx
  let mut cursor := 0
  let mut align := 1
  let mut fields := []
  for (p,i) in order do
    let start := up cursor p.align
    fields := (i,Part.mk start p.size p.align)::fields
    align := max align p.align
    cursor := start+p.size
  let parts ← (List.range ps.length).mapM fun i => fields.lookup i
  return {size := up cursor align,align,fields := parts,drop := ps.any Plan.drop
          niche := if record && ps.length == 1 then ps.head?.bind Plan.niche else none}

private def tagged (ps : List Plan) : Plan :=
  let width := if ps.length ≤ 256 then 1 else if ps.length ≤ 65536 then 2 else 4
  let pa := ps.foldl (fun a p => max a p.align) 1
  let align := max pa width
  let fieldless := ps.all (·.fields.isEmpty)
  let shared := if fieldless then 0 else up width pa
  let full := up (max width (shared + ps.foldl (fun a p => max a p.size) 0)) align
  let tight := up (ps.foldl (fun a p =>
    if p.size == 0 then a else max a (up width p.align + p.size)) width) align
  let arms := ps.zipIdx.map fun (p,i) =>
    let off := if tight < full then up width p.align else shared
    VariantPlan.mk (some i) off (p.fields.map fun f => {f with offset := off+f.offset})
  let free := 2^(8*width)-ps.length
  {size := min full tight,align,tag := some ⟨0,width,width⟩,variants := arms,
   drop := ps.any Plan.drop
   niche := if fieldless && free > 0 then some ⟨0,width,ps.length,free⟩ else none}

private def nichePlan (ps : List Plan) (arms : List (List Plan)) : Option Plan := do
  let used := arms.length-1
  for (fields,i) in arms.zipIdx do
    let [p] := fields | continue
    let some n := p.niche | continue
    if n.count < used then continue
    -- Other payloads may share only the bytes preceding a length/capacity.
    unless arms.zipIdx.all (fun (fs,j) => i == j || fs.isEmpty ||
        (n.offset > 0 && fs.length == 1 && fs.all fun f => f.align ≤ 8 && f.size ≤ n.offset)) do
      continue
    let top := n.width == 8 && n.first ≥ 2^31 && n.first+n.count ≥ 2^64-2^31+1 && used > 0
    let first := if top then n.first+n.count-used else n.first
    let rest := if n.count == used then none else
      some {n with first := if top then n.first else n.first+used,count := n.count-used}
    let variants := ps.zipIdx.map fun (a,j) =>
      let tag := if j == i then none else some (first + (if j < i then j else j-1))
      VariantPlan.mk tag 0 a.fields
    return {size := p.size,align := p.align,tag := some ⟨n.offset,n.width,n.width⟩,
            variants,niche := rest,drop := ps.any Plan.drop}
  none

def sumPlan (arms : List (List Plan)) : Option Plan := do
  guard (!arms.isEmpty && arms.length ≤ 2^32)
  let ps ← arms.mapM (productPlan · false)
  let normal := tagged ps
  if let some compact := nichePlan ps arms then
    if compact.size ≤ normal.size then return compact
  return normal

private def handlePlan (t : Target) (pair : Bool) (start : Nat) : Plan :=
  let cap := if pair then [] else [Part.mk 16 8 8]
  {size := if pair then 16 else 24,align := 8,drop := !pair
   fields := ⟨0,t.pointer,t.pointer⟩ :: ⟨8,8,8⟩ :: cap
   niche := if t = .linux64 then some ⟨if pair then 8 else 16,8,start,2^64-start⟩ else none}

private def rawPlan (t : Target) (ts : Types) (f : Form) : Option Plan := do
  let child := fun i : Nat => (byIndex ts i).map Cell.plan
  guard (f.children.all (· < ts.length))
  match f with
  | .unit => return {size := 0,align := 1}
  | .boolean => return {size := 1,align := 1,niche := some ⟨0,1,2,254⟩}
  | .int bits _ | .float bits =>
    guard ([32,64].contains bits || ((f matches .int ..) && [8,16].contains bits))
    return {size := bits/8,align := bits/8}
  | .lanes bits count mask =>
    guard (0 < count && count ≤ 64)
    if mask then return {size := count,align := 1,stride := some (count,1)}
    guard ([32,64].contains bits)
    let size := count*(bits/8)
    return {size,align := if [2,4,8,16].contains count then min 16 size else bits/8,
            stride := some (count,bits/8)}
  | .text => return handlePlan t false (3*2^62)
  | .buffer _ => return handlePlan t false (2^48)
  | .slice _ => return handlePlan t true (2^63)
  | .view i =>
    if (← byIndex ts i).form matches .slice _ | .text then return handlePlan t true (2^63)
    return {size := t.pointer,align := t.pointer,niche := some ⟨0,t.pointer,0,1⟩}
  | .vec i buf =>
    guard ((← byIndex ts buf).form = .buffer i)
    productPlan [← child buf] true
  | .array i n =>
    guard (0 < n && n < 2^32)
    let elem ← child i
    return {size := n*elem.size,align := elem.align,stride := some (n,elem.size),drop := elem.drop}
  | .tuple items => productPlan (← items.mapM child) false
  | .record _ _ fields copy =>
    let p ← productPlan (← fields.mapM fun m => child m.ty) true
    guard (!copy || !p.drop)
    return p
  | .enumeration _ _ arms copy =>
    let p ← sumPlan (← arms.mapM fun a => a.fields.mapM fun m => child m.ty)
    guard (!copy || !p.drop)
    return p

def layout (t : Target) (ts : Types) (f : Form) : Option Plan := do
  let p ← rawPlan t ts f
  guard (p.valid t)
  return p

def validTypes (t : Target) (ts : Types) : Bool :=
  decide (ts.map Cell.form).Nodup && ts.zipIdx.all fun (c,i) =>
    c.form.children.all (· < i) && decide (layout t (ts.take i) c.form = some c.plan)

theorem layout_unique {t ts f x y} (hx : layout t ts f = some x)
    (hy : layout t ts f = some y) : x = y := Option.some.inj (hx.symm.trans hy)

theorem layout_checked {t ts f p} (h : layout t ts f = some p) : p.valid t = true := by
  unfold layout at h
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases hp : a.valid t <;> simp [hp,guard] at h
  · contradiction
  subst p
  exact hp

theorem layout_bounds {t ts f p} (h : layout t ts f = some p) :
    p.size + (p.align-1) ≤ t.limit ∧
    ∀ a ∈ p.parts, 0 < a.align ∧ a.offset % a.align = 0 ∧ a.offset + a.size ≤ p.size := by
  have ok := layout_checked h
  simp only [Plan.valid, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1.1.2,fun a ma => ?_⟩
  have b := ok.1.1.2 a ma
  simp only [Part.fits,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at b
  exact ⟨b.1.1,b.1.2,b.2⟩

theorem element_bounds {t ts f p i off n stride} (h : layout t ts f = some p)
    (hs : p.stride = some (n,stride)) (he : p.element i = some off) :
    i < n ∧ off = i*stride ∧ off+stride ≤ p.size := by
  have ok := layout_checked h
  simp only [Plan.valid,Bool.and_eq_true] at ok
  have sz := ok.1.2
  rw [hs] at sz
  have size := Nat.beq_eq_true_eq (n * stride) p.size
  have amount : n * stride = p.size := Eq.mp size sz
  by_cases lt : i < n
  · simp [Plan.element,hs,lt,guard] at he
    subst off
    exact ⟨lt,rfl,by rw [← Nat.succ_mul,← amount]; exact Nat.mul_le_mul_right _ lt⟩
  · simp [Plan.element,hs,lt,guard] at he
    contradiction

end Oath.Source
