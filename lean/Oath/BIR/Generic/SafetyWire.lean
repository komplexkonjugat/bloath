import Oath.BIR.Generic.Entry
import Oath.BIR.Generic.SafetySound

/- The original v31 image and the bind.Pack plan are separate inputs.
   The plan cannot provide instructions, edges, parameter bounds or
   comparison provenance. The layout echo is checked before use. -/
namespace Oath.BIR.Generic.Safety
open Wire
set_option backward.match.sparseCases false

def scalar : V31.Kind → Option Integer
  | .unit => some ⟨0,false⟩
  | .boolean => some ⟨1,false⟩
  | .number t => some t
  | _ => none

def element (m : V31.Module) (i : Nat) : Option Integer := do
  let t ← (V31.nth m.types i).bind scalar
  guard (0 < t.bits)
  return t

def CellType.sequence (m : V31.Module) (elem : Nat) (storage : Storage) : Option CellType := do
  let t ← element m elem
  return ⟨t,some (.seq ⟨t.bits,storage⟩)⟩

def CellType.buffer (m : V31.Module) (elem : Nat) (shared : Bool) : Option CellType := do
  let t ← element m elem
  return ⟨t,some (.buf t.bits shared)⟩

-- A view carries its referent's extent. A register and an owned array
-- slot have value semantics; a borrowed fixed array is a read-only view.
def describe (m : V31.Module) (ty role : Nat) : Option CellType := do
  let k ← V31.nth m.types ty
  match k with
  | .array i n =>
    guard (role ≠ 5)
    CellType.sequence m i (if role = 4 then .slice (some n) else .owned n)
  | .slice i =>
    guard (role ≠ 5)
    CellType.sequence m i (.slice none)
  | .view parent =>
    guard (role = 4 ∨ role = 1 ∨ role = 0)
    match ← V31.nth m.types parent with
    | .array i n => CellType.sequence m i (.slice (some n))
    | .slice i => CellType.sequence m i (.slice none)
    | _ => none
  | .buffer i => CellType.buffer m i (role == 5)
  | .record id =>
    let [r] := m.structs.filter (·.id == id) | none
    let some (_,[field]) := r.layout m.types | none
    let some (.buffer i) := V31.nth m.types field | none
    CellType.buffer m i (role == 5)
  | _ =>
    guard (role ≠ 5)
    return ⟨← scalar k,none⟩

def parameter (m : V31.Module) (f : V31.Function) (arg : V31.Parameter) : Option (Loc × CellType) := do
  let s ← V31.nth f.slots arg.slot
  guard (s.id = arg.slot ∧ s.ty = arg.ty)
  let t ← describe m s.ty s.kind
  match ← V31.nth m.types arg.ty with
  | .view _ => guard (arg.convention = 0 ∧ s.kind = 4)
  | .record _ | .buffer _ =>
    guard ((arg.convention = 0 ∧ s.kind = 4) ∨ (arg.convention = 1 ∧ s.kind = 5) ∨
      (arg.convention = 2 ∧ s.kind = 3))
  | _ => let _ ← Entry.parameter m f arg
  return (.slot s.id,t)

def signature (m : V31.Module) : Option (Layout × List (Loc × CellType) × List Nat) := do
  guard (m.abi = .library)
  let [frame] := m.frames.filter (fun f => f.fn.id == m.entry) | none
  let f := frame.fn
  guard (f.tail.clean && f.attrs.budget.isNone && f.returns)
  guard ((f.params.map V31.Parameter.slot).Pairwise (· ≠ ·))
  guard ((V31.nth m.types f.result).bind scalar).isSome
  let slots ← f.slots.mapM fun s => describe m s.ty s.kind
  let regs ← f.regs.mapM fun i => describe m i 0
  let cells := slots ++ regs
  guard (0 < cells.length ∧ cells.length * f.blocks.length ≤ 1048576)
  let params ← f.params.mapM (parameter m f)
  return (⟨f.slots.length,cells⟩,params,f.blocks.map (·.rows.length))

def recover (m : V31.Module) : Option FrameCode :=
  (signature m).map fun (l,params,ns) => ⟨m.image.code,m.entry,l,params,ns⟩

def Layout.location (l : Layout) (i : Nat) : Loc :=
  if i < l.slots then .slot i else .reg (i-l.slots)

def readType : Read CellType := do
  let shape ← tag 6
  let t := Integer.mk (← uint 64) (← V31.bit)
  let n ← u64
  guard (shape = 1 ∨ shape = 3 ∨ n = 0)
  match shape with
  | 0 => return ⟨t,none⟩
  | 1 => return ⟨t,some (.seq ⟨t.bits,.owned n⟩)⟩
  | 2 => return ⟨t,some (.seq ⟨t.bits,.slice none⟩)⟩
  | 3 => return ⟨t,some (.seq ⟨t.bits,.slice (some n)⟩)⟩
  | _ => return ⟨t,some (.buf t.bits (shape == 5))⟩

-- Unknown and Data carry no usable fact. In particular a backing-field
-- reference cannot become a length-bearing object at the next head.
def readCell : Read (Nat × Interval) := do
  let shape ← tag 4
  let lo ← u64
  let hi ← u64
  guard (lo ≤ hi ∧ (shape = 1 ∨ shape = 2 ∨ hi = 0))
  return (shape,⟨lo,hi⟩)

def readHead (l : Layout) : Read Head := do
  guard ((← V31.count) = l.cells.length)
  let cells ← l.cells.zipIdx.mapM fun (t,i) => do
    let (shape,z) ← readCell
    guard ((shape = 1 → t.kind.isNone) ∧ (shape = 2 → t.kind.isSome) ∧
      (shape = 3 → t.kind.isSome))
    return (l.location i,shape,t.kind,z)
  let ds ← vec 64 do
    let x ← idBelow l.cells.length
    let y ← idBelow l.cells.length
    return Difference.mk (l.location x) (l.location y) (← u64)
  let words := cells.filterMap fun (x,k,_,z) => if k = 1 then some (x,z) else none
  let objects := cells.filterMap fun (x,k,t,z) => if k = 2 then t.map (fun c => (x,Object.mk c z)) else none
  return ⟨words,ds,objects⟩

def resultShape (l : Layout) : Action → Nat
  | .copy d _ _ => if (l.kind d).isSome then 2 else 1
  | .fill .. | .empty .. | .resize ..
  | .guard (.store ..) _ | .guard (.bufSet ..) _ => 2
  | .bufField .. | .drop .. => 3
  | _ => 1

def readPlan (p : FrameCode) : Read Plan := do
  expect 2
  let slots ← uint
  let cells ← V31.vector readType
  let l := Layout.mk slots cells
  guard (l = p.layout)
  let inferred ← V31.bit
  guard ((← V31.count) = p.lengths.length)
  let heads ← many p.lengths.length (readHead l)
  guard ((← V31.count) = p.lengths.length)
  let results ← p.lengths.zipIdx.mapM fun (n,b) => do
    guard ((← V31.count) = n)
    (List.range n).mapM fun j => do
      let some inst := fetch p.code ⟨p.entry,b,j⟩ | failure
      let (shape,i) ← readCell
      guard (shape = resultShape l inst.action)
      return i
  let sites ← V31.vector do return Site.mk p.entry (← uint) (← uint)
  return ⟨l,heads,results,sites,inferred⟩

def decodePlan (p : FrameCode) (bytes : List Nat) := readExact V31.maxWireBytes (readPlan p) bytes

def validate (original candidate : List Nat) (targets : List Site) : Bool :=
  (V31.decodeModule original).any fun m =>
    (recover m).any fun p => (decodePlan p candidate).any (check p targets)

theorem recovered (ok : recover m = some p) : p.code = m.image.code ∧ p.entry = m.entry := by
  obtain ⟨⟨_,_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,rfl⟩

theorem validate_sound (ok : validate original candidate targets) :
    ∃ m p pl, V31.decodeModule original = some m ∧ V31.decode original = some m.image ∧
      recover m = some p ∧ decodePlan p candidate = some pl ∧ check p targets pl ∧
      ∀ s (w : World), p.Input s w.memory →
        (∀ t u, Reachable m.image.code (.run s,w) (.run t,u) → Invariant p pl t u.memory) ∧
        Guards p targets (.run s,w) ∧
        Safe m.image.code targets (.run s,w) ∧
        Equivalent m.image.code (rewrite m.image.code targets) (.run s,w) := by
  obtain ⟨m,wire,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨p,frame,rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨pl,plan,pass⟩ := (Option.any_eq_true ..).mp rest
  refine ⟨m,p,pl,wire,by rw [V31.decode,wire]; rfl,frame,plan,pass,?_⟩
  intro s w input
  rw [← (recovered frame).1]
  exact ⟨fun _ _ visit => inductive_plan pass input visit,guards pass input,
    sound pass input,equivalent pass input⟩

end Oath.BIR.Generic.Safety
