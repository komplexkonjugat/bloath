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

def signature (m : V31.Module) : Option (Layout × List (Loc × Integer) × List Nat) := do
  guard (m.abi = .library)
  let [frame] := m.frames.filter (fun f => f.fn.id == m.entry) | none
  let f := frame.fn
  guard (f.tail.clean && f.attrs.budget.isNone && f.returns)
  guard ((f.params.map V31.Parameter.slot).Pairwise (· ≠ ·))
  let ty := fun i => (V31.nth m.types i).bind scalar
  guard (ty f.result).isSome
  let cells ← (f.slots.map V31.Slot.ty ++ f.regs).mapM ty
  guard (0 < cells.length ∧ cells.length * f.blocks.length ≤ 1048576)
  let params ← f.params.mapM fun arg => do
    let _ ← Entry.parameter m f arg
    return (Loc.slot arg.slot,← ty arg.ty)
  return (⟨f.slots.length,cells⟩,params,f.blocks.map (·.rows.length))

def recover (m : V31.Module) : Option FrameCode :=
  (signature m).map fun (l,params,ns) => ⟨m.image.code,m.entry,l,params,ns⟩

def Layout.location (l : Layout) (i : Nat) : Loc :=
  if i < l.slots then .slot i else .reg (i-l.slots)

-- Shape.Unknown carries no fact. Array and Data require separate
-- semantics and are refused throughout the scalar reader.
def readCell : Read Cell := do
  let shape ← tag 2
  let lo ← u64
  let hi ← u64
  if shape = 0 then
    guard (lo = 0 ∧ hi = 0)
    return none
  guard (lo ≤ hi)
  return some ⟨lo,hi⟩

def readHead (l : Layout) : Read Head := do
  guard ((← V31.count) = l.cells.length)
  let cells ← many l.cells.length readCell
  let ds ← vec 64 do
    let x ← idBelow l.cells.length
    let y ← idBelow l.cells.length
    return Difference.mk (l.location x) (l.location y) (← u64)
  return ⟨cells.zipIdx.filterMap (fun (c,i) => c.map (l.location i,·)),ds⟩

def readPlan (p : FrameCode) : Read Plan := do
  expect 1
  let slots ← uint
  let cells ← V31.vector do return Integer.mk (← uint 64) (← V31.bit)
  let l := Layout.mk slots cells
  guard (l = p.layout)
  guard ((← V31.count) = p.lengths.length)
  let heads ← many p.lengths.length (readHead l)
  guard ((← V31.count) = p.lengths.length)
  let results ← p.lengths.mapM fun n => do
    guard ((← V31.count) = n)
    many n do
      let some i ← readCell | failure
      return i
  let sites ← V31.vector do return Site.mk p.entry (← uint) (← uint)
  return ⟨l,heads,results,sites⟩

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
      ∀ s w, p.Input s →
        (∀ t u, Reachable m.image.code (.run s,w) (.run t,u) → Invariant p pl t) ∧
        Safe m.image.code targets (.run s,w) ∧
        Equivalent m.image.code (rewrite m.image.code targets) (.run s,w) := by
  obtain ⟨m,wire,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨p,frame,rest⟩ := (Option.any_eq_true ..).mp rest
  obtain ⟨pl,plan,pass⟩ := (Option.any_eq_true ..).mp rest
  refine ⟨m,p,pl,wire,by rw [V31.decode,wire]; rfl,frame,plan,pass,?_⟩
  intro s w input
  rw [← (recovered frame).1]
  exact ⟨fun _ _ visit => inductive_plan pass input visit,sound pass input w,equivalent pass input w⟩

end Oath.BIR.Generic.Safety
