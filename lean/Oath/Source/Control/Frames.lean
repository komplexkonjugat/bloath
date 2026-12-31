import Oath.Source.Control.Resolve
import Oath.Source.Scalar.Refinement

namespace Oath.Source.Control
open Scalar (Value TypeOf Inputs Store Facts Holds Parameter)
open BIR.Generic (Binding Code Site fetch)
set_option backward.match.sparseCases false

structure FrameInfo where
  layout : Scalar.Layout
  locals : List (Nat × Nat)

abbrev Tables := List (Symbol × FrameInfo)

def tables (s : Selection) (db : Program) (m : BIR.Generic.V31.Module) : Option Tables := do
  let ls ← db.mapM fun (fn,f) => do
    let [(id,_)] := m.names.filter (·.2 == Scalar.linkedName fn) | none
    let [row] := m.frames.filter (·.fn.id == id) | none
    let l ← Scalar.signatureLayout {s with entry := fn} m id f.params f.result
    -- The source checker allocates the ensures binders before body
    -- locals. The link gives those binders anonymous result slots.
    let locals := row.fn.slots.filterMap fun v => v.localId.map fun i =>
      (if i < f.params.length then i else i+f.contractSlots,v.id)
    return (fn,FrameInfo.mk l locals)
  guard ((ls.map (·.2.layout.entry)).Nodup ∧ (ls.map Prod.fst).Nodup)
  return ls

structure Context where
  code : Code
  db : Program
  layouts : Tables

structure Definition where
  fn : Symbol
  f : Function
  info : FrameInfo

def Definition.id (d : Definition) := d.info.layout.entry
def Definition.site (d : Definition) (s : Store) : Site := ⟨d.id,s.block,s.pc⟩

def initial (ps : List Parameter) : Store :=
  ⟨0,0,fun
    | .slot i => (byIndex ps i).map fun p => .arg p.ty i
    | .reg _ => none⟩

-- A loop invariant is just a list of equalities between live source
-- cells and BIR locations. Other entries (including all old temporaries)
-- are forgotten. Slot metadata only suggests these equalities; every
-- incoming edge must establish each of them.
structure Pin where
  slot : Nat
  cell : Nat
  ty : TypeOf

structure Header where
  label : Nat
  block : Nat
  pins : List Pin
  body : Flow

abbrev Heads := List Header

def loops (hs : Heads) : Loops := hs.map fun h => (h.label,h.body)

def findHead (label : Nat) : Heads → Option (Header × Heads)
  | [] => none
  | h::hs => if label = h.label then some (h,hs) else findHead label hs

def seed : List Pin → BIR.Loc → Option Value
  | [],_ => none
  | a::ps,j => if j = .slot a.slot then some (.arg a.ty a.cell) else seed ps j

def headerStore (h : Header) : Store := ⟨h.block,0,seed h.pins⟩

def aligned (s : Store) (vs : Transfer) (ps : List Pin) : Bool :=
  ps.all fun a => (vs.lookup a.cell).any fun v =>
    decide (v.ty = a.ty ∧ s.get (.slot a.slot) = some v)

private def home (p : Code) (d : Definition) (hs : Heads) (label block : Nat)
    (key : LocalKey) : Option Nat := do
  let rangeSlot : Nat → Nat → Option Nat := fun j pc => do
    let h ← if label = j then some block else (findHead j hs).map (·.1.block)
    let inst ← fetch p ⟨d.id,h,pc⟩
    let .copy _ (.slot slot) false := inst.action | none
    return slot
  match key with
  | .named i => d.info.locals.lookup i
  | .cursor j => rangeSlot j 0
  | .limit j => rangeSlot j 1

def suggest (p : Code) (d : Definition) (hs : Heads) (s : Store) (label block : Nat)
    (names : List (Nat × LocalKey)) (vs : Transfer) : Option (List Pin) :=
  names.mapM fun (i,key) => do
    let v ← vs.lookup i
    let slot ← home p d hs label block key
    -- In a half-open range the successor lives in a temporary until
    -- the latch. A nested header must carry that pending value too.
    if let .cursor outer := key then
      if outer != label && s.get (.slot slot) != some v then
        let next ← (List.range d.info.layout.slots.length).find? fun j => s.get (.slot j) == some v
        return ⟨next,i,v.ty⟩
    return ⟨slot,i,v.ty⟩

-- Match the actual linked bindings in parameter order, including
-- source register or slot, destination slot, width and path.
def agrees (s : Store) : Nat → List Parameter → List Value → List Binding → Bool
  | _,[],[],[] => true
  | i,p::ps,v::vs,b::bs =>
    decide (b.path = [] ∧ b.slot = i ∧ b.type = .leaf (.word p.ty.width) ∧
      v.ty = p.ty ∧ s.get b.src = some v) && agrees s (i+1) ps vs bs
  | _,_,_,_ => false

def independent (cell : Nat) : Value → Bool
  | .lit .. => true
  | .arg _ i => decide (i ≠ cell)
  | .app _ a b => independent cell a && independent cell b

def independentShared (cell : Nat) := Value.shared (independent cell)
  (fun _ _ _ a b => a && b) (fun _ _ _ => rfl)

@[csimp] theorem independent_shared : independent = independentShared := by
  funext cell
  exact Value.shared_eq ..

-- On return never reuse an equality mentioning the old result cell.
def resume (s : Store) (dst cell : Nat) (ty : TypeOf) : Store :=
  let forget := fun j => (s.get j).filter (independent cell)
  ({s with get := forget} : Store).write (.reg dst) (.arg ty cell)

def keep (cell : Nat) (facts : Facts) := facts.filter (independent cell ·.1)

theorem preserved {cell : Nat} (ok : independent cell v = true) (x r) : v.eval (put x cell r) = v.eval x := by
  induction v with
  | lit => rfl
  | arg _ i =>
    have ne : i ≠ cell := of_decide_eq_true ok
    simp only [Value.eval,put,ite_eq_right ne]
  | app op a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    rw [Value.eval,ih l,jh r]; rfl

theorem keep_sound (h : Holds x facts) (cell r) : Holds (put x cell r) (keep cell facts) := by
  intro v b m
  obtain ⟨mem,ok⟩ := List.mem_filter.mp m
  exact (preserved ok x r).trans (h v b mem)

theorem rewind_sound (h : findHead j hs = some (head,rest)) :
    rewind j (loops hs) = some ((head.label,head.body)::loops rest) := by
  induction hs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [findHead] at h
    change rewind j ((a.label,a.body)::loops xs) = _
    rw [rewind]
    split at h
    · next eq => cases h; rw [ite_eq_left eq]
    · next ne => rw [ite_eq_right ne]; exact ih h

end Oath.Source.Control
