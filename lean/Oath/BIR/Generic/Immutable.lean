import Oath.BIR.Generic.LoopRoots
import Oath.BIR.Generic.CallEdits

/- A Library entry borrows its sequences for the whole call. Its scalar
   parameters can be ordinary loop captures, but a sequence is always read
   at its original slot, including on the second and later visits. -/
namespace Oath.BIR.Generic.Immutable
set_option backward.match.sparseCases false

structure Main where
  name : List Nat
  params : List Ty
  result : Ty
  regs : List Ty
  cut : Option Loops.Cut
  deriving DecidableEq

def Main.layout (p : Main) : Scalar.Layout :=
  ⟨0,p.regs,p.result,p.params.zipIdx.map fun (t,j) => (j,t)⟩

structure Helper where
  name : List Nat
  regs : List Ty
  deriving DecidableEq

def Helper.layout (q : Helper) (id : Nat) : Scalar.Layout :=
  ⟨id,q.regs,.u32,[(0,.u32),(1,.u32)]⟩

structure Image where
  main : Main
  leaves : List (Nat × Helper)
  code : Code
  deriving DecidableEq

def borrowed : Ty → Bool
  | .view _ => true
  | _ => false

def typeOf (ts : List V31.Kind) (i : Nat) : Option Ty := do
  match ← V31.nth ts i with
  | .slice elem =>
    guard (V31.nth ts elem = some (.number ⟨32,false⟩))
    return .view none
  | .array elem n =>
    guard (V31.nth ts elem = some (.number ⟨32,false⟩))
    return .view (some n)
  | k =>
    let t ← Scalar.typeOf k
    guard (t matches .unit | .bool | .u32 | .u64)
    return t

def plain (f : V31.Function) (e : V31.FrameEffects) :=
  e.flags.isEmpty && e.pairs == 0 && e.tokens == 0 &&
  e.loans ≤ f.slots.length + (f.blocks.map fun b => b.rows.length+1).sum &&
  (e.slots ++ e.regs).all (·.kind == 0) &&
  (f.counted.slots ++ f.counted.regs).all (fun (a,b) => !a && !b) &&
  e.blocks.all fun b => b.edges.all List.isEmpty &&
    b.insts.all fun (a,z) => a.isEmpty && z.isEmpty

def signature (ts : List V31.Kind) (frame : V31.FunctionFrame) : Option Scalar.Layout := do
  let f := frame.fn
  let a := f.attrs
  let t := f.tail
  guard (plain f (← frame.effects) && t.clean && f.returns &&
    a.budget.isNone && a.overflow.isNone && !a.cold && !a.alwaysInline && !a.inlineHint &&
    !a.inlineNever && t.targetMask == 255 && !t.signalSafe && t.targetFeatures == 0 &&
    V31.orderedIds (Recursion.targets f) (t.muts.map Prod.fst))
  guard (f.blocks.length ≤ 64 ∧ f.slots.length ≤ 64 ∧ f.regs.length ≤ 256)
  guard ((f.slots.filterMap (·.localId)) = List.range (f.slots.filterMap (·.localId)).length)
  guard (f.slots.all fun s => !s.guarded && s.ownership.kind == 0 &&
    (s.id < f.params.length || ((s.kind == 0 || (s.kind == 1 && s.localId.isNone)) &&
      (typeOf ts s.ty).any fun ty => !borrowed ty)))
  let params ← f.params.zipIdx.mapM fun (p,i) => do
    let s ← V31.nth f.slots i
    let ty ← typeOf ts p.ty
    guard (ty matches .u32 | .u64 | .view _)
    guard (p.slot = i ∧ p.convention = 0 ∧ s.ty = p.ty ∧ p.name = s.name ∧
      s.localId = some i ∧ s.kind = (if borrowed ty then 4 else 2))
    return (i,ty)
  let result ← typeOf ts f.result
  guard (result matches .u32 | .u64)
  return ⟨f.id,← f.regs.mapM (typeOf ts),result,params⟩

def layout (m : V31.Module) : Option (Main × List (Nat × Helper)) := do
  guard (m.abi = .library ∧ m.entry = 0 ∧ m.arenaCapacity = 0 ∧ !m.usesArena ∧ !m.usesProcess)
  let plan ← m.library
  guard (plan.namePrefix.isEmpty && plan.exports.isEmpty && plan.handles.isEmpty &&
    plan.enums.isEmpty && m.pool.isEmpty && m.consts.isEmpty && m.structs.isEmpty &&
    m.enums.isEmpty && m.services.isEmpty && m.runtime.isEmpty)
  let first::rest := m.frames | none
  let ids := m.frames.map (·.fn.id)
  guard (first.fn.id = 0 ∧ ids.length ≤ 32 ∧ m.types.length ≤ 8 ∧ m.types.Nodup ∧
    m.refs.length = ids.length ∧ m.refs.Nodup ∧ m.names.map Prod.fst = ids ∧
    (m.names.map Prod.snd).Nodup)
  guard (m.refs.all (· matches .callee _) && (List.range m.types.length).all
    (fun i => (typeOf m.types i).isSome) && V31.orderedIds (Recursion.targets first.fn) ids.tail)
  guard (m.strings = (first.fn.tail.exportName.toList ++ [m.target]).eraseDups)
  let sig ← signature m.types first
  guard (sig.params.any fun p => borrowed p.2)
  let slots ← first.fn.slots.mapM fun s => do return Loops.kind (← typeOf m.types s.ty)
  let cuts ← Loops.plans first.fn.blocks slots sig.params
  guard (cuts.length ≤ 1)
  let cut := cuts.head?.map fun c => {c with captures := c.captures.filter fun v => !borrowed v.2.2}
  let leaves ← rest.mapM fun frame => do
    let l ← signature m.types frame
    guard (frame.fn.tail.exportName.isNone && (Recursion.targets frame.fn).isEmpty)
    guard (l.params = [(0,.u32),(1,.u32)] ∧ l.result = .u32)
    return (l.entry,Helper.mk (← m.names.lookup l.entry) l.regs)
  return (⟨← m.names.lookup 0,sig.params.map Prod.snd,sig.result,sig.regs,cut⟩,leaves)

inductive Access where
  | length (d slot : Nat)
  | read (d slot r : Nat) (extent : Option Nat) (b : Bounds)
  | trunc (d r : Nat)
  | call (d id i j : Nat) (raw : List Nat)

def Access.project : Action → Option Access
  | .length d slot (some ⟨32,.slice none⟩) => some (.length d slot)
  | .guard (.load d slot r ⟨32,.slice e⟩) b => some (.read d slot r e b)
  | .cast d ⟨64,false⟩ ⟨32,false⟩ r => some (.trunc d r)
  | .direct d 32 id [⟨.reg i,[],0,.leaf (.word 32)⟩,⟨.reg j,[],1,.leaf (.word 32)⟩] raw =>
    some (.call d id i j raw)
  | _ => none

def Access.action : Access → Action
  | .length d slot => .length d slot (some ⟨32,.slice none⟩)
  | .read d slot r e b => .guard (.load d slot r ⟨32,.slice e⟩) b
  | .trunc d r => .cast d ⟨64,false⟩ ⟨32,false⟩ r
  | .call d id i j raw =>
    .direct d 32 id [⟨.reg i,[],0,.leaf (.word 32)⟩,⟨.reg j,[],1,.leaf (.word 32)⟩] raw

-- Unsupported ownership or argument encodings can survive the general
-- wire reader as open packets. Reject them even in dead Library blocks.
-- A fresh call destination cannot be one of its own operands.
def supported (site : Site) (i : Instruction) : Bool :=
  match Access.project i.action with
  | some a => site.definition == 0 && a.action == i.action &&
    match a with
    | .call d _ x y _ => d != x && d != y
    | _ => true
  | none => (Scalar.project i.action).any (·.action == i.action)

def source (bytes : List Nat) : Option (V31.Module × Image) := do
  guard (bytes.length ≤ 65536)
  let m ← V31.decodeModule bytes
  let (p,ls) ← layout m
  let code := m.image.code
  guard (code.all fun (k,i) => supported k i)
  return (m,⟨p,ls,code⟩)

def decode (bytes : List Nat) : Option Image := (source bytes).map Prod.snd

theorem decoded (h : decode bytes = some p) :
    ∃ m, V31.decodeModule bytes = some m ∧ layout m = some (p.main,p.leaves) ∧
      p.code = m.image.code := by
  obtain ⟨⟨_,_⟩,src,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp src
  obtain ⟨m,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,sig,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨_,read,sig,rfl⟩

inductive Arg where
  | u32 (n : Nat)
  | u64 (n : Nat)
  | view (count : Option Nat) (xs : List Nat)
  deriving DecidableEq

def Arg.ty : Arg → Ty
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .view n _ => .view n

def Arg.value : Arg → Nat
  | .u32 n | .u64 n => n
  | .view .. => 0

def Arg.elements : Arg → List Nat
  | .view _ xs => xs
  | .u32 _ | .u64 _ => []

def represented (xs : List Nat) := xs.all fun n => decide (n < 2^32)

def Arg.valid : Arg → Bool
  | .u32 n => decide (n < 2^32)
  | .u64 n => decide (n < 2^64)
  | .view count xs => represented xs && decide (xs.length < 2^64) &&
      count.all (fun n => decide (xs.length = n))

def Arg.datum : Arg → Datum
  | .u32 n | .u64 n => .word n
  | .view _ xs => .slice 32 xs

theorem nth_map (f : α → β) (xs : List α) (i : Nat) :
    V31.nth (xs.map f) i = (V31.nth xs i).map f := by
  induction xs generalizing i with
  | nil => simp [V31.nth,Wire.itemAt]
  | cons a xs ih => cases i <;> first | rfl | exact ih _

theorem nth_mem {xs : List α} (h : V31.nth xs i = some a) : i < xs.length ∧ a ∈ xs := by
  induction xs generalizing i with
  | nil => contradiction
  | cons b xs ih =>
    cases i with
    | zero => cases h; exact ⟨Nat.zero_lt_succ _,.head _⟩
    | succ i =>
      have prev := ih (i := i) h
      exact ⟨Nat.succ_lt_succ prev.1,.tail _ prev.2⟩

abbrev Inputs := List Arg
abbrev Views := Nat → List Nat
def views (xs : Inputs) : Views := fun i => ((V31.nth xs i).map Arg.elements).getD []
def scalars (xs : Inputs) : Scalar.Inputs := fun i => ((V31.nth xs i).map Arg.value).getD 0

def state (xs : Inputs) : State :=
  ⟨0,⟨0,0,fun | .slot i => (V31.nth xs i).map Arg.datum | .reg _ => none⟩,[]⟩

def start (xs : Inputs) : Config := (.run (state xs),{memory := .empty,mode := .contract})

def returns (p : Image) (xs : Inputs) (n : Nat) :=
  Execution p.code (start xs) (.returned (.word n))

def narrow (n : Nat) := n % 2^32

theorem narrow_iff : narrow n = n ↔ n < 2^32 := by
  refine ⟨fun h => ?_, Nat.mod_eq_of_lt⟩
  exact h ▸ (show narrow n < 2^32 from Nat.mod_lt _ (by decide))

end Oath.BIR.Generic.Immutable
