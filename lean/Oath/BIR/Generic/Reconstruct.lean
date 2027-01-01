import Oath.BIR.Generic.Expressions

/- Project only operations with a scalar interpretation. Each projection
   is checked against the original Action, including the signedness, guard
   annotation, destination and both operands. No second wire grammar. -/
namespace Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

def integer : Integer → Option Ty
  | ⟨8,false⟩ => some .u8
  | ⟨16,false⟩ => some .u16
  | ⟨32,false⟩ => some .u32
  | ⟨64,false⟩ => some .u64
  | ⟨64,true⟩ => some .i64
  | _ => none

def typeOf : V31.Kind → Option Ty
  | .unit => some .unit
  | .boolean => some .bool
  | .number t => integer t
  | _ => none

structure Layout where
  entry : Nat
  regs : List Ty
  result : Ty
  params : List (Nat × Ty)

-- A Report entry takes Read (0) or Move (2) values. Check both tags
-- even for an unused parameter: Read needs ParamValue, Move needs ParamSink.
def entryParams (f : V31.Function) (ty : Nat → Option Ty) : Option (List (Nat × Ty)) := do
  guard ((f.params.map V31.Parameter.slot).Pairwise (· ≠ ·))
  f.params.mapM fun p => do
    let slot ← V31.nth f.slots p.slot
    guard ((p.convention == 0 && slot.kind == 2) || (p.convention == 2 && slot.kind == 3))
    return (p.slot,← ty p.ty)

def layout (m : V31.Module) (name : List Nat) : Option Layout := do
  guard (m.abi = .report ∧ m.usesArena = false ∧ m.usesProcess = false)
  let [entry] := m.frames.filter (fun f => f.fn.id == m.entry) | none
  guard (m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)])
  let f := entry.fn
  guard (f.tail.clean && f.attrs.budget.isNone && f.returns)
  let ty := fun i => (V31.nth m.types i).bind typeOf
  let params ← entryParams f ty
  return ⟨m.entry,← f.regs.mapM ty,← ty f.result,params⟩

-- The linked initializer is part of the instruction identity. A baked
-- scalar may use the literal rule only at its actual evaluated word.
inductive Literal (v : Nat) where
  | immediate
  | baked (plan : Initializer) (evaluated : plan.eval = some (.word v))

def Literal.action (d : Nat) : Literal v → Action
  | .immediate => .literal d v
  | .baked plan _ => .baked d plan

theorem Literal.execute_eq (src : Literal v) (d : Nat) (p : Code) (mode : Mode)
    (s : State) (m : Memory) (o : Origin) :
    execute p mode s m {action := src.action d,origin := o} =
      execute p mode s m {action := .literal d v,origin := o} := by
  cases src with
  | immediate => rfl
  | baked _ h => simp only [action,execute,h]; rfl

inductive Operation where
  | literal (dst value : Nat) (src : Literal value)
  | copy (dst src : Loc) (take : Bool)
  | drop (slot : Nat)
  | invert (dst src : Nat)
  | cast (dst : Nat) (t u : Ty) (src : Nat)
  | binary (dst : Nat) (t : Ty) (inferred : Bool) (x y : Nat) (op : Bin)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (kind : Nat)

def Operation.action : Operation → Action
  | .literal d _ src => src.action d
  | .copy d r k => .copy d r k
  | .drop s => .drop s
  | .invert d r => .complement d 1 r
  | .cast d t u r => .cast d (Legacy.integer t) (Legacy.integer u) r
  | .binary d t inf x y op => Legacy.action d t inf x y op
  | .jump j => .jump j
  | .branch c y n => .branch c y n
  | .ret r => .ret r
  | .trap k => .trap k

def arithmeticOp : Arithmetic → Option Bin
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div => some .div | .rem => some .rem | .neg => none
  | .shl => some .shl | .shr => some .shr

def plainOp : Nat → Option Bin
  | 9 => some .bitAnd | 10 => some .bitOr
  | 21 => some .eq | 22 => some .ne | 23 => some .lt | 24 => some .le
  | 25 => some .gt | 26 => some .ge | _ => none

def project : Action → Option Operation
  | .literal d v => some (.literal d v .immediate)
  | .baked d plan =>
    match h : plan.eval with
    | some (.word v) => some (.literal d v (.baked plan h))
    | _ => none
  | .copy d r k => some (.copy d r k)
  | .drop s => some (.drop s)
  | .complement d 1 r => some (.invert d r)
  | .cast d t u r => do return .cast d (← integer t) (← integer u) r
  | .binary d t tag x y => do return .binary d (← integer t) false x y (← plainOp tag)
  | .guard (.arithmetic d t op x y) b => do
    return .binary d (← integer t) (decide (b = .proved)) x y (← arithmeticOp op)
  | .jump j => some (.jump j)
  | .branch c y n => some (.branch c y n)
  | .ret r => some (.ret r)
  | .trap k => some (.trap k)
  | _ => none

abbrev Store := Frame Register

def position (l : Layout) (s : Store) : Site := ⟨l.entry,s.block,s.pc⟩

def dropSlot (s : Store) (i : Nat) : Store :=
  ⟨s.block,s.pc+1,fun j => if j = .slot i then none else s.get j⟩

def readNum (s : Store) (t : Ty) (r : Nat) : Option Num := do
  let .num u a ← s.get (.reg r) | none
  if u = t then some a else none

def readBit (s : Store) (r : Nat) : Option Pred := do
  let .bit a ← s.get (.reg r) | none
  return a

def cast (t u : Ty) (a : Num) : Register × Option Pred :=
  let v := if u.width < t.width then Num.narrow u.width a else a
  (.num u v,if u.bits < t.bits ∧ u = .i64 then some (.fits u v) else none)

inductive Next where
  | advance (s : Store) (guard : Option Pred := none)
  | fork (condition : Pred) (yes no : Nat)
  | returned (v : Output)
  | trap (kind : Nat)

def applyOp (l : Layout) (s : Store) : Operation → Option Next
  | .literal d v _ => do
    let t ← V31.nth l.regs d
    if v < 2^t.bits then
      return .advance (s.write (.reg d) (if t = .bool then .bit (.lit (v == 1)) else .num t (.lit v)))
    else none
  | .copy d r take => do
    return .advance (s.write d (← s.get r) (if take then some r else none))
  | .drop i => some (.advance (dropSlot s i))
  | .invert d r => do
    let b ← readBit s r
    return .advance (s.write (.reg d) (.bit b.invert))
  | .cast d t u r => do
    let a ← readNum s t r
    let (v,g) := cast t u a
    return .advance (s.write (.reg d) v) g
  | .binary d t _ x y op => do
    if !allowed t op then none else
    let a ← readNum s t x
    let b ← readNum s t y
    let (v,g) := binary t a b op
    return .advance (s.write (.reg d) v) g
  | .jump j => some (.advance (s.goto j))
  | .branch c y n => do return .fork (← readBit s c) y n
  | .ret r => do
    if l.result = .bool then return .returned (.bit (← readBit s r))
    return .returned (.num (← readNum s l.result r))
  | .trap k => some (.trap k)

def step (p : Code) (l : Layout) (s : Store) : Option (Next × Origin) := do
  let i ← fetch p (position l s)
  let op ← project i.action
  if op.action = i.action then return (← applyOp l s op,i.origin) else none

-- A single counter pays for both children, including repeated visits to
-- a join. Depth bounds the recursion independently of the residual count.
def pathDepth (work : Nat) := min work 128

def walk (p : Code) (l : Layout) : Nat → Nat → Store → Option (Path × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,budget+1,s => do
    let (next,o) ← step p l s
    let k := position l s
    match next with
    | .advance t g =>
      let (tail,left) ← walk p l depth budget t
      return (check k g tail,left)
    | .fork c y n =>
      let (yes,left) ← walk p l depth budget (s.goto y)
      let (no,rest) ← walk p l depth left (s.goto n)
      return (.branch k c yes no,rest)
    | .returned a => return (.returned k a,budget)
    | .trap kind => return (.trap k kind o true,budget)

def slots : List (Nat × Ty) → Nat → Nat → Option Register
  | [],_,_ => none
  | (slot,t)::rest,i,j =>
    if slot = j then some (.num t (.input i)) else slots rest (i+1) j

def initial (l : Layout) : Store :=
  ⟨0,0,fun | .slot j => slots l.params 0 j | .reg _ => none⟩

end Oath.BIR.Generic.Scalar
