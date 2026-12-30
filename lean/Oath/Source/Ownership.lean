import Oath.Source.Types

/- A place has a single root. Index and field selection preserve its
   permissions. Moving a field out of a larger owner is outside this
   fragment. Lifetimes of loans never extend across a mutable call. -/
namespace Oath.Source
set_option backward.match.sparseCases false

def localAt (xs : Locals) (name : Bytes) := xs.find? (fun x => decide (x.name = spelling name))

def readLocal (xs : Locals) (name : Bytes) : Option Local := do
  let x ← localAt xs name
  if x.live then some x else none

def writeLocal (xs : Locals) (name : Bytes) : Option Local := do
  let x ← readLocal xs name
  if x.writable then some x else none

def consume (xs : Locals) (name : Bytes) : Option (Local × Locals) := do
  let x ← readLocal xs name
  if !x.owner then none else
    some (x,xs.map fun y => if y.slot == x.slot then {y with live := false} else y)

def drops (ts : Types) (xs : Locals) : List Nat :=
  xs.filterMap fun x => if x.live && x.owner && (byIndex ts x.ty).any (·.plan.drop)
    then some x.slot else none

def checkDrops (ts : Types) (xs : Locals) (provided : List Nat) : Bool :=
  decide (provided = drops ts xs)

def bindLocal (name : Bytes) (ty : Idx) (writable owner : Bool) (viewParam := false) : Check Unit := do
  let s ← get
  let x : Local := ⟨spelling name,s.nextSlot,ty,writable,owner,true,viewParam⟩
  set {s with locals := x::s.locals,nextSlot := s.nextSlot+1}
  emit (.bind x)

def load (name : Bytes) : Check Idx := do
  let x ← need (readLocal (← get).locals name)
  guard (!(← get).loans.any fun (slot,exclusive) => slot == x.slot && exclusive)
  emit (.load x)
  return x.ty

def takeLocal (name : Bytes) : Check Idx := do
  let s ← get
  guard (!s.pureOnly)
  let (x,rest) ← need (consume s.locals name)
  guard ((s.loans.lookup x.slot).isNone)
  set {s with locals := rest}
  emit (.take x)
  return x.ty

def rootName : Expr → Option Bytes
  | .name k => some (spelling k)
  | .field e _ | .index e _ | .slice e .. => rootName e
  | _ => none

-- A receiver must survive evaluation of an index or method argument.
-- In particular, a nested call cannot consume the receiver before the
-- pending load or push. Preserve loans made by the surrounding call.
def withReceiver (e : Expr) (action : Check α) : Check α := do
  let s ← get
  if let some k := rootName e then
    if let some x := readLocal s.locals k then
      set {s with loans := (x.slot,false)::s.loans}
  let a ← action
  modify fun c => {c with loans := s.loans}
  return a

-- A copied scalar survives a move of its original slot. A view or
-- affine operand needs that slot until its enclosing operation finishes.
def withBorrow (e : Expr) (i : Idx) (action : Check α) : Check α := do
  let ts := (← get).types
  if affine ts i || borrowed ts i then withReceiver e action else action

def sameHome (s : Scope) (id : Symbol) :=
  s.origin.package == id.package && s.origin.ns == id.path.dropLast

private def writablePlace (s : Scope) : Expr → Check Idx
  | .name k => do return (← need (writeLocal (← get).locals k)).ty
  | .index e _ => do
    match ← form (← writablePlace s e) with
    | .array i _ | .vec i _ | .buffer i => return i
    | _ => failure
  | .field e k => do
    match ← form (← writablePlace s e) with
    | .record id _ fs _ =>
      let m ← need (fs.find? fun m => m.name == spelling k)
      guard (!m.hidden || sameHome s id)
      return m.ty
    | .tuple ts =>
      let (_,i) ← need (ts.zipIdx.find? fun (_,j) => bytes (toString j) == k)
      need (byIndex ts i)
    | .vec _ b => guard (k == bytes "items"); return b
    | _ => failure
  | _ => failure

def store (scope : Scope) (e : Expr) : Check Unit := do
  let s ← get
  guard (!s.pureOnly)
  let x ← need (writeLocal s.locals (← need (rootName e)))
  guard ((s.loans.lookup x.slot).isNone)
  let f ← form (← writablePlace scope e)
  guard (!(f matches .slice .. | .view .. | .text))
  emit (.store x)

def cleanup (ts : Types) (scope : Locals) : Check Unit := do
  if !scope.isEmpty then emit (.cleanup scope (drops ts scope))

def closeLocals (keep : Nat) : Check Unit := do
  let s ← get
  let n := s.locals.length-keep
  guard (keep ≤ s.locals.length)
  if !s.stopped then cleanup s.types (s.locals.take n)
  modify fun c => {c with locals := c.locals.drop n}

def leaveBody : Check Unit := do
  let s ← get
  guard (!s.stopped && !s.pureOnly)
  cleanup s.types s.locals
  emit .leave
  modify fun c => {c with stopped := true}

structure Flow where
  locals : Locals
  stopped : Bool

def flow : Check Flow := do return ⟨(← get).locals,(← get).stopped⟩
def restore (f : Flow) : Check Unit := modify fun s => {s with locals := f.locals,stopped := f.stopped}

-- A returning branch already discharged its owners. All branches that
-- fall through must have exactly the same remaining live slots.
def joinFlow (a b : Flow) : Option Flow :=
  if a.stopped then some b else if b.stopped then some a
  else if a.locals = b.locals then some a else none

def mergeFlow (a b : Flow) : Check Unit := do restore (← need (joinFlow a b))

theorem nearest {x : Local} {xs : Locals} {k} (h : x.name = spelling k) :
    readLocal (x::xs) k = if x.live then some x else none := by
  simp [readLocal,localAt,h]

theorem writable {xs name x} (ok : writeLocal xs name = some x) :
    readLocal xs name = some x ∧ x.writable = true := by
  obtain ⟨y,hy,r⟩ := Option.bind_eq_some_iff.mp ok
  split at r <;> try contradiction
  cases Option.some.inj r
  exact ⟨hy,by assumption⟩

theorem consumed {xs name x ys} (ok : consume xs name = some (x,ys)) :
    readLocal xs name = some x ∧ x.owner = true ∧
    ∀ y ∈ ys, y.slot = x.slot → y.live = false := by
  obtain ⟨a,ha,r⟩ := Option.bind_eq_some_iff.mp ok
  split at r <;> try contradiction
  rename_i own
  cases Option.some.inj r
  refine ⟨ha,by simpa using own,?_⟩
  intro y mem eq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  split
  · rfl
  · rename_i ne
    simp only [ne] at eq
    change z.slot = x.slot at eq
    exact False.elim (ne (by rw [eq]; exact Nat.beq_refl _))

theorem drops_exact {ts xs ds} (ok : checkDrops ts xs ds = true) (i : Nat) :
    i ∈ ds ↔ ∃ x ∈ xs, x.live = true ∧ x.owner = true ∧ (byIndex ts x.ty).any (·.plan.drop) = true ∧
      x.slot = i := by
  have eq := of_decide_eq_true ok
  subst ds
  simp [drops,List.mem_filterMap,and_assoc]

theorem join_live {a b out} (h : joinFlow a b = some out) (ha : a.stopped = false)
    (hb : b.stopped = false) : a.locals = b.locals ∧ out.locals = a.locals := by
  simp [joinFlow,ha,hb] at h
  exact ⟨h.1,by rw [← h.2]⟩

end Oath.Source
