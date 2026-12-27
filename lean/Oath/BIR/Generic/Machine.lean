import Oath.BIR.Generic.Packets
import Oath.BIR.Wire

/- One flat fetch space for the linked definitions. Slot and register
   addresses remain distinct. The same instruction can run at different
   stack depths, with different loans and after different external events. -/
namespace Oath.BIR.Generic

-- Lean's sparse matcher and unbounded Nat.bitwise both pull in
-- WellFounded.fixF. Use ordinary cases and finite-width recursion.
set_option backward.match.sparseCases false

structure Integer where
  bits : Nat
  signed : Bool
  deriving DecidableEq

def Integer.modulus (t : Integer) : Nat := 2^t.bits

def Integer.value (t : Integer) (a : Nat) : Int :=
  if t.signed && a ≥ t.modulus / 2 then (a : Int) - t.modulus else a

def Integer.encode (t : Integer) (x : Int) := (x % (t.modulus : Int)).toNat

def Integer.fits (t : Integer) (x : Int) : Bool :=
  let n : Int := t.modulus
  if t.signed then decide (-(n/2) ≤ x ∧ x < n/2) else decide (0 ≤ x ∧ x < n)

inductive Arithmetic where
  | add | sub | mul | div | rem | neg | shl | shr
  deriving DecidableEq

def Arithmetic.tags : Arithmetic → Nat × Nat
  | .add => (0,27) | .sub => (1,28) | .mul => (2,29)
  | .div => (3,30) | .rem => (4,31) | .neg => (0,9)
  | .shl => (12,32) | .shr => (13,33)

-- A borrowed fixed array carries a static extent just like a local
-- array, but only the local permits StorePlace. A slice derives its
-- live length from its contents. A loan must resolve its own ticket.
inductive Storage where
  | owned (size : Nat)
  | slice (extent : Option Nat)
  | loan (extent : Option Nat := none)
  deriving DecidableEq

structure Shape where
  width : Nat
  storage : Storage
  deriving DecidableEq

inductive Check where
  | arithmetic (dst : Nat) (type : Integer) (op : Arithmetic) (x y : Nat)
  | load (dst slot idx : Nat) (shape : Shape)
  | store (slot idx src : Nat) (shape : Shape)
  | bufGet (dst slot idx width : Nat) (inout : Bool := false)
  | bufSet (slot idx src width : Nat) (inout : Bool := false)
  | strByte (dst src idx : Nat)
  deriving DecidableEq

def Check.tags : Check → Nat × Nat
  | .arithmetic _ _ op .. => op.tags
  | .load .. | .store .. | .bufGet .. | .bufSet .. | .strByte .. => (0,1)

def Check.roles : Check → List Wire.Role
  | .arithmetic .. => [.arithmetic]
  | .load .. => [.ownership,.bounds]
  | .store .. | .bufGet .. | .bufSet .. | .strByte .. => [.bounds]

inductive Action where
  | guard (check : Check) (mode : Bounds)
  | borrow (dst slot idx : Nat) (type : BorrowType)
  | literal (dst value : Nat)
  | pureOpaque (dst : Nat) (width : Nat := 0)
  | enumTag (dst width decl src : Nat)
  | variantRead (dst width decl slot tag field : Nat) (bytes : List Nat)
  | pureStore (slot : Nat)
  | drop (slot : Nat)
  | complement (dst width src : Nat)
  | negWrap (dst : Nat) (type : Integer) (src : Nat)
  | empty (dst : Nat) (type : BufferType)
  | bufField (dst slot : Nat) (type : BufferType) (inout : Bool := false)
  | bufLen (dst slot : Nat) (type : BufferType) (inout : Bool := false)
  | copy (dst src : Loc) (take : Bool)
  | cast (dst : Nat) (fromTy toTy : Integer) (src : Nat)
  | binary (dst : Nat) (type : Integer) (tag x y : Nat)
  | fill (dst size src width : Nat)
  | length (dst slot : Nat) (shape : Option Shape := none)
  | strLen (dst src : Nat)
  | direct (dst width callee arity : Nat) (bytes : List Nat)
  | jump (target : Nat)
  | branch (cond yes no : Nat)
  | switch (discr : Nat) (cases : List (Nat × Nat)) (fallback : Nat)
  | ret (reg : Nat)
  | trap (kind : Nat)
  | interrupt
  | effect (bytes : List Nat)
  deriving DecidableEq

structure Instruction where
  action : Action
  origin : Origin := none
  frame : Nat := 0
  first : Nat := 0
  stop : Nat := 0
  fields : List Wire.Span := []
  deriving DecidableEq

abbrev Code := List (Site × Instruction)

def fetch (p : Code) (k : Site) := p.lookup k

-- A failed requirement reached through a call is attributed to the
-- suspended call instruction. Other failures keep the faulting origin.
def blame (p : Code) (s : State) (kind : Nat) (o : Origin) : Nat × Origin :=
  if kind = 4 then
    match s.saved with
    | caller::_ =>
      let k : Site := ⟨caller.id,caller.frame.block,caller.frame.pc⟩
      (caller.id,(fetch p k).bind Instruction.origin)
    | [] => (s.id,o)
  else (s.id,o)

-- Only a failed requirement at the entry terminator denies admission.
-- Keep the physical stopping state even when the caller owns the trap.
def terminalExit (p : Code) (mode : Mode) (s : State) (kind : Nat) (o : Origin) : Exit :=
  if kind = 4 then
    if s.saved.isEmpty then
      if mode = .contract then .denied else .trap kind o
    else
      let site := blame p s kind o
      .trap kind site.2 (some site.1)
  else .trap kind o

def word (s : State) (r : Nat) : Option Nat := do
  match ← s.frame.get (.reg r) with
  | .word n => return n
  | .variant .. | .array .. | .buffer .. | .bufferRef .. | .owned .. | .slice .. | .loan _ | .other _ => none

def operand (s : State) (width r : Nat) : Option Nat := do
  let a ← word s r
  guard (a < 2^width)
  return a

def write (s : State) (d v : Nat) := s.write (.reg d) (.word v)

def release (s : State) (slot : Nat) : State :=
  {s with frame := ⟨s.frame.block,s.frame.pc+1,
    fun x => if x = .slot slot then none else s.frame.get x⟩}

/- A failed checked division can have either trap. In particular signed
   minimum with -1 is invalid for remainder too. Truncation toward zero is
   shared by the two operations. Trap numbers are BirTrapKind wire tags. -/
def calculate (t : Integer) (op : Arithmetic) (a b : Nat) : Except Nat Nat :=
  let x := t.value a
  let y := t.value b
  let checked := fun z => if t.fits z then Except.ok (t.encode z) else .error 0
  match op with
  | .add => checked (x+y)
  | .sub => checked (x-y)
  | .mul => checked (x*y)
  | .neg => checked (-x)
  | .div | .rem =>
    if b = 0 then .error 1
    else if t.signed = true ∧ a = t.modulus/2 ∧ b = t.modulus-1 then .error 0
    else .ok (t.encode (if op = .div then x.tdiv y else x.tmod y))
  | .shl => if b < t.bits then .ok ((a <<< b) % t.modulus) else .error 2
  | .shr => if b < t.bits then .ok (t.encode (x / (2^b))) else .error 2

def plain (t : Integer) (tag a b : Nat) : Option Nat := do
  guard (a < t.modulus ∧ b < t.modulus)
  let x := t.value a
  let y := t.value b
  match tag with
  | 5 => some (t.encode (x+y))
  | 6 => some (t.encode (x-y))
  | 7 => some (t.encode (x*y))
  | 9 => some (bits (· && ·) t.bits a b)
  | 10 => some (bits (· || ·) t.bits a b)
  | 11 => some (bits (· != ·) t.bits a b)
  | 21 => some (decide (x = y)).toNat
  | 22 => some (decide (x ≠ y)).toNat
  | 23 => some (decide (x < y)).toNat
  | 24 => some (decide (x ≤ y)).toNat
  | 25 => some (decide (x > y)).toNat
  | 26 => some (decide (x ≥ y)).toNat
  | 34 => some ((a <<< (b % t.bits)) % t.modulus)
  | 35 => some (t.encode (x / (2^(b % t.bits))))
  | _ => none

structure View where
  size : Nat
  read : Nat → Nat
  store : Option (Nat → Nat → State × Memory) := none

def sliceWord (xs : List Nat) (i : Nat) := (Wire.itemAt xs i).getD 0

-- Even a duplicated ticket is usable only at its granted binding.
def Memory.region (m : Memory) (ticket slot : Nat) (kind : LoanKind) : Option Region := do
  guard (ticket < m.loans.next)
  let r ← m.loans.rights.live ticket
  guard (r.size < 2^64 ∧ r.slot = slot ∧ r.kind = kind)
  return r

def advance (s : State) : State := {s with frame := {s.frame with pc := s.frame.pc+1}}

def view (s : State) (m : Memory) (slot : Nat) (shape : Option Shape) : Option View := do
  match ← s.frame.get (.slot slot) with
  | .owned w n a =>
    guard (shape = some ⟨w,.owned n⟩ ∧ n < 2^64)
    return ⟨n,a,some fun i v => (s.write (.slot slot) (.owned w n (storeByte a i v)),m)⟩
  | .slice w xs =>
    guard ((shape = some ⟨w,.slice none⟩ ∨ shape = some ⟨w,.slice (some xs.length)⟩) ∧
      xs.length < 2^64)
    return ⟨xs.length,sliceWord xs,none⟩
  | .loan t =>
    let r ← m.region t slot .sequence
    guard (shape = some ⟨r.width,.loan none⟩ ∨ shape = some ⟨r.width,.loan (some r.size)⟩)
    return ⟨r.size,fun i => m.heap (r.base+i),some fun i v =>
      (advance s,m.write r i v)⟩
  | .buffer .. | .bufferRef .. | .array .. | .word _ | .variant .. | .other _ => failure

-- An owned buffer is a value at a particular frame location. Only an
-- inout operand names shared storage, by a live, width-checked ticket.
-- Re-resolve the location on every access, including length and borrow.
structure BufferView where
  size : Nat
  read : Nat → Datum
  put : Nat → Nat → State × Memory

def putWord (a : Nat → Datum) (i v : Nat) := fun j => if j = i then .word v else a j

def bufferView (s : State) (m : Memory) (slot : Nat) (ty : BufferType) (inout : Bool) :
    Option BufferView := do
  match ← s.frame.get (.slot slot) with
  | .buffer kind n a =>
    guard (inout = false ∧ ty = kind ∧ n < 2^64)
    return ⟨n,a,fun i v => (s.write (.slot slot) (.buffer kind n (putWord a i v)),m)⟩
  | .loan t =>
    let r ← m.region t slot .buffer
    guard (inout = true ∧ ty = .word r.width)
    return ⟨r.size,fun i => .word (m.heap (r.base+i)),fun i v => (advance s,m.write r i v)⟩
  | .word _ | .owned .. | .slice .. | .array .. | .bufferRef .. | .variant .. | .other _ => none

def initializer (s : State) (width size x : Nat) : Option Nat := do
  guard (size < 2^64)
  operand s width x

-- Never inspect a cell outside the live extent.
def readAt (s : State) (m : Memory) (d width : Nat) (a : View) (i : Nat) :
    Option (Except Nat (State × Memory)) := do
  if i < a.size then
    let v := a.read i
    guard (v < 2^width)
    return .ok (write s d v,m)
  return .error 3

/- Resolve the guard independently of the annotation. Invalid operands
   cannot establish a precondition. A malformed array access stops. -/
def Check.eval (c : Check) (s : State) (m : Memory) :
    Option (Except Nat (State × Memory)) := do
  match c with
  | .arithmetic d t op x y =>
    let a ← word s x
    let b ← word s y
    guard (a < t.modulus ∧ b < t.modulus)
    return (calculate t op a b).map fun v => (write s d v,m)
  | .load d slot ix shape =>
    let a ← view s m slot (some shape)
    let i ← operand s 64 ix
    readAt s m d shape.width a i
  | .store slot ix src shape =>
    let a ← view s m slot (some shape)
    let put ← a.store
    let i ← operand s 64 ix
    let v ← operand s shape.width src
    return if i < a.size then .ok (put i v) else .error 3
  | .bufGet d slot ix width shared =>
    let a ← bufferView s m slot (.word width) shared
    let i ← operand s 64 ix
    if i < a.size then
      match a.read i with
      | .word v =>
        guard (v < 2^width)
        return .ok (write s d v,m)
      | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .array .. | .loan _ | .variant .. | .other _ => none
    else return .error 3
  | .bufSet slot ix src width shared =>
    let a ← bufferView s m slot (.word width) shared
    let i ← operand s 64 ix
    let v ← operand s width src
    return if i < a.size then .ok (a.put i v) else .error 3
  | .strByte d src ix =>
    match ← s.frame.get (.reg src) with
    | .array n a =>
      let i ← word s ix
      return if i < n then .ok (write s d (a i % 256),m) else .error 3
    | .word _ | .loan _ | .owned .. | .slice .. | .buffer .. | .bufferRef .. | .variant .. | .other _ => none

def Precondition (c : Check) (s : State) (m : Memory) :=
  ∃ result, c.eval s m = some (.ok result)

-- A string is a sequence of bytes. The index is into the current
-- register value, including when that value was copied from a slot.
theorem strByte_iff {s : State} (live : s.frame.get (.reg src) = some (.array n a))
    (index : word s ix = some i) :
    Precondition (.strByte d src ix) s m ↔ i < n := by
  by_cases ok : i < n <;> simp [Precondition,Check.eval,live,index,ok]

theorem strByte_frame {s : State} (live : s.frame.get (.reg src) = some (.array n a))
    (index : word s ix = some i) (ok : i < n) (different : src ≠ d) :
    let t := write s d (a i % 256)
    (Check.strByte d src ix).eval s m = some (.ok (t,m)) ∧
      t.frame.get (.reg src) = some (.array n a) := by
  simp [Check.eval,live,index,ok,write,Stack.write,Frame.write,different]

def Check.index (s : State) : Check → Option Nat
  -- The asserted maximum is about a u64, not an arbitrary natural.
  | .load _ _ i _ | .store _ i _ _ => operand s 64 i
  | .strByte _ _ i => word s i
  | .arithmetic .. | .bufGet .. | .bufSet .. => none

def Check.bufferOp : Check → Bool
  | .bufGet .. | .bufSet .. => true
  | .arithmetic .. | .load .. | .store .. | .strByte .. => false

def finish (s : State) (m : Memory) (e : Exit) : Packets.Op (.run s) :=
  .tick (.stop s e) m.unwind

def checked (s : State) (m : Memory) (o : Origin) (c : Check) (b : Bounds) :
    Packets.Op (.run s) :=
  if let .indexMax n := b then
    if c.bufferOp then finish s m .unsupported else
    if (c.index s).any (n < ·) then finish s m (.proofGap o) else resolve
  else resolve
where
  resolve : Packets.Op (.run s) :=
    match c.eval s m with
    | none =>
      match c with
      | .load .. | .store .. | .bufGet .. | .bufSet .. => finish s m .unsupported
      | .arithmetic .. | .strByte .. => .request []
    | some (.ok (t,u)) => .tick (.run t) u
    | some (.error k) => finish s m (if b = .proved then .proofGap o else .trap k o)

theorem replacement (h : Precondition c s m) (o : Origin) :
    checked s m o c .proved = checked s m o c .checked := by
  obtain ⟨⟨t,u⟩,ok⟩ := h
  simp only [checked,checked.resolve,ok]

-- A represented enum records the nominal definition, active variant
-- and one opaque token per field. No equation about field contents is
-- needed. For a general aggregate the tag keeps its old full range.
def readTag (s : State) (decl src width : Nat) : Option Nat := do
  match ← s.frame.get (.reg src) with
  | .variant id tag _ =>
    guard (id = decl ∧ tag < 2^width)
    return tag
  | .word _ | .array .. | .buffer .. | .bufferRef .. | .owned .. | .slice .. | .loan _ | .other _ => none

def activeField (s : State) (decl slot tag field : Nat) : Bool :=
  match s.frame.get (.slot slot) with
  | some (.variant id k fields) => decide (id = decl ∧ k = tag ∧ field < fields.length)
  | _ => false

-- Record contents are still opaque, one token per declared field.
def BorrowType.accepts : BorrowType → Datum → Bool
  | .record _ fields,.other data => decide (data.length = fields)
  | .text _,.array n _ => decide (n < 2^64)
  | _,_ => false

def execute (p : Code) (mode : Mode) (s : State) (m : Memory) (i : Instruction) :
    Packets.Op (.run s) :=
  let go := fun t => Packets.Op.tick (s := s) (.run t) m
  match i.action with
  | .guard c b => checked s m i.origin c b
  -- The compiler's Proved tag is checked against the live object buffer.
  -- A borrowed record stays opaque; it cannot manufacture a loan or word.
  | .borrow d slot ix elem =>
    match bufferView s m slot (.object elem) false, operand s 64 ix with
    | some a, some j =>
      if j < a.size then
        let v := a.read j
        if elem.accepts v then go (s.write (.reg d) v)
        else finish s m .unsupported
      else finish s m (.proofGap i.origin)
    | none,_ | some _,none => finish s m .unsupported
  | .literal d v => go (write s d v)
  | .pureOpaque d width => .assign (.reg d) width
  | .enumTag d width decl x =>
    match readTag s decl x width with
    | some k => go (write s d k)
    | none => .assign (.reg d) width
  | .variantRead d width decl slot tag field bytes =>
    if activeField s decl slot tag field then .assign (.reg d) width else .request bytes
  | .pureStore slot => .assign (.slot slot) 0
  | .drop slot => go (release s slot)
  | .complement d width x =>
    match operand s width x with
    | some a => go (write s d (2^width - 1 - a))
    | none => .request []
  | .negWrap d t x =>
    match operand s t.bits x with
    | some a => go (write s d (t.encode (-t.value a)))
    | none => .request []
  | .empty d ty => go (s.write (.reg d) (.buffer ty 0 (fun _ => .other [])))
  | .bufField d slot ty shared =>
    match bufferView s m slot ty shared with
    | some _ => go (s.write (.reg d) (.bufferRef slot ty))
    | none => finish s m .unsupported
  | .bufLen d slot ty shared =>
    match bufferView s m slot ty shared with
    | some a => go (write s d a.size)
    | none => finish s m .unsupported
  | .copy d x take =>
    match s.frame.get x with
    | some v => go (s.write d v (if take then some x else none))
    | none => finish s m .unsupported
  | .cast d src dst x =>
    match operand s src.bits x with
    | some a => go (write s d (dst.encode (src.value a)))
    | none => .request []
  | .binary d t tag x y =>
    match (do plain t tag (← word s x) (← word s y)) with
    | some v => go (write s d v)
    | none => .request []
  | .fill d n x width =>
    match initializer s width n x with
    | some v => go (s.write (.reg d) (.owned width n (fun _ => v)))
    | none => finish s m .unsupported
  | .length d slot shape =>
    match view s m slot shape with
    | some a => go (write s d a.size)
    | none => finish s m .unsupported
  | .strLen d src =>
    match s.frame.get (.reg src) with
    | some (.array n _) => go (write s d n)
    | none | some (.word _) | some (.loan _) | some (.buffer ..) | some (.owned ..) | some (.slice ..)
    | some (.bufferRef ..) | some (.variant ..) | some (.other _) => .request []
  | .jump j => go (s.goto j)
  | .branch c y n =>
    match word s c with
    | some v => if v = 1 then go (s.goto y) else if v = 0 then go (s.goto n) else finish s m .unsupported
    | none => finish s m .unsupported
  | .switch x cases fallback =>
    match word s x with
    | some a => go (s.goto ((cases.lookup a).getD fallback))
    | none => finish s m .unsupported
  | .ret r =>
    match s.frame.get (.reg r), s.saved with
    | some v, [] => finish s m (.returned v)
    | some v, caller::rest => .tick (.run (caller.resume rest v)) m.leave
    | none, _ => finish s m .unsupported
  | .trap k => finish s m (terminalExit p mode s k i.origin)
  | .interrupt => .interrupt i.origin
  | .direct _ _ _ _ bytes | .effect bytes => .request bytes

theorem strLen_frame {s : State} (live : s.frame.get (.reg src) = some (.array n a))
    (different : src ≠ d) :
    execute p mode s m {action := .strLen d src} = .tick (.run (write s d n)) m ∧
    (write s d n).frame.get (.reg src) = some (.array n a) := by
  simp [execute,live,write,Stack.write,Frame.write,different]

def dispatch (p : Code) : (i : Config) → Packets.machine.Op i
  | (.stop ..,_) => Packets.Op.done
  | (.run s,w) =>
    match fetch p (point s) with
    | some i => execute p w.mode s w.memory i
    | none => finish s w.memory .unsupported

theorem borrow_frame (hit : fetch p (point s) = some inst) (op : inst.action = .borrow d slot ix elem)
    (w : World) (live : s.frame.get (.slot slot) = some (.buffer (.object elem) n a))
    (size : n < 2^64) (index : operand s 64 ix = some i)
    (typed : i < n → elem.accepts (a i)) :
    (i < n → ∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run (s.write (.reg d) (a i)),w)) ∧
    (n ≤ i → execute p w.mode s w.memory inst = finish s w.memory (.proofGap inst.origin)) ∧
    ∀ v, (s.write (.reg d) v).saved = s.saved ∧
      ∀ y, y ≠ .reg d → (s.write (.reg d) v).frame.get y = s.frame.get y := by
  refine ⟨?_,?_,fun v => ⟨rfl,fun y ne => (assign_frame s _ y v ne).1⟩⟩
  · intro ok j
    have h : dispatch p (.run s,w) =
        Packets.Op.tick (.run (s.write (.reg d) (a i))) w.memory := by
      simp [dispatch,hit,execute,op,bufferView,live,guard,size,index,ok,typed ok]; rfl
    unfold Step
    rw [h]
    exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩
  · intro bad
    simp [execute,op,bufferView,live,guard,size,index,Nat.not_lt.mpr bad]

theorem pure_register (hit : fetch p (point s) = some i) (op : i.action = .pureOpaque dst width)
    (w : World) (v : Datum) :
    Step (dispatch p) (.run s,w) (.run (s.write (.reg dst) (Packets.result width v)),w) := by
  apply assign_step
  simp only [dispatch,hit,execute,op]
  rfl

theorem pure_slot (hit : fetch p (point s) = some i) (op : i.action = .pureStore slot)
    (w : World) (v : Datum) :
    Step (dispatch p) (.run s,w) (.run (s.write (.slot slot) v),w) := by
  apply assign_step (width := 0) (v := v)
  simp only [dispatch,hit,execute,op]
  rfl

-- Release removes the binding itself, including access to any ticket.
theorem drop_frame (hit : fetch p (point s) = some i) (op : i.action = .drop slot) (w : World) :
    let t := release s slot
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run t,w)) ∧
      t.frame.get (.slot slot) = none ∧ (∀ shape, view t w.memory slot shape = none) ∧
      (∀ ty shared, bufferView t w.memory slot ty shared = none) ∧ t.saved = s.saved ∧
      ∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro t
  have gone : t.frame.get (.slot slot) = none := by simp [t,release]
  refine ⟨?_,gone,fun _ => by simp [view,gone],fun _ _ => by simp [bufferView,gone],
    rfl,fun x ne => by simp [t,release,ne]⟩
  intro j
  have h : dispatch p (.run s,w) = Packets.Op.tick (.run t) w.memory := by
    simp only [dispatch,hit,execute,op]; rfl
  unfold Step
  rw [h]
  exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩

-- Returning from a read-only invocation resumes exactly the saved
-- caller. For any well-typed result, the summary admits that same step;
-- it can never use a fact about the particular result the helper chose.
theorem call_frame (hit : fetch p (point s) = some i) (op : i.action = .pureOpaque dst width)
    (w : World) (v : Datum) (typed : Packets.result width v = v) :
    let caller := Saved.mk s.id s.frame dst
    let t := caller.resume s.saved v
    Step (dispatch p) (.run s,w) (.run t,{w with memory := w.memory.enter.leave}) ∧
      t.saved = s.saved ∧ ∀ x, x ≠ .reg dst → t.frame.get x = s.frame.get x := by
  intro caller t
  have h := pure_register hit op w v
  rw [typed] at h
  exact ⟨h,rfl,fun x ne => (assign_frame s _ x v ne).1⟩

theorem opaque_step (hit : fetch p (point s) = some i) (effect : i.action = .effect bytes)
    (w : World) (r : Reply) :
    Step (dispatch p) (.run s,w)
      ((r.resolve w.memory).1.next s,⟨r.update w.memory,.interaction (point s) bytes r.events::w.history,w.mode⟩) := by
  apply request_step
  simp only [dispatch,hit,execute,effect]
  rfl

end Oath.BIR.Generic
