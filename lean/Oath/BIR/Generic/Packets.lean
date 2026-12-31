import Oath.BIR.Generic.Rights
import Oath.BIR.Generic.Floats

/- The index is the current control state. A shape determines a reply
   type and a successor for every reply. Refining the index with memory
   and observations leaves the available replies unchanged. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

structure Signature (I : Type) where
  Op : I → Type
  Reply : {i : I} → Op i → Type
  next : {i : I} → (op : Op i) → Reply op → I

def Scope.track {I W : Type} (s : Signature I)
    (update : ∀ {i} (op : s.Op i), s.Reply op → W → s.Reply op × W) : Signature (I × W) where
  Op i := s.Op i.1
  Reply := s.Reply
  next := fun {i} op a =>
    let (answer,w) := update op a i.2
    (s.next op answer,w)

structure Site where
  definition : Nat
  block : Nat
  pc : Nat
  deriving DecidableEq, Repr

-- Scalar cells contain raw words. A non-scalar borrow is identified by
-- its linked element type and cannot be used as a scalar buffer.
inductive Leaf where
  | word (width : Nat)
  | text
  deriving DecidableEq

inductive BorrowType where
  | text (elem : Nat)
  | record (elem decl : Nat) (fields : List Leaf)
  deriving DecidableEq

inductive BufferType where
  | word (width : Nat)
  | object (type : BorrowType)
  deriving DecidableEq

inductive Datum where
  | word (n : Nat)
  -- The list fixes the lane count. A comparison instead builds an
  -- ordinary owned [bool; n], usable by select and by array operations.
  | lanes (format : FP) (words : List Nat)
  | owned (width size : Nat) (read : Nat → Nat)
  | slice (width : Nat) (words : List Nat)
  | buffer (type : BufferType) (size : Nat) (read : Nat → Datum)
  -- The result of reading a Vec field identifies its source, but carries
  -- neither an owned copy nor the authority of a mutable ticket.
  | bufferRef (slot : Nat) (type : BufferType)
  | text (bytes : List Nat)
  | tuple (fields : List Datum)
  | record (decl : Nat) (fields : List Datum)
  | variant (decl tag : Nat) (fields : List Datum)
  | fixed (items : List Datum)
  | loan (ticket : Nat)
  | other (data : List Nat)

abbrev State := Stack Datum
abbrev Values := Loc → Option Datum

def point (s : State) : Site := ⟨s.id,s.frame.block,s.frame.pc⟩

inductive Exit where
  | returned (v : Datum)
  | denied
  | trap (kind : Nat) (origin : Origin) (caller : Option Nat := none)
  | interrupt (origin : Origin)
  | proofGap (origin : Origin)
  | unsupported

inductive Control where
  | run (state : State)
  | stop (atState : State) (reason : Exit)

/- Opaque interactions retain the full request, including the original
   operands. Replies can change every value, the heap and the service
   state, suspend indefinitely, exit, or enter code (including callbacks).
   No purity, single-result, totality or freshness assumption is made. -/
inductive Transfer where
  | resume (values : Values)
  | invoke (definition dst : Nat) (caller callee : Values)
  | exit (reason : Exit)
  | wait

inductive Permission where
  | lend (parent offset size slot : Nat)
  | close (ticket : Nat)

def Permission.apply (l : Loans) : Permission → Option Loans
  | .lend p i n slot => l.lend p i n slot
  | .close t => l.close t

structure Reply where
  transfer : Transfer
  heap : Heap
  events : List Nat
  permissions : List Permission := []

inductive Event where
  | interaction (site : Site) (request response : List Nat)
  | interrupted (site : Site) (origin : Origin)

structure World where
  memory : Memory
  history : List Event := []
  mode : Mode := .frozen

def Transfer.next (s : State) : Transfer → Control
  | .resume get => .run {s with frame := ⟨s.frame.block,s.frame.pc+1,get⟩}
  | .invoke id dst caller callee =>
    let saved := Saved.mk s.id {s.frame with get := caller} dst
    .run ⟨id,⟨0,0,callee⟩,saved::s.saved⟩
  | .exit e => .stop s e
  | .wait => .run s

def Transfer.scope (w : Memory) : Transfer → Memory
  | .invoke .. => w.enter
  | .resume .. | .exit .. | .wait => w

-- Save the caller before granting anything to the callee. A malformed
-- permission sequence cannot resume with the original permissions and
-- an unchecked replacement heap.
def Reply.resolve (r : Reply) (w : Memory) : Transfer × Memory :=
  let base := r.transfer.scope w
  match r.permissions.foldlM Permission.apply base.loans with
  | none => (.exit .unsupported,w.unwind)
  | some l =>
    let m := {base with heap := r.heap, loans := l}
    (r.transfer,match r.transfer with
      | .exit .. => m.unwind
      | .invoke .. | .resume .. | .wait => m)

def Reply.update (r : Reply) (w : Memory) := (r.resolve w).2

namespace Packets

-- A pure result is arbitrary within its type. Width zero denotes an
-- uninterpreted value. No reply can change any other location or world.
def result (width : Nat) (v : Datum) : Datum :=
  if width = 0 then v else
    match v with
    | .word n => .word (n % 2^width)
    | _ => .word 0

inductive Op : Control → Type where
  | tick (next : Control) (memory : Memory) : Op (.run s)
  | assign (dst : Loc) (width : Nat) : Op (.run s)
  | request (bytes : List Nat) : Op (.run s)
  | interrupt (origin : Origin) : Op (.run s)
  | done : Op (.stop s reason)

def Answer : {i : Control} → Op i → Type
  | _, .tick .. | _, .interrupt _ => Unit
  | _, .assign .. => Datum
  | _, .request _ => Reply
  | _, .done => Empty

def next : {i : Control} → (p : Op i) → Answer p → Control
  | _, .tick j _, _ => j
  | .run s, .assign dst width, v => .run (s.write dst (result width v))
  | .run s, .request _, r => r.transfer.next s
  | .run s, .interrupt o, _ =>
    match s.saved with
    | [] => .stop s (.interrupt o)
    | caller::rest => .run (caller.resume rest (.word 0))
  | _, .done, r => nomatch r

def update : {i : Control} → (p : Op i) → Answer p → World → Answer p × World
  | _, .tick _ m, a, w => (a,{w with memory := m})
  | _, .assign .., a, w => (a,w)
  | .run s, .request bytes, r, w =>
    let (transfer,memory) := r.resolve w.memory
    ({r with transfer},{w with memory, history := .interaction (point s) bytes r.events::w.history})
  | .run s, .interrupt o, a, w =>
    (a,⟨if s.saved.isEmpty then w.memory.unwind else w.memory.leave,
      .interrupted (point s) o::w.history,w.mode⟩)
  | _, .done, r, _ => nomatch r

def core : Signature Control := ⟨Op,Answer,next⟩
def machine := Scope.track (W := World) core update

end Packets

abbrev Config := Control × World

def Step (dispatch : (i : Config) → Packets.machine.Op i) (i j : Config) : Prop :=
  ∃ r : Packets.machine.Reply (dispatch i), Packets.machine.next (dispatch i) r = j

theorem assign_iff {dispatch : (i : Config) → Packets.machine.Op i}
    {s : State} {w : World} (h : dispatch (.run s,w) = Packets.Op.assign dst width) :
    Step dispatch (.run s,w) j ↔
      ∃ v, (.run (s.write dst (Packets.result width v)),w) = j := by
  unfold Step
  rw [h]
  rfl

theorem assign_step {dispatch : (i : Config) → Packets.machine.Op i}
    {s : State} {w : World} (h : dispatch (.run s,w) = Packets.Op.assign dst width)
    (v : Datum) :
    Step dispatch (.run s,w) (.run (s.write dst (Packets.result width v)),w) := by
  exact (assign_iff h).mpr ⟨v,rfl⟩

theorem assign_frame (s : State) (dst other : Loc) (v : Datum) (h : other ≠ dst) :
    (s.write dst v).frame.get other = s.frame.get other ∧
    (s.write dst v).saved = s.saved ∧ (s.write dst v).frame.pc = s.frame.pc + 1 := by
  simp [Stack.write,Frame.write,h]

theorem request_step {dispatch : (i : Config) → Packets.machine.Op i}
    {s : State} {w : World} (h : dispatch (.run s,w) = Packets.Op.request payload)
    (r : Reply) :
    Step dispatch (.run s,w)
      ((r.resolve w.memory).1.next s,⟨r.update w.memory,.interaction (point s) payload r.events::w.history,w.mode⟩) := by
  unfold Step
  rw [h]
  exact ⟨r,rfl⟩

end Oath.BIR.Generic
