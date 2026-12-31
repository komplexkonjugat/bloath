import Oath.Source.Scalar.Eval
import Oath.Ground.Total

/- A source step evaluates one ordered operation, predicate, loop
   transfer, call or exit. Loops bind fresh names for their carried
   values. A back edge simultaneously substitutes the new values in the
   same continuation. Neither iteration count nor call depth is fuelled. -/
namespace Oath.Source.Control
open Scalar (Value TypeOf Inputs Op Parameter)
set_option backward.match.sparseCases false

inductive LocalKey where
  | named (slot : Nat)
  | cursor (loop : Nat)
  | limit (loop : Nat)
  deriving DecidableEq

abbrev Transfer := List (Nat × Value)

def substitute (x : Inputs) (vs : Transfer) : Inputs := fun i =>
  match vs.lookup i with
  | none => x i
  | some v => v.eval x

def put (x : Inputs) (cell r : Nat) : Inputs := fun i => if i = cell then r else x i

inductive Flow where
  | perform (origin : Nat) (op : Op) (a b : Value) (next : Unit → Flow)
  | test (c : Value) (yes no : Unit → Flow)
  | loop (label : Nat) (names : List (Nat × LocalKey)) (initial : Transfer) (body : Unit → Flow)
  | again (label : Nat) (values : Transfer)
  | call (origin : Nat) (callee : Symbol) (args : List Value) (ty : TypeOf) (next : Unit → Flow)
  | ret (v : Value)
  | fail (kind origin : Nat)
  | outside

structure Function where
  params : List Parameter
  result : TypeOf
  body : Flow
  contractSlots : Nat := 0

abbrev Program := List (Symbol × Function)
abbrev Loops := List (Nat × Flow)

-- A continue discards every younger loop binding. Labels are local to
-- an invocation, so recursion cannot capture the caller's loop.
def rewind (label : Nat) : Loops → Option Loops
  | [] => none
  | (k,t)::hs => if label = k then some ((k,t)::hs) else rewind label hs

structure Caller where
  fn : Symbol
  origin : Nat
  words : Inputs
  loops : Loops
  next : Flow

inductive Outcome where
  | returned (bits : Nat)
  | denied (origin : Nat)
  | trap (kind : Nat) (fn : Symbol) (origin : Nat) (blame : Option (Symbol × Nat) := none)
  deriving DecidableEq

def fault (mode : BIR.Mode) (fn : Symbol) (stack : List Caller) (kind origin : Nat) : Outcome :=
  if kind = 4 then
    match stack with
    | [] => if mode = .contract then .denied origin else .trap kind fn origin
    | c::_ => .trap kind fn origin (some (c.fn,c.origin))
  else .trap kind fn origin

inductive State where
  | run (fn : Symbol) (words : Inputs) (loops : Loops) (stack : List Caller) (term : Flow)
  | stop (outcome : Outcome)

def actuals (x : Inputs) (args : List Value) : Inputs := fun i =>
  ((byIndex args i).map (Value.eval x)).getD 0

-- Parameters occupy low cells. The other cells are disjoint between
-- return values (even) and simultaneous loop bindings (odd).
def resultCell (arity origin : Nat) := arity + 2 * origin

def step (db : Program) (mode : BIR.Mode) : State → Option State
  | .stop _ => none
  | .run fn x hs cs t =>
    match t with
    | .perform o op a b k =>
      match op.run (a.eval x) (b.eval x) with
      | .error e => some (.stop (.trap e fn o))
      | .ok _ => some (.run fn x hs cs (k ()))
    | .test c y n => some (.run fn x hs cs (if c.eval x = 1 then y () else n ()))
    | .loop j _ init body => some (.run fn (substitute x init) ((j,body ())::hs) cs (body ()))
    | .again j vs => do
      let some (h::rest) := rewind j hs | none
      return .run fn (substitute x vs) (h::rest) cs h.2
    | .call o g args _ k => do
      let f ← db.lookup g
      return .run g (actuals x args) [] (⟨fn,o,x,hs,k ()⟩::cs) f.body
    | .ret v =>
      match cs with
      | [] => some (.stop (.returned (v.eval x)))
      | c::rest => do
        let f ← db.lookup c.fn
        let dst := resultCell f.params.length c.origin
        return .run c.fn (put c.words dst (v.eval x)) c.loops rest c.next
    | .fail k o => some (.stop (fault mode fn cs k o))
    | .outside => none

def Edge (db : Program) (mode : BIR.Mode) (a b : State) := step db mode a = some b

theorem attribution (fn : Symbol) (c : Caller) (cs : List Caller) (o m) :
    fault .contract fn [] 4 o = .denied o ∧
    fault .frozen fn [] 4 o = .trap 4 fn o ∧
    fault m fn (c::cs) 4 o = .trap 4 fn o (some (c.fn,c.origin)) ∧
    fault m fn (c::cs) 5 o = .trap 5 fn o := ⟨rfl,rfl,rfl,rfl⟩

end Oath.Source.Control
