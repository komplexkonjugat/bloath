import Oath.Source.Aggregate.Values

/- A source transition consumes exactly one effect. In particular a
   later successful operation cannot excuse a preceding bounds fault.
   The environment is substituted simultaneously at a loop header.
   A call embeds the independently resolved callee in the continuation;
   enter and leave are separate observable events. -/
namespace Oath.Source.Aggregate
open BIR.Generic (Datum)
set_option backward.match.sparseCases false

abbrev Env := List (Nat × Value)
def substitute (x : Inputs) (s : Env) : Inputs := fun i =>
  match s.lookup i with
  | some a => a.eval x
  | none => x i

inductive Flow where
  | perform (origin : Nat) (op : Op) (args : List Value) (next : Unit → Flow)
      (root : Option Nat := none)
  | test (c : Value) (yes no : Unit → Flow)
  | switch (c : Value) (arms : List Nat) (next : Option Nat → Flow)
  | loop (label : Nat) (initial : Env) (body : Unit → Flow)
  | again (label : Nat) (values : Env)
  | borrow (origin localId width : Nat) (value : Value) (next : Unit → Flow)
  | drop (localId : Nat) (value : Value) (next : Unit → Flow)
  | enter (origin callee width : Nat) (args : List (BIR.Generic.Input × Value)) (body : Unit → Flow)
  | leave (v : Value) (next : Unit → Flow)
  | ret (v : Value)
  | fail (kind : Nat) (origin : BIR.Origin)
  | outside

abbrev Loops := List (Nat × Flow)

def rewind (label : Nat) : Loops → Option Loops
  | [] => none
  | (key,t)::hs => if key = label then some ((key,t)::hs) else rewind label hs

inductive Outcome where
  | returned (v : Datum)
  | trap (fn kind : Nat) (origin : BIR.Origin)
  | denied

inductive State where
  | run (fn : Nat) (x : Inputs) (hs : Loops) (callers : List Nat) (t : Flow)
  | stop (o : Outcome)

def number : Datum → Option Nat
  | .word n => some n
  | .lanes .. | .text .. | .tuple .. | .record .. | .variant .. | .owned .. | .slice ..
  | .buffer .. | .bufferRef .. | .loan .. | .fixed .. | .other .. => none

def step (mode : BIR.Mode) : State → Option State
  | .stop _ => none
  | .run fn x hs cs t => do
    let go := fun u => State.run fn x hs cs u
    match t with
    | .perform o op args next _ =>
      match ← op.run (args.map (Value.eval x)) with
      | .ok _ => return go (next ())
      | .error k => return .stop (.trap fn k (some o))
    | .test c y n =>
      let v ← number (c.eval x)
      if v = 1 then return go (y ())
      if v = 0 then return go (n ())
      none
    | .switch c arms next =>
      let v ← number (c.eval x)
      return go (next (if arms.any (fun j => v == j) then some v else none))
    | .loop j s body =>
      return .run fn (substitute x s) ((j,body ())::hs) cs (body ())
    | .again j s =>
      match rewind j hs with
      | some ((key,body)::rest) => return .run fn (substitute x s) ((key,body)::rest) cs body
      | none | some [] => none
    | .borrow _ _ w v next =>
      let _ ← size (.vec w) (v.eval x)
      return go (next ())
    | .drop _ _ next => return go (next ())
    | .enter _ g _ args body =>
      guard (args.all fun (ty,v) => ty.accepts (v.eval x))
      return .run g x hs (fn::cs) (body ())
    | .leave _ next =>
      match cs with
      | caller::rest => return .run caller x hs rest (next ())
      | [] => none
    | .ret v => guard cs.isEmpty; return .stop (.returned (v.eval x))
    | .fail k o =>
      if k = 4 ∧ mode = .contract ∧ cs.isEmpty then return .stop .denied
      return .stop (.trap fn k o)
    | .outside => none

def Edge (mode : BIR.Mode) (a b : State) := step mode a = some b

end Oath.Source.Aggregate
