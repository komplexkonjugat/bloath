import Oath.Source.Aggregate.Semantics

/- Source continuations carry the values of live locals and the set of
   owners still needed after the expression. At a fork a dying owner can
   have a different last use on each arm. Do not commute the destructor
   of the receiver through a possibly trapping access. -/
namespace Oath.Source.Aggregate
set_option backward.match.sparseCases false

abbrev Cont := Env → Value → Flow
abbrev Invoke := Nat → Symbol → List Value → (Value → Flow) → Flow
structure Exits where
  ret : Cont
  call : Invoke
  owners : List Nat

structure Term where
  uses : List Nat
  run : Exits → Env → List Nat → Cont → Flow
  stops : Bool := false

def put (s : Env) (i : Nat) (v : Value) := (i,v)::s.filter (·.1 != i)
def constant (v : Value) : Term := ⟨[],fun _ s _ k => k s v,false⟩
def unit := constant (.word 0)
def read (i : Nat) : Term := ⟨[i],fun _ s _ k =>
  match s.lookup i with | some v => k s v | none => .outside,false⟩

def future (a : Term) (after : List Nat) := if a.stops then a.uses else a.uses ++ after

def discharge (s : Env) (k : Env → Flow) : List Nat → Flow
  | [] => k s
  | i::rest =>
    match s.lookup i with
    | none => discharge s k rest
    | some v => .drop i v fun _ => discharge (s.filter (·.1 != i)) k rest

def release (e : Exits) (s : Env) (keep : List Nat) (k : Env → Flow) :=
  discharge s k (e.owners.filter (!keep.contains ·))

def bindLocal (i : Nat) (a : Term) : Term :=
  ⟨a.uses,fun e s after k => a.run e s after fun u v => k (put u i v) (.word 0),false⟩

def seq (a b : Term) : Term :=
  ⟨a.uses ++ b.uses,fun e s after k => a.run e s (future b after) fun u _ => b.run e u after k,
    a.stops || b.stops⟩

def scope (a : Term) : Term := ⟨a.uses,fun e s after k =>
  a.run e s after fun u v =>
    discharge u (fun w => k (w.filter fun p => (s.lookup p.1).isSome) v)
      (e.owners.filter fun j => (s.lookup j).isNone),a.stops⟩

def returning (a : Term) : Term :=
  ⟨a.uses,fun e s _ _ => a.run e s [] e.ret,true⟩

def branch (c yes no : Term) (tag : Option Nat := none) : Term :=
  ⟨c.uses ++ yes.uses ++ no.uses,fun e s after k =>
    let arm := fun (t : Term) u => release e u (future t after) fun w => t.run e w after k
    c.run e s (future yes after ++ future no after) fun u v =>
      match tag with
      | none => .test v (fun _ => arm yes u) (fun _ => arm no u)
      | some j => .switch v [j] fun choice => arm (if choice.isSome then yes else no) u,
    yes.stops && no.stops⟩

def perform (o : Nat) (op : Op) (args : List Value) (s : Env) (k : Cont)
    (root : Option Nat := none) : Flow :=
  .perform o op args (fun _ => k s (apply op args)) root

def arguments (e : Exits) (after : List Nat) (k : Env → List Value → Flow) : List Term → Env → Flow
  | [],s => k s []
  | a::rest,s => a.run e s (rest.flatMap Term.uses ++ after) fun u v =>
    arguments e after (fun w vs => k w (v::vs)) rest u

def combine (o : Nat) (op : Op) (args : List Term) : Term :=
  ⟨args.flatMap Term.uses,fun e s after k =>
    arguments e after (fun u vs => perform o op vs u k) args s,false⟩

def unary (o : Nat) (op : Scalar.Op) (a : Term) : Term :=
  ⟨a.uses,fun e s after k => a.run e s after fun u v => perform o (.calc op) [v,v] u k,false⟩

def invoke (o : Nat) (g : Symbol) (args : List Term) : Term :=
  ⟨args.flatMap Term.uses,fun e s after k =>
    arguments e after (fun u vs => e.call o g vs (k u)) args s,false⟩

-- Blood checks the initialization extent before constructing the
-- backing array. Both operands must be the source count.
def fill (o width n : Nat) (a : Term) : Term :=
  ⟨a.uses,fun e s after k => a.run e s after fun u v =>
    perform o (.calc (.binary ⟨64,false⟩ .eq)) [.word n,.word n] u fun w eq =>
      .test eq (fun _ => perform o (.repeat width n) [v] w k) (fun _ => .fail 3 (some o)),false⟩

def withBuffer (o i : Nat) (a : Value) (seq : Sequence) (k : Unit → Flow) : Flow :=
  match seq with
  | .vec w => .borrow o i w a k
  | .text | .array _ => k ()

def lastUse (e : Exits) (s : Env) (i : Nat) (after : List Nat) (k : Cont) (v : Value) : Flow :=
  if e.owners.contains i && !after.contains i then discharge s (fun w => k w v) [i]
  else k s v

def access (o i : Nat) (seq : Sequence) (staged : Bool) (index : Option Term) : Term :=
  ⟨i::index.toList.flatMap Term.uses,fun e s after k =>
    match s.lookup i with
    | none => .outside
    | some a =>
      let root := if staged || seq == .text then none else some i
      arguments e (i::after) (fun u vs =>
        withBuffer o i a seq fun _ =>
          perform o (if index.isSome then .read seq else .length seq) (a::vs) u
            (fun w => lastUse e w i after k) root) index.toList s,false⟩

-- Index and computed operands are evaluated before BufSet borrows the
-- destination. A place operand is loaded when the intrinsic consumes it.
def mutate (o i : Nat) (op : Op) (args : List Term) (place : Option Term := none) : Term :=
  let pending := place.toList
  ⟨i::(args ++ pending).flatMap Term.uses,fun e s after k =>
    match s.lookup i with
    | none => .outside
    | some a =>
      arguments e (i::pending.flatMap Term.uses ++ after) (fun u vs =>
        let use := fun _ : Unit =>
          arguments e (i::after) (fun w tail =>
            if w.lookup i = some a then
              perform o op (a::vs ++ tail) w (fun z v => lastUse e (put z i v) i after k (.word 0)) (some i)
            else .outside) pending u
        match op with
        | .write seq => withBuffer (o+1) i a seq use
        | _ => use ()) args s,false⟩

def whileLoop (o : Nat) (c body : Term) : Term :=
  ⟨c.uses ++ body.uses,fun e s after k =>
    let fresh := s.map fun (i,_) => (i,Value.input i)
    let keep := c.uses ++ body.uses ++ after
    .loop o s fun _ =>
      c.run e fresh keep fun u v =>
        .test v (fun _ => body.run e u keep fun w _ => .again o w)
          (fun _ => release e u after fun w => k w (.word 0)),false⟩

structure Arm where
  tag : Nat
  slots : List Nat
  body : Term

def payload (o decl tag : Nat) (a : Value) (k : Env → Flow) :
    List (Nat × Nat) → Env → Flow
  | [],s => k s
  | (slot,j)::rest,s =>
    perform o (.project [(.variant decl tag,j)]) [a] s fun u v =>
      payload o decl tag a k rest (put u slot v)

def casesOf (o decl width : Nat) (a : Term) (arms : List Arm) (fallback : Term) : Term :=
  ⟨a.uses ++ arms.flatMap (·.body.uses) ++ fallback.uses,fun e s after k =>
    a.run e s (arms.flatMap (·.body.uses) ++ fallback.uses ++ after) fun u v =>
      perform o (.tag decl width) [v] u fun w tag =>
        .switch tag (arms.map Arm.tag) fun choice =>
          match arms.find? (fun row => some row.tag == choice) with
          | none => fallback.run e w after k
          | some row =>
            payload o decl row.tag v (fun r => row.body.run e r after k) row.slots.zipIdx w,false⟩

structure Function where
  params : Nat
  owners : List Nat
  body : Term

abbrev Program := List (Symbol × Function)

structure Callee where
  fn : Nat
  args : List BIR.Generic.Input
  width : Nat

def Function.run (f : Function) (invoke : Invoke) (s : Env) (finish : Value → Flow) : Flow :=
  let ret := fun u v => discharge u (fun _ => finish v) f.owners
  f.body.run ⟨ret,invoke,f.owners⟩ s [] ret

def expand (db : Program) (info : List (Symbol × Callee)) : Nat → Invoke
  | 0 => fun _ _ _ _ => .outside
  | n+1 => fun o key args k =>
    match db.lookup key,info.lookup key with
    | some f,some c =>
      if args.length = f.params ∧ args.length = c.args.length then
        .enter o c.fn c.width (c.args.zip args) fun _ =>
          f.run (expand db info n) (args.zipIdx.map fun (v,i) => (i,v)) fun v => .leave v fun _ => k v
      else .outside
    | _,_ => .outside

def startFlow (db : Program) (info : List (Symbol × Callee)) (f : Function) : Flow :=
  f.run (expand db info db.length) ((List.range f.params).map fun i => (i,.input i)) .ret

end Oath.Source.Aggregate
