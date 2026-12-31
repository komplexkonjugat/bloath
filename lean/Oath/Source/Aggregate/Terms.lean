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

abbrev Run := Exits → Env → List Nat → Cont → Flow

-- Compute the first non-place index once. Each enclosing indexed
-- place contributes a root and a load to the pending chain.
structure IndexedPlace where
  roots : List Nat
  index : Run
  load : Value → Run

structure Term where
  uses : List Nat
  run : Run
  stops : Bool := false
  -- Roots invalidated while forming this term. Blood settles operands
  -- before ownership analysis, so a possible move counts as a write.
  writes : List Nat := []
  place : Option IndexedPlace := none

def put (s : Env) (i : Nat) (v : Value) := (i,v)::s.filter (·.1 != i)
def constant (v : Value) : Term := {uses := [],run := fun _ s _ k => k s v}
def unit := constant (.word 0)
def read (i : Nat) : Term := ⟨[i],fun _ s _ k =>
  match s.lookup i with | some v => k s v | none => .outside,false,[],none⟩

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
  ⟨a.uses,fun e s after k => a.run e s after fun u v => k (put u i v) (.word 0),false,i::a.writes,none⟩

def seq (a b : Term) : Term :=
  ⟨a.uses ++ b.uses,fun e s after k => a.run e s (future b after) fun u _ => b.run e u after k,
    a.stops || b.stops,a.writes ++ b.writes,none⟩

def scope (a : Term) : Term := ⟨a.uses,fun e s after k =>
  a.run e s after fun u v =>
    discharge u (fun w => k (w.filter fun p => (s.lookup p.1).isSome) v)
      (e.owners.filter fun j => (s.lookup j).isNone),a.stops,a.writes,none⟩

def returning (a : Term) : Term :=
  ⟨a.uses,fun e s _ _ => a.run e s [] e.ret,true,a.writes,none⟩

def branch (c yes no : Term) (tag : Option Nat := none) : Term :=
  ⟨c.uses ++ yes.uses ++ no.uses,fun e s after k =>
    let arm := fun (t : Term) u => release e u (future t after) fun w => t.run e w after k
    c.run e s (future yes after ++ future no after) fun u v =>
      match tag with
      | none => .test v (fun _ => arm yes u) (fun _ => arm no u)
      | some j => .switch v [j] fun choice => arm (if choice.isSome then yes else no) u,
     yes.stops && no.stops,[c,yes,no].flatMap Term.writes,none⟩

def perform (o : Nat) (op : Op) (args : List Value) (s : Env) (k : Cont)
    (root : Option Nat := none) : Flow :=
  .perform o op args (fun _ => k s (apply op args)) root

def arguments (e : Exits) (after : List Nat) (k : Env → List Value → Flow) : List Term → Env → Flow
  | [],s => k s []
  | a::rest,s => a.run e s (rest.flatMap Term.uses ++ after) fun u v =>
    arguments e after (fun w vs => k w (v::vs)) rest u

-- Invalidating any root still read by a place forces the entire chain
-- in its own gap. Otherwise keep every owner live across the siblings.
private def prepare (e : Exits) (after : List Nat) (k : Env → List Term → Flow) :
    List Term → Env → Flow
  | [],s => k s []
  | a::rest,s =>
    let keep := rest.flatMap Term.uses ++ after
    match a.place with
    | some p =>
      if rest.any (fun t => p.roots.any t.writes.contains) then
        a.run e s keep fun u v =>
          prepare e after (fun w ts => k w (constant v::ts)) rest u
      else
        p.index e s (p.roots ++ keep) fun u v =>
          let load : Term := {uses := p.roots,run := p.load v}
          prepare e (p.roots ++ after) (fun w ts => k w (load::ts)) rest u
    | none => a.run e s keep fun u v =>
      prepare e after (fun w ts => k w (constant v::ts)) rest u

def operands (e : Exits) (after : List Nat) (k : Env → List Value → Flow)
    (args : List Term) (s : Env) : Flow :=
  prepare e after (fun u ts => arguments e after k ts u) args s

def combine (o : Nat) (op : Op) (args : List Term) : Term :=
  ⟨args.flatMap Term.uses,fun e s after k =>
    operands e after (fun u vs => perform o op vs u k) args s,false,args.flatMap Term.writes,none⟩

def unary (o : Nat) (op : Scalar.Op) (a : Term) : Term :=
  ⟨a.uses,fun e s after k => a.run e s after fun u v => perform o (.calc op) [v,v] u k,false,a.writes,none⟩

-- Calls consume the receiver and each argument in its own gap, including
-- calls implemented directly by a scalar operation or allocation.
def intrinsic (o : Nat) (op : Op) (args : List Term) : Term :=
  ⟨args.flatMap Term.uses,fun e s after k =>
    arguments e after (fun u vs => perform o op vs u k) args s,false,args.flatMap Term.writes,none⟩

def invoke (o : Nat) (g : Symbol) (args : List Term) : Term :=
  ⟨args.flatMap Term.uses,fun e s after k =>
    arguments e after (fun u vs => e.call o g vs (k u)) args s,false,args.flatMap Term.writes,none⟩

-- Blood checks the initialization extent before constructing the
-- backing array. Both operands must be the source count.
def fill (o width n : Nat) (a : Term) : Term :=
  ⟨a.uses,fun e s after k => a.run e s after fun u v =>
    perform o (.calc (.binary ⟨64,false⟩ .eq)) [.word n,.word n] u fun w eq =>
      .test eq (fun _ => perform o (.repeat width n) [v] w k) (fun _ => .fail 3 (some o)),false,a.writes,none⟩

def withBuffer (o i : Nat) (a : Value) (seq : Sequence) (k : Unit → Flow) : Flow :=
  match seq with
  | .vec w => .borrow o i w a k
  | .text | .array _ => k ()

def lastUse (e : Exits) (s : Env) (i : Nat) (after : List Nat) (k : Cont) (v : Value) : Flow :=
  if e.owners.contains i && !after.contains i then discharge s (fun w => k w v) [i]
  else k s v

private def indexed (i : Nat) (ix : Term) (leaf : Option Nat) (load : Value → Run) : IndexedPlace :=
  match ix.place with
  | none => ⟨i::leaf.toList,ix.run,load⟩
  | some inner =>
    ⟨i::inner.roots,inner.index,fun v e s after k =>
      inner.load v e s (i::after) fun u j => load j e u after k⟩

def access (o i : Nat) (seq : Sequence) (staged : Bool) (index : Option Term)
    (leaf : Option Nat := none) : Term :=
  let load : List Value → Run := fun vs e s after k =>
    match s.lookup i with
    | none => .outside
    | some a =>
      let root := if staged || seq == .text then none else some i
      withBuffer o i a seq fun _ =>
        perform o (if index.isSome then .read seq else .length seq) (a::vs) s
          (fun w => lastUse e w i after k) root
  match index with
  | none => {uses := [i],run := load []}
  | some ix =>
    -- str.byte consumes its argument immediately.
    let pending := if seq == .text then none else some (indexed i ix leaf (fun v => load [v]))
    ⟨i::ix.uses,fun e s after k =>
      ix.run e s (i::after) fun u v => load [v] e u after k,false,ix.writes,pending⟩

-- Index and computed operands are evaluated before BufSet borrows the
-- destination. A place operand is loaded when the intrinsic consumes it.
def mutate (o i : Nat) (op : Op) (args : List Term) (place : Option Term := none) : Term :=
  let pending := place.toList
  ⟨i::(args ++ pending).flatMap Term.uses,fun e s after k =>
    match s.lookup i with
    | none => .outside
    | some a =>
      arguments e (i::pending.flatMap Term.uses ++ after) (fun u vs =>
        prepare e (i::after) (fun ready loads =>
          let use := fun _ : Unit =>
            arguments e (i::after) (fun w tail =>
              if w.lookup i = some a then
                perform o op (a::vs ++ tail) w (fun z v => lastUse e (put z i v) i after k (.word 0)) (some i)
              else .outside) loads ready
          match op with
          | .write seq => withBuffer (o+1) i a seq use
          | _ => use ()) pending u) args s,false,i::(args ++ pending).flatMap Term.writes,none⟩

def whileLoop (o : Nat) (c body : Term) : Term :=
  ⟨c.uses ++ body.uses,fun e s after k =>
    let fresh := s.map fun (i,_) => (i,Value.input i)
    let keep := c.uses ++ body.uses ++ after
    .loop o s fun _ =>
      c.run e fresh keep fun u v =>
        .test v (fun _ => body.run e u keep fun w _ => .again o w)
           (fun _ => release e u after fun w => k w (.word 0)),false,c.writes ++ body.writes,none⟩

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
            payload o decl row.tag v (fun r => row.body.run e r after k) row.slots.zipIdx w,
    false,(a::fallback::arms.map Arm.body).flatMap Term.writes,none⟩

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
