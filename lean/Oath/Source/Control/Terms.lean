import Oath.Source.Control.Semantics

/- Compositional interpretation of typed source expressions. In particular
   a caller can have pending operands as well as locals. All such values
   survive the call, and only the return cell is filled on resumption. -/
namespace Oath.Source.Control
open Scalar (Operand Value TypeOf Op Parameter)
open BIR.Generic (Integer)
set_option backward.match.sparseCases false

abbrev Env := List (LocalKey × Operand)
abbrev Cont := Env → Operand → Flow
abbrev Jump := Env → Flow
structure Exits where
  ret : Cont
  leave : Jump := fun _ => .outside
  repeatLoop : Jump := fun _ => .outside

abbrev Term := Exits → Env → Cont → Flow

def setLocal (s : Env) (i : LocalKey) (v : Operand) : Env :=
  (i,v)::s.filter (·.1 != i)

def val (t : TypeOf) (n : Nat) : Operand := {value := .lit t n}
def unit : Operand := val .unit 0
def constant (v : Operand) : Term := fun _ s k => k s v
def read (i : LocalKey) : Term := fun _ s k =>
  match s.lookup i with | some v => k s v | none => .outside

def write (i : LocalKey) (a : Term) : Term := fun e s k =>
  a e s fun u v => k (setLocal u i v) unit

def seq (a b : Term) : Term := fun e s k => a e s fun u _ => b e u k

def scope (a : Term) : Term := fun e s k =>
  a e s fun u v => k (u.filter fun p => (s.lookup p.1).isSome) v

def perform (o : Nat) (op : Op) (a b : Operand) (s : Env) (k : Cont) : Flow :=
  let cost := a.size + b.size + 1
  if cost ≤ 4096 then
    .perform o op a.value b.value fun _ => k s ⟨.app op a.value b.value,cost⟩
  else .outside

def unary (o : Nat) (op : Op) (a : Term) : Term := fun e s k =>
  a e s fun u v => perform o op v v u k

def binary (o : Nat) (op : Op) (a b : Term) : Term := fun e s k =>
  a e s fun u v => b e u fun w z => perform o op v z w k

-- A short-circuit arm already determines the Boolean passed to its
-- continuation. Only a symbolic predicate needs another source step.
def test (v : Value) (yes no : Unit → Flow) : Flow :=
  match v with
  | .lit .boolean n => if n % 2 = 1 then yes () else no ()
  | _ => .test v yes no

def branch (c yes no : Term) : Term := fun e s k =>
  c e s fun u v => test v.value (fun _ => yes e u k) (fun _ => no e u k)

def lazyBool (either : Bool) (a b : Term) : Term :=
  let skip := constant (val .boolean either.toNat)
  let rhs := branch b (constant (val .boolean 1)) (constant (val .boolean 0))
  if either then branch a skip rhs else branch a rhs skip

def checkClause (o kind : Nat) (c : Term) : Term :=
  branch c (constant unit) (fun _ _ _ => .fail kind o)

def returning (a : Term) : Term := fun e s _ => a e s e.ret

-- Arguments are evaluated in source order. Suspension happens only
-- after the last argument has produced a value without faulting.
def arguments (e : Exits) (k : Env → List Value → Flow) : List Term → Env → Flow
  | [],s => k s []
  | a::rest,s => a e s fun u v => arguments e (fun w vs => k w (v.value::vs)) rest u

def invoke (arity o : Nat) (g : Symbol) (ty : TypeOf) (args : List Term) : Term := fun e s k =>
  arguments e (fun u vs => .call o g vs ty fun _ =>
    k u {value := .arg ty (resultCell arity o)}) args s

-- Use the same abstraction on entry and every continue. A local
-- declared in the body is never carried into the next iteration.
def carry (names : List (Nat × LocalKey)) (s : Env) : Option Transfer :=
  names.mapM fun (i,key) => do return (i,(← s.lookup key).value)

def iterate (arity label : Nat) (body : Jump → Jump → Term) : Term := fun e s k =>
  let names := s.zipIdx.map fun ((key,_),i) =>
    let d := label + i
    (arity + 2 * (d*d + i) + 1,key)
  let initial := s.zip names |>.map fun ((_,v),(i,_)) => (i,v.value)
  let fresh := s.zip names |>.map fun ((key,v),(i,_)) =>
    (key,Operand.mk (.arg v.value.ty i) 1)
  let again : Jump := fun u => match carry names u with
    | none => .outside
    | some vs => .again label vs
  let done : Jump := fun u => k (u.filter fun p => (s.lookup p.1).isSome) unit
  .loop label names initial fun _ => body again done e fresh (fun u _ => again u)

def whileLoop (arity label : Nat) (cond body : Term) : Term :=
  iterate arity label fun again done => fun e s k =>
    let inner := {e with leave := done,repeatLoop := again}
    cond inner s fun u c => test c.value (fun _ => body inner u k) (fun _ => done u)

-- The range bounds are evaluated once, outside the binding. Half-open
-- ranges compute the successor on entry to the body. Inclusive ranges
-- test for equality on continue, before incrementing at the upper limit.
def rangeLoop (arity o slot : Nat) (t : Integer) (inclusive : Bool) (lo hi body : Term) : Term :=
  let i := LocalKey.cursor o
  let z := LocalKey.limit o
  let add := binary o (.checked t .add) (read i) (constant (val (.number t) 1))
  let cmp := fun a => binary o (.binary t a) (read i) (read z)
  let loop := iterate arity o fun again done => fun e s _ =>
    let advance : Jump := fun u =>
      if inclusive then
        cmp .eq e u fun w last => .test last.value (fun _ => done w)
          (fun _ => add e w fun r next => again (setLocal r i next))
      else again u
    let run := fun u => body {e with leave := done,repeatLoop := advance} u fun w _ => advance w
    cmp (if inclusive then .le else .lt) e s fun u ok => .test ok.value (fun _ =>
      read i e u fun w a =>
        let env := setLocal w (.named slot) a
        if inclusive then run env else add e env fun r next => run (setLocal r i next))
      (fun _ => done u)
  scope (seq (write i lo) (seq (write z hi) loop))

def function (params : List Parameter) (result : TypeOf) (pre : List Term) (body : Term)
    (post : List (Option Nat × Term)) : Function :=
  let args := params.zipIdx.map fun (p,i) => (LocalKey.named i,Operand.mk (.arg p.ty i) 1)
  let finish : Cont := fun s v =>
    post.foldr (fun (slot,clause) rest u =>
      let env := match slot with | none => u | some i => setLocal u (.named i) v
      clause {ret := fun _ _ => .outside} env fun _ _ => rest u) (fun _ => Flow.ret v.value) s
  ⟨params,result,(pre.foldr seq body) {ret := finish} args finish,(post.filterMap Prod.fst).length⟩

end Oath.Source.Control
