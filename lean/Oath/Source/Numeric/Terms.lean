import Oath.Source.Numeric.Semantics

namespace Oath.Source.Numeric
open BIR.Generic (Simd)
set_option backward.match.sparseCases false

abbrev Locals := Nat → Option Value
abbrev Cont := Locals → Value → Tree
abbrev Term := Cont → Locals → Cont → Tree

def unit : Value := .lit (.word .unit) 0
def constant (v : Value) : Term := fun _ s k => k s v
def bind (s : Locals) (i : Nat) (v : Value) : Locals := fun j => if i = j then some v else s j
def read (i : Nat) : Term := fun _ s k =>
  match s i with | none => .outside | some v => k s v

def write (i : Nat) (a : Term) : Term := fun e s k =>
  a e s fun u v => k (bind u i v) unit

def seq (a b : Term) : Term := fun e s k => a e s fun u _ => b e u k
def returning (a : Term) : Term := fun e s _ => a e s e

def test (v : Value) (yes no : Unit → Tree) : Tree :=
  match v with
  | .lit (.word .boolean) n => if n = 1 then yes () else no ()
  | _ => .test v yes no

def branch (c yes no : Term) : Term := fun e s k =>
  c e s fun u v => test v (fun _ => yes e u k) (fun _ => no e u k)

def lazyBool (either : Bool) (a b : Term) : Term :=
  let bit := fun b : Bool => constant (.lit (.word .boolean) b.toNat)
  let rhs := branch b (bit true) (bit false)
  if either then branch a (bit true) rhs else branch a rhs (bit false)

def clause (o tag : Nat) (c : Term) : Term :=
  branch c (constant unit) (fun _ _ _ => .fail o tag)

-- A scalar operand is evaluated once, including when its value is
-- used to initialize every lane. Every argument precedes the operation.
def unary (o : Nat) (op : Real) (a : Term) : Term := fun e s k =>
  a e s fun u v => .real o op v v fun _ => k u (.result op.output o)

def real (o : Nat) (op : Real) (a b : Term) : Term := fun e s k =>
  a e s fun u v => b e u fun w z => .real o op v z fun _ => k w (.result op.output o)

def integer (o : Nat) (op : Scalar.Op) (a : Term) (b : Option Term) : Term := fun e s k =>
  a e s fun u v =>
    let finish := fun w z => Tree.int o op v z fun _ => k w (.result (.word op.output) o)
    match b with | some r => r e u finish | none => finish u v

def vector (o : Nat) (t : Simd) (op : Lane) (a : Term) : Term := fun e s k =>
  a e s fun u v => .lanes o t op v v v fun _ => k u (.result (op.output t) o)

def pair (o : Nat) (t : Simd) (tag : Nat) (a b : Term) : Term := fun e s k =>
  a e s fun u v => b e u fun w z =>
    .lanes o t (.binary tag) v z z fun _ => k w (.result ((Lane.binary tag).output t) o)

def select (o : Nat) (t : Simd) (a b c : Term) : Term := fun e s k =>
  a e s fun u mask => b e u fun v yes => c e v fun w no =>
    .lanes o t .select mask yes no fun _ => k w (.result (.vector t) o)

def items (e : Cont) (k : Locals → List Value → Tree) : List Term → Locals → Tree
  | [],s => k s []
  | a::rest,s => a e s fun u v => items e (fun w vs => k w (v::vs)) rest u

def array (o : Nat) (t : Simd) (es : List Term) : Term := fun e s k =>
  items e (fun u vs => .array o t vs fun _ => k u (.result (.array t) o)) es s

def function (params : List Parameter) (result : Ty) (pre : List Term) (body : Term)
    (post : List (Option Nat × Term)) : Function :=
  let start : Locals := fun i => (byIndex params i).map fun p => .arg p.ty i
  let finish : Cont := fun s v =>
    post.foldr (fun (slot,check) rest u =>
      let env := match slot with | none => u | some i => bind u i v
      check (fun _ _ => .outside) env fun _ _ => rest u) (fun _ => Tree.ret v) s
  ⟨params,result,(pre.foldr seq body) finish start finish⟩

end Oath.Source.Numeric
