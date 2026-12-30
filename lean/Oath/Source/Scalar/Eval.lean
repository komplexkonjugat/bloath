import Oath.Source.Scalar.Values
import Oath.Source.Package

namespace Oath.Source.Scalar
set_option backward.match.sparseCases false

-- The slot numbers come from lexical resolution. A write to a shadowing
-- binding cannot change the value of the outer binding.
inductive Expression where
  | literal (ty : TypeOf) (bits : Nat)
  | localAt (slot : Nat)
  | unary (op : Op) (e : Expression)
  | binary (op : Op) (left right : Expression)
  | lazyBool (disjunction : Bool) (left right : Expression)
  | branch (cond yes no : Expression)
  | write (slot : Nat) (rhs : Expression)
  | seq (first second : Expression)
  | check (kind : Nat) (cond : Expression)
  | ret (result : Expression)
  deriving DecidableEq

def unit : Expression := .literal .unit 0

-- Keep an upper bound on the expanded size of a shared operand. For
-- example, repeatedly squaring a local must not force exponential work
-- during structural comparison.
structure Operand where
  value : Value
  size : Nat := 1

abbrev Locals := Nat → Option Operand
abbrev Continue := Locals → Operand → Tree

def bind (s : Locals) (i : Nat) (a : Operand) : Locals :=
  fun j => if i = j then some a else s j

def perform (op : Op) (a b : Operand) (s : Locals) (k : Continue) : Tree :=
  let cost := a.size + b.size + 1
  if cost ≤ 4096 then
    .perform op a.value b.value fun _ => k s ⟨.app op a.value b.value,cost⟩
  else .outside

def test (c : Operand) (yes no : Unit → Tree) : Tree :=
  match c.value with
  | .lit .boolean n => if n % 2 = 1 then yes () else no ()
  | v => .branch v yes no

def boolean (b : Bool) : Operand := {value := .lit .boolean b.toNat}

def short (either : Bool) (c : Operand) (rhs : Unit → Tree) (skip : Unit → Tree) : Tree :=
  if either then test c skip rhs else test c rhs skip

theorem short_circuit (right skip : Unit → Tree) :
    short false (boolean false) right skip = skip () ∧
    short true (boolean true) right skip = skip () ∧
    short false (boolean true) right skip = right () ∧
    short true (boolean false) right skip = right () := ⟨rfl,rfl,rfl,rfl⟩

-- Evaluate the left operand in the incoming store, then the right in
-- the store it produced. The return continuation leaves all enclosing
-- blocks and still runs postconditions. A fault runs neither continuation.
def Expression.exec (exit : Continue) : Expression → Locals → Continue → Tree
  | .literal t n,s,k => k s {value := .lit t n}
  | .localAt i,s,k => match s i with
    | none => .outside
    | some a => k s a
  | .unary op e,s,k => e.exec exit s fun u a => perform op a a u k
  | .binary op l r,s,k =>
    l.exec exit s fun u a => r.exec exit u fun v b => perform op a b v k
  | .lazyBool either l r,s,k =>
    l.exec exit s fun u c =>
      short either c (fun _ => r.exec exit u fun v d =>
        test d (fun _ => k v (boolean true)) (fun _ => k v (boolean false)))
        (fun _ => k u (boolean either))
  | .branch c y n,s,k =>
    c.exec exit s fun u a => test a (fun _ => y.exec exit u k) (fun _ => n.exec exit u k)
  | .write i e,s,k =>
    e.exec exit s fun u a => k (bind u i a) {value := .lit .unit 0}
  | .seq l r,s,k => l.exec exit s fun u _ => r.exec exit u k
  | .check kind c,s,k =>
    c.exec exit s fun u a => test a (fun _ => k u {value := .lit .unit 0}) (fun _ => .fail kind)
  | .ret e,s,_ => e.exec exit s exit

structure Parameter where
  ty : TypeOf
  moved : Bool
  deriving DecidableEq

structure Function where
  params : List Parameter
  result : TypeOf
  pre : List Expression
  body : Expression
  post : List (Option Nat × Expression)
  deriving DecidableEq

def Function.tree (f : Function) : Tree :=
  let initial : Locals := fun i =>
    (byIndex f.params i).map fun p => {value := .arg p.ty i}
  let finish : Continue := fun s r =>
    let checks := f.post.foldr (fun (slot,cond) rest u =>
      let v := match slot with | none => u | some i => bind u i r
      (Expression.check 5 cond).exec (fun _ _ => .outside) v fun _ _ => rest u)
      (fun _ => Tree.ret r.value)
    checks s
  let start := f.pre.foldr (fun e next => Expression.seq (.check 4 e) next) f.body
  start.exec finish initial finish

def Function.eval (f : Function) (mode : BIR.Mode) (x : Inputs) := f.tree.eval mode x

theorem admission :
    fault .contract 4 = .denied ∧ fault .frozen 4 = .trap 4 ∧
    ∀ mode, fault mode 5 = .trap 5 ∧ fault mode 8 = .trap 8 :=
  ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end Oath.Source.Scalar
