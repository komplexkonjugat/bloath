import Oath.Source.Closure
import Oath.Source.Scalar.Eval

/- Reassociate resolved loads, stores and postorder type events with the
   original expressions. Never use a BIR row to infer a source type. -/
namespace Oath.Source.Scalar
open Oath.BIR.Generic (Integer)
set_option backward.match.sparseCases false

private def scalar : Form → Option TypeOf
  | .unit => some .unit
  | .boolean => some .boolean
  | .int w s => some (.number ⟨w,s⟩)
  | _ => none

private def wrapping (k : Bytes) : Option (Bytes × Pure) := do
  if k == bytes "wrapping_add" then return (bytes "+",.wrapAdd)
  if k == bytes "wrapping_sub" then return (bytes "-",.wrapSub)
  if k == bytes "wrapping_mul" then return (bytes "*",.wrapMul)
  none

-- These three intrinsic methods have precisely the integer operand
-- constraints of +, - and *. Use those constraints for typing only.
-- Revisit the original methods below, requiring integer receivers and
-- retaining their distinct wrapping semantics.
private def constraints : Nat → Expr → Option Expr
  | 0,_ => none
  | n+1,e => do
    let sub := constraints n
    match e with
    | .name _ | .literal _ | .tuple [] => return e
    | .unary op a => return .unary op (← sub a)
    | .binary op a b => return .binary op (← sub a) (← sub b)
    | .method a k [] [(.view,none,b)] =>
      let (op,_) ← wrapping k
      if let .literal v := a then guard (literalForm v none).isSome
      return .binary op (← sub a) (← sub b)
    | .method a k [] [] => return .method (← sub a) k [] []
    | .block es => return .block (← es.mapM sub)
    | .binding p t a false none => return .binding p t (← sub a) false none
    | .assign op (.name k) v => return .assign op (.name k) (← sub v)
    | .branch c y z => return .branch (← sub c) (← sub y) (← z.mapM sub)
    | .check c => return .check (← sub c)
    | .ret a => return .ret (← a.mapM sub)
    | _ => none

private def constrained (f : Source.Function) : Option Source.Function := do
  let sub := constraints maxDepth
  let cs ← f.contracts.mapM fun
    | .requires c => return Contract.requires (← sub c)
    | .ensures k c => return Contract.ensures k (← sub c)
  return {f with contracts := cs,body := ← sub f.body}

private abbrev Read := StateT (List Step) Option

private def pop : Read Step := do
  let a::xs ← get | failure
  set xs
  return a

private def binding (k : Bytes) : Read Nat := do
  let .bind x ← pop | failure
  guard (x.name == spelling k)
  return x.slot

private def literal (raw : Bytes) (t : TypeOf) : Read Expression := do
  match t with
  | .unit => failure
  | .boolean =>
    guard (isOp raw ["true","false"])
    return .literal t (raw == bytes "true").toNat
  | .number w =>
    let f := Form.int w.bits w.signed
    guard (literalForm raw (some f) == some f)
    let n := magnitude raw
    return .literal t (if raw.head? == some 45 then w.encode (-(n : Int)) else n)

private def binaryOp (op : Bytes) (t : Integer) : Option Op := do
  for (name,k) in [("+",BIR.Generic.Arithmetic.add),("-",.sub),("*",.mul),("/",.div),
      ("%",.rem),("<<",.shl),(">>",.shr)] do
    if op == bytes name then return .checked t k
  for (name,k) in [("&",Pure.land),("|",.lor),("^",.xor),("==",.eq),("!=",.ne),
      ("<",.lt),("<=",.le),(">",.gt),(">=",.ge)] do
    if op == bytes name then return .binary t k
  none

private abbrev Typed := Expression × TypeOf

private def binary (op : Bytes) (l r : Typed) : Read Expression := do
  if isOp op ["||","&&"] then return .lazyBool (op == bytes "||") l.1 r.1
  let .number t := l.2 | failure
  let some k := binaryOp op t | failure
  if l.2 != r.2 then
    let .number u := r.2 | failure
    guard (isOp op ["<<",">>"] && !t.signed && !u.signed && u.bits < t.bits)
    return .binary k l.1 (.unary (.cast u t) r.1)
  return .binary k l.1 r.1

private def unsuffixed : Expr → Bool
  | .literal v => (literalForm v none).isNone
  | _ => false

private def typed (ts : Types) : Read TypeOf := do
  let .typed i ← pop | failure
  let some t := (byIndex ts i).bind (scalar ·.form) | failure
  return t

private def annotate (ts : Types) : Nat → Expr → Bool → Read Typed
  | 0,_,_ => failure
  | n+1,e,hint => do
    let sub := annotate ts n
    if let .literal v := e then
      let t ← typed ts
      return (← literal v t,t)
    let result ← inner sub e hint
    return (result,← typed ts)
where
  inner (sub : Expr → Bool → Read Typed) (e : Expr) (hint : Bool) : Read Expression := do
    match e with
    | .name k =>
      let .load x ← pop | failure
      guard (x.name == spelling k)
      return .localAt x.slot
    | .tuple [] => return unit
    | .unary op a =>
      if op == bytes "move" then
        let .take x ← pop | failure
        return .localAt x.slot
      let (v,t) ← sub a hint
      if op == bytes "-" then
        let .number w := t | failure
        return .unary (.checked w .neg) v
      guard (isOp op ["!","~"])
      return .unary (.complement t) v
    | .binary op a b =>
      -- An unsuffixed literal can receive its type from the RHS.
      -- This changes the elaboration order only.
      let h := hint && !isOp op ["<",">","<=",">=","==","!="]
      if !h && unsuffixed a then
        let right ← sub b false
        return ← binary op (← sub a true) right
      let left ← sub a h
      binary op left (← sub b (!isOp op ["<<",">>"] || unsuffixed b))
    | .method a k [] [] =>
      let (v,.number t) ← sub a false | failure
      guard ((bytes "to_").isPrefixOf k)
      let some (.int w signed) := primitive (k.drop 3) | failure
      return .unary (.cast t ⟨w,signed⟩) v
    | .method a k [] [(.view,none,b)] =>
      let some (_,op) := wrapping k | failure
      let (v,.number t) ← sub a hint | failure
      return .binary (.binary t op) v (← sub b true).1
    | .block es =>
      let some last := es.getLast? | return unit
      let init ← es.dropLast.mapM fun a => sub a false
      return init.foldr (fun p tail => .seq p.1 tail) (← sub last hint).1
    | .binding pat ty v false none =>
      let rhs ← sub v ty.isSome
      match pat with
      | .name k => return .write (← binding k) rhs.1
      | .wild => return .seq rhs.1 unit
      | _ => failure
    | .assign op a b =>
      let left ← sub a false
      let right ← sub b true
      let .store dst ← pop | failure
      let .localAt i := left.1 | failure
      guard (i == dst.slot)
      if op == bytes "=" then return .write i right.1
      return .write i (← binary op.dropLast left right)
    | .branch c y z =>
      let cond ← sub c true
      let yes ← sub y hint
      let no ← z.mapM fun a => sub a true
      return .branch cond.1 yes.1 ((no.map Prod.fst).getD unit)
    | .check c => return .check 8 (← sub c true).1
    | .ret v => return .ret ((← v.mapM fun a => sub a true).map Prod.fst |>.getD unit)
    | _ => failure

private def recover (ts : Types) (b : Body) (f : Source.Function) : Read Function := do
  let ps ← b.sig.inputs.zipIdx.mapM fun (p,i) => do
    guard (p.mode != .mut && (← binding p.name) == i)
    let some t := (byIndex ts p.ty).bind (scalar ·.form) | failure
    return Parameter.mk t (p.mode == .move)
  let some t := (byIndex ts b.sig.result).bind (scalar ·.form) | failure
  let sub := fun e => annotate ts maxDepth e true
  let mut pre := []
  let mut post := []
  for clause in f.contracts do
    match clause with
    | .requires c => pre := (← sub c).1 :: pre
    | .ensures k c =>
      let i ← k.mapM binding
      post := (i,(← sub c).1) :: post
  let (body,_) ← sub f.body
  return ⟨ps,t,pre.reverse,body,post.reverse⟩

def source (s : Selection) : Option Function := do
  let c ← s.index
  let d ← c.resolve (.root s.entry)
  let .function f := d.decl.item | none
  let shape ← constrained f
  let row := {d with decl := {d.decl with item := .function shape}}
  let db := {c with rows := c.rows.map fun a => if a.symbol = s.entry then row else a}
  let r ← resolveCatalog s.target s.entry db
  let [b] := r.program.bodies | none
  let events := b.steps.filter fun
    | .bind _ | .load _ | .take _ | .store _ | .typed _ => true
    | _ => false
  let (result,[]) ← recover r.program.types b f events | none
  return result

-- Share the scalar table and literal decoder with structured control.
def scalarType (ts : Types) (i : Idx) := (byIndex ts i).bind (scalar ·.form)
def operator := binaryOp
def wrapMethod := wrapping

def constantBits (raw : Bytes) (t : TypeOf) : Option Nat := do
  let (.literal _ n,[]) ← literal raw t [] | none
  return n

end Oath.Source.Scalar
