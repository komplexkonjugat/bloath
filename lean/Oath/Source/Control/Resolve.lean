import Oath.Source.Control.Terms
import Oath.Source.Scalar.Resolve

/- The consumer resolves only demanded functions. Use the existing
   bidirectional checker for the typing constraints, then consume its
   events against the original syntax. No linked information is available
   when constructing the source continuations or expression numbers. -/
namespace Oath.Source.Control
open Scalar (TypeOf Op)
set_option backward.match.sparseCases false

private def missingHint : Expr → Bool
  | .literal v => (literalForm v none).isNone
  | _ => false

-- A scalar loop jump closes the current flow just as a return does.
-- Use a well-typed dummy return only to discharge that typing constraint.
-- Jump scope, destination and semantics are recovered separately below.
private def jumpShape (ty : Option Ty) : Expr :=
  match ty with
  | none | some (.tuple []) => .ret none
  | some (.named [t] []) =>
    .ret (some (.literal (bytes (if t == bytes "bool" then "false" else "0"))))
  | _ => .ret none

private def shape (jump : Expr) : Nat → Bool → Expr → Option Expr
  | 0,_,_ => none
  | n+1,inside,e => do
    let sub := shape jump n inside
    match e with
    | .name _ | .literal _ | .tuple [] => return e
    | .unary op a => return .unary op (← sub a)
    | .binary op a b => return .binary op (← sub a) (← sub b)
    | .method a k [] [(.view,none,b)] =>
      guard (Scalar.wrapMethod k).isSome
      return .method (← sub a) k [] [(.view,none,← sub b)]
    | .method a k [] [] => return .method (← sub a) k [] []
    | .call head args =>
      return .call head (← args.mapM fun (m,l,a) => do
        guard (m == .view && l.isNone)
        return (m,l,← sub a))
    | .block es => return .block (← es.mapM sub)
    | .binding p t a false none => return .binding p t (← sub a) false none
    | .assign op (.name k) v => return .assign op (.name k) (← sub v)
    | .branch c y z => return .branch (← sub c) (← sub y) (← z.mapM sub)
    | .check c => return .check (← sub c)
    | .ret a => return .ret (← a.mapM sub)
    | .whileLoop c b => return .whileLoop (← shape jump n true c) (← shape jump n true b)
    | .next [] | .exit none => guard inside; return jump
    | .forLoop (.name k) ty .view (.range lo hi _) b none =>
      -- A pair of arms unifies the bounds before introducing the
      -- binder. Its type can come from either endpoint or the annotation.
      let a ← sub lo
      let z ← sub hi
      let flip := ty.isNone && missingHint lo
      let yes := Expr.literal (bytes "true")
      let both := Expr.branch yes (if flip then z else a) (some (if flip then a else z))
      return .block [.binding (.name k) ty both false none,.whileLoop yes (← shape jump n true b)]
    | _ => none

private def prepare (c : Catalog) (q : Query) : Option Located := do
  let d ← c.resolve q
  let .function f := d.decl.item | return d
  guard f.generics.isEmpty
  let g := shape (jumpShape f.result) maxDepth false
  let cs ← f.contracts.mapM fun
    | .requires cond => return Contract.requires (← g cond)
    | .ensures key cond => return Contract.ensures key (← g cond)
  let f := {f with contracts := cs,body := ← g f.body}
  return {d with decl := {d.decl with item := .function f}}

private abbrev Read := StateT (List Step) Option

private def pop : Read Step := do
  let h::rest ← get | failure
  set rest
  return h

private def bindName (k : Bytes) : Read Nat := do
  let .bind x ← pop | failure
  guard (x.name == spelling k)
  return x.slot

private def typed (ts : Types) : Read TypeOf := do
  let .typed i ← pop | failure
  let some t := Scalar.scalarType ts i | failure
  return t

-- Wire origins are per-definition preorder expression numbers. Keep the
-- size separate from the interpreter: elaboration may visit a literal
-- after its right operand even though evaluation always visits it first.
private structure Code where
  size : Nat
  atId : Nat → Term
  stops : Bool := false

private structure Typed extends Code where
  ty : TypeOf

private def combine (op : Bytes) (l r : Typed) : Read Code := do
  let size := 1 + l.size + r.size
  if isOp op ["||","&&"] then
    return ⟨size,fun o => lazyBool (op == bytes "||") (l.atId (o+1)) (r.atId (o+1+l.size)),false⟩
  let .number t := l.ty | failure
  let some k := Scalar.operator op t | failure
  if l.ty != r.ty then
    let .number u := r.ty | failure
    guard (isOp op ["<<",">>"] && !t.signed && !u.signed && u.bits < t.bits)
    return ⟨size,fun o => binary o k (l.atId (o+1)) (unary o (.cast u t) (r.atId (o+1+l.size))),false⟩
  return ⟨size,fun o => binary o k (l.atId (o+1)) (r.atId (o+1+l.size)),false⟩

private def trivialTerm : Code := ⟨1,fun _ => constant unit,false⟩

-- A let scopes over the remaining block. A sequence before a let
-- occupies a block node. A while body ends in a synthetic recur.
private def blockCode (forced : Bool) (items : List (Bool × Code)) : Code := Id.run do
  let mut group := false
  let mut n := 0
  let mut build := fun (_ : Nat) => constant unit
  for ((binding,a),j) in items.zipIdx do
    if binding then group := false
    else if !group && (forced || j+1 < items.length) then
      n := n+1
      group := true
    let start := n
    build := fun o => seq (build o) (a.atId (o+start))
    n := n+a.size
  if items.isEmpty || items.getLast?.any Prod.fst then n := n+1
  return ⟨n,fun o => scope (build o),items.getLast?.any (·.2.stops)⟩

private def recover (ts : Types) (arity : Nat) (jumpValue : Bool) :
    Nat → Expr → Bool → Bool → Read Typed
  | 0,_,_,_ => failure
  | n+1,e,hint,forced => do
    let sub := recover ts arity jumpValue n
    if let .literal raw := e then
      let t ← typed ts
      let some bits := Scalar.constantBits raw t | failure
      return ⟨⟨1,fun _ => constant (val t bits),false⟩,t⟩
    if let .call _ args := e then
      let vs ← args.mapM fun (_,_,a) => sub a true false
      let .call sig ← pop | failure
      let t ← typed ts
      let size := (vs.map (·.size)).sum + 1
      let call := fun o => Id.run do
        let mut i := o+1
        let mut terms := []
        for v in vs do
          terms := v.atId i :: terms
          i := i+v.size
        return invoke arity o sig.symbol t terms.reverse
      return ⟨⟨size,call,false⟩,t⟩
    let a ← inner sub e hint forced
    return ⟨a,← typed ts⟩
where
  inner (recov : Expr → Bool → Bool → Read Typed) (e : Expr) (hint forced : Bool) : Read Code := do
    let sub := fun a h => recov a h false
    match e with
    | .name k =>
      let .load x ← pop | failure
      guard (x.name == spelling k)
      return ⟨1,fun _ => read (.named x.slot),false⟩
    | .tuple [] => return trivialTerm
    | .unary op a =>
      if op == bytes "move" then
        let .take x ← pop | failure
        return ⟨2,fun _ => read (.named x.slot),false⟩
      let u ← sub a hint
      let k ← if op == bytes "-" then do
          let .number t := u.ty | failure
          pure (Op.checked t .neg)
        else do guard (isOp op ["~","!"]); pure (.complement u.ty)
      return ⟨u.size+1,fun o => unary o k (u.atId (o+1)),false⟩
    | .binary op a b =>
      let h := hint && !isOp op ["<",">","<=",">=","==","!="]
      if !h && missingHint a then
        let right ← sub b false
        return ← combine op (← sub a true) right
      let left ← sub a h
      combine op left (← sub b (!isOp op ["<<",">>"] || missingHint b))
    | .method a k [] [] =>
      let u ← sub a false
      let .number t := u.ty | failure
      guard ((bytes "to_").isPrefixOf k)
      let some (.int w signed) := primitive (k.drop 3) | failure
      return ⟨u.size+1,fun o => unary o (.cast t ⟨w,signed⟩) (u.atId (o+1)),false⟩
    | .method a k [] [(.view,none,b)] =>
      let some op := Scalar.wrapMethod k | failure
      let u ← sub a false
      let .number t := u.ty | failure
      let v ← sub b true
      return ⟨1+u.size+v.size,fun o => binary o (.binary t op) (u.atId (o+1)) (v.atId (o+1+u.size)),false⟩
    | .block es =>
      let vs ← es.zipIdx.mapM fun (a,j) => do
        let v ← sub a (hint && j+1 == es.length)
        return (a matches .binding ..,v.toCode)
      return blockCode forced vs
    | .binding p ty a false none =>
      let u ← sub a ty.isSome
      match p with
      | .name k =>
        let i ← bindName k
        return ⟨u.size+1,fun o => write (.named i) (u.atId (o+1)),false⟩
      | .wild => return ⟨u.size+1,fun o => seq (u.atId (o+1)) (constant unit),false⟩
      | _ => failure
    | .assign op a b =>
      let left ← sub a false
      let rhs ← sub b true
      let .store dst ← pop | failure
      let v ← if op == bytes "=" then pure rhs.toCode else combine op.dropLast left rhs
      return ⟨2+v.size,fun o => write (.named dst.slot) (v.atId (o+2)),false⟩
    | .branch c y z =>
      let cond ← sub c true
      let yes ← sub y hint
      let no ← match z with
        | some a => do pure (← sub a (!yes.stops || hint)).toCode
        | none => pure trivialTerm
      return ⟨1+cond.size+yes.size+no.size,fun o => branch (cond.atId (o+1))
        (yes.atId (o+1+cond.size)) (no.atId (o+1+cond.size+yes.size)),yes.stops && no.stops⟩
    | .check c =>
      let v ← sub c true
      return ⟨v.size+1,fun o => checkClause o 8 (v.atId (o+1)),false⟩
    | .ret a =>
      let v ← match a with
        | none => pure trivialTerm
        | some b => do pure (← sub b true).toCode
      return ⟨v.size+1,fun o => returning (v.atId (o+1)),true⟩
    | .next [] | .exit none =>
      if jumpValue then let _ ← typed ts
      let brk := e matches .exit _
      return ⟨if brk then 2 else 1,fun _ exits s _ =>
        if brk then exits.leave s else exits.repeatLoop s,true⟩
    | .whileLoop c body =>
      let v ← sub c true
      let b ← recov body true true
      return ⟨5+v.size+b.size,fun o => whileLoop arity o (v.atId (o+2)) (b.atId (o+2+v.size)),false⟩
    | .forLoop (.name k) ty .view (.range lo hi inc) body none =>
      let _ ← typed ts
      let flip := ty.isNone && missingHint lo
      let a ← sub (if flip then hi else lo) ty.isSome
      let b ← sub (if flip then lo else hi) true
      let .number t ← typed ts | failure
      let slot ← bindName k
      let _ ← typed ts
      let _ ← typed ts
      let v ← sub body true
      let _ ← typed ts
      let (l,r) := if flip then (b,a) else (a,b)
      let pos := 1+l.size+inc.toNat
      return ⟨pos+r.size+v.size,fun o => rangeLoop arity o slot t inc
        (l.atId (o+1)) (r.atId (o+pos)) (v.atId (o+pos+r.size)),false⟩
    | _ => failure

private def definition (ts : Types) (b : Body) (f : Source.Function) : Read Function := do
  let ps ← b.sig.inputs.zipIdx.mapM fun (p,i) => do
    guard (p.mode != .mut && (← bindName p.name) == i)
    let some t := Scalar.scalarType ts p.ty | failure
    return Scalar.Parameter.mk t (p.mode == .move)
  let some result := Scalar.scalarType ts b.sig.result | failure
  let sub := fun a => recover ts ps.length (result != .unit) maxDepth a true false
  let mut o := 0
  let mut pre := []
  let mut post := []
  for clause in f.orderedContracts do
    match clause with
    | .requires c =>
      let p ← sub c
      pre := checkClause o 4 (p.atId o)::pre
      o := o+p.size
    | .ensures k c =>
      let slot ← k.mapM bindName
      let p ← sub c
      post := (slot,checkClause o 5 (p.atId o))::post
      o := o+p.size
  let body ← sub f.body
  return function ps result pre.reverse (body.atId o) post.reverse

def source (s : Selection) : Option Program := do
  let c ← s.index
  let (some p,_) ← (demand s.target s.entry).run (prepare c) 65536 | none
  guard (p.valid s.target s.entry)
  p.bodies.mapM fun b => do
    let d ← c.resolve (.root b.sig.symbol)
    let .function f := d.decl.item | none
    let events := b.steps.filter fun
      | .bind _ | .load _ | .take _ | .store _ | .typed _ | .call _ => true
      | _ => false
    let (a,[]) ← definition p.types b f events | none
    return (b.sig.symbol,a)

end Oath.Source.Control
