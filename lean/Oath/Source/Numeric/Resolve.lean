import Oath.Source.Numeric.Terms

/- Reassociate the original syntax with the source checker's typed
   events. Assign expression numbers in preorder as in Control. Reading
   the linked module is a later, separate operation. -/
namespace Oath.Source.Numeric
open BIR.Generic (FP)
set_option backward.match.sparseCases false

def typeAt (ts : Types) (i : Idx) : Option Ty := do
  if let some t := Scalar.scalarType ts i then return .word t
  match (← byIndex ts i).form with
  | .float bits => return .float (← FP.ofWidth bits)
  | .lanes bits n false => return .vector ⟨← FP.ofWidth bits,n⟩
  | .lanes 8 n true => return .mask n
  | .array elem n =>
    let .float bits := (← byIndex ts elem).form | none
    return .array ⟨← FP.ofWidth bits,n⟩
  | _ => none

private def digits (xs : Bytes) := xs.foldl (fun n d => n*10 + (d-48)) 0

-- Interpret the checked decimal token as an exact ratio. Round once
-- at the contextual width, including a signed zero and subnormals.
def floatBits (f : FP) (raw : Bytes) : Option Nat := do
  let ft := Form.float f.width
  guard (raw.length ≤ 1024 && literalForm raw (some ft) == some ft)
  let neg := raw.head? == some 45
  let xs := (if neg then raw.tail else raw).filter (· != 95)
  let body := xs.takeWhile (· != 102)
  let sig := body.takeWhile fun d => d != 101 && d != 69
  let exp := body.drop (sig.length+1)
  let e := digits (exp.filter decimal)
  guard (e ≤ 4096)
  let a := digits (sig.filter decimal)
  let n := sig.length - ((sig.takeWhile decimal).length+1)
  let pos := exp.head? != some 45
  let num := if pos then a * 10^e else a
  let den := if pos then 10^n else 10^(n+e)
  return f.round neg (num*f.scale) den

private def literal (t : Ty) (raw : Bytes) : Option Nat :=
  match t with
  | .word u => Scalar.constantBits raw u
  | .float f => floatBits f raw
  | _ => none

private def tag (op : Bytes) : Option Nat :=
  ([("+",16),("-",17),("*",18),("/",19),("==",21),("!=",22),
    ("<",23),("<=",24),(">",25),(">=",26)].find? (fun p => bytes p.1 == op)).map Prod.snd

private def method (name : Bytes) (src : Ty) : Option (Nat → Term → Term) := do
  if let .vector t := src then
    guard (name == bytes "reduce_add")
    return fun o => vector o t .reduce
  if let .float f := src then
    if name == bytes "to_bits" then return fun o => unary o (.bits f true)
    if let some (_,k) := [("sqrt",0),("abs",1),("floor",2),("ceil",3),("trunc",4)].find?
        (fun p => bytes p.1 == name) then
      return fun o => unary o (.math f k)
  guard ((bytes "to_").isPrefixOf name)
  match src,← primitive (name.drop 3) with
  | .float f,.float w =>
    let g ← FP.ofWidth w
    return fun o => unary o (.convert f g)
  | .float f,.int w s => return fun o => unary o (.toInt f ⟨w,s⟩)
  | .word (.number t),.float w =>
    let f ← FP.ofWidth w
    return fun o => unary o (.fromInt f t)
  | .word (.number t),.int w s => return fun o a => integer o (.cast t ⟨w,s⟩) a none
  | _,_ => none

private abbrev Read := StateT (List Step) Option

private def pop : Read Step := do
  let v::vs ← get | failure
  set vs
  return v

private def binding (name : Bytes) : Read Nat := do
  let .bind l ← pop | failure
  guard (l.name == spelling name)
  return l.slot

private def typed (ts : Types) : Read Ty := do
  let .typed i ← pop | failure
  let some t := typeAt ts i | failure
  return t

private structure Code where
  size : Nat
  atId : Nat → Term
  stops : Bool := false

private structure Typed extends Code where
  ty : Ty

private def trivialTerm : Code := ⟨1,fun _ => constant unit,false⟩

private def block (xs : List (Bool × Code)) : Code := Id.run do
  let mut group := false
  let mut size := 0
  let mut build := fun (_ : Nat) => constant unit
  for ((letBinding,v),j) in xs.zipIdx do
    if letBinding then group := false
    else if !group && j+1 < xs.length then
      size := size + 1
      group := true
    let pos := size
    build := fun o => seq (build o) (v.atId (o+pos))
    size := size + v.size
  if xs.isEmpty || xs.getLast?.any Prod.fst then size := size+1
  return ⟨size,build,xs.getLast?.any (·.2.stops)⟩

private def combine (op : Bytes) (a b : Typed) : Read Code := do
  guard (a.ty = b.ty)
  let build : Nat → Term → Term → Term ←
    if isOp op ["||","&&"] then pure (fun _ => lazyBool (op == bytes "||"))
    else match a.ty with
    | .word (.number t) => do
      let some k := Scalar.operator op t | failure
      pure (fun o l r => integer o k l (some r))
    | .float f => do
      let some k := tag op | failure
      pure (fun o => real o (.binary f k))
    | .vector t => do
      let some k := tag op | failure
      pure (fun o => pair o t k)
    | _ => failure
  return ⟨1+a.size+b.size,fun o => build o (a.atId (o+1)) (b.atId (o+1+a.size)),false⟩

private def staticCall (base : Expr) (name : Bytes) (dest : Ty) (vs : List Typed) : Read Code := do
  let some path := staticPath base | failure
  let n := 1 + (vs.map (·.size)).sum
  match dest,vs with
  | .float f,[v] =>
    guard (name == bytes "from_bits" && path == [bytes "std",bytes s!"f{f.width}"])
    return ⟨n,fun o => unary o (.bits f false) (v.atId (o+1)),false⟩
  | .vector t,args =>
    guard (path == [bytes "std",bytes "simd",bytes s!"f{t.format.width}x{t.count}"])
    match args with
    | [a] =>
      guard (isOp name ["splat","from_array"])
      let k := if name == bytes "splat" then Lane.splat else .fromArray
      return ⟨n,fun o => vector o t k (a.atId (o+1)),false⟩
    | [m,a,b] =>
      guard (name == bytes "select")
      return ⟨n,fun o => select o t (m.atId (o+1)) (a.atId (o+1+m.size))
        (b.atId (o+1+m.size+a.size)),false⟩
    | _ => failure
  | _,_ => failure

private def missingHint : Expr → Bool
  | .literal v => (literalForm v none).isNone
  | _ => false

private def annotate (ts : Types) : Nat → Expr → Bool → Read Typed
  | 0,_,_ => failure
  | n+1,e,hint => do
    let sub := annotate ts n
    if let .literal raw := e then
      let t ← typed ts
      let some v := literal t raw | failure
      return ⟨⟨1,fun _ => constant (.lit t v),false⟩,t⟩
    if let .array xs := e then
      let vs ← xs.zipIdx.mapM fun (a,i) => sub a (hint || i != 0)
      let .array t ← typed ts | failure
      guard (vs.length == t.count)
      let make := fun o => Id.run do
        let mut i := o+1
        let mut terms := []
        for v in vs do
          terms := v.atId i :: terms
          i := i+v.size
        return array o t terms.reverse
      return ⟨⟨1+(vs.map (·.size)).sum,make,false⟩,.array t⟩
    if let .method base k [] (arg::args) := e then
      let vs ← (arg::args).mapM fun (mode,label,a) => do
        guard (mode == .view && label.isNone)
        sub a true
      let dest ← typed ts
      return ⟨← staticCall base k dest vs,dest⟩
    let c ← inner sub e hint
    return ⟨c,← typed ts⟩
where
  inner (sub : Expr → Bool → Read Typed) (e : Expr) (hint : Bool) : Read Code := do
    match e with
    | .name k =>
      let .load x ← pop | failure
      guard (x.name == spelling k)
      return ⟨1,fun _ => read x.slot,false⟩
    | .tuple [] => return trivialTerm
    | .unary op a =>
      if op == bytes "move" then
        let .take x ← pop | failure
        return ⟨2,fun _ => read x.slot,false⟩
      let u ← sub a hint
      if let .float f := u.ty then
        guard (op == bytes "-")
        return ⟨1+u.size,fun o => unary o (.neg f) (u.atId (o+1)),false⟩
      let .word t := u.ty | failure
      let k ← if op == bytes "-" then do
          let .number j := t | failure
          pure (Scalar.Op.checked j .neg)
        else do guard (isOp op ["!","~"]); pure (.complement t)
      return ⟨1+u.size,fun o => integer o k (u.atId (o+1)) none,false⟩
    | .binary op a b =>
      let h := hint && !isOp op ["<",">","<=",">=","==","!="]
      if !h && missingHint a then
        let r ← sub b false
        return ← combine op (← sub a true) r
      let l ← sub a h
      combine op l (← sub b (!isOp op ["<<",">>"] || missingHint b))
    | .method a k [] [] =>
      let v ← sub a false
      let some build := method k v.ty | failure
      return ⟨1+v.size,fun o => build o (v.atId (o+1)),false⟩
    | .block xs =>
      return block (← xs.zipIdx.mapM fun (a,i) => do
        let v ← sub a (hint && i+1 == xs.length)
        return (a matches .binding ..,v.toCode))
    | .binding p ty a false none =>
      let v ← sub a ty.isSome
      match p with
      | .name k =>
        let i ← binding k
        return ⟨1+v.size,fun o => write i (v.atId (o+1)),false⟩
      | .wild => return ⟨1+v.size,fun o => seq (v.atId (o+1)) (constant unit),false⟩
      | _ => failure
    | .assign op a b =>
      let l ← sub a false
      let r ← sub b true
      let .store dst ← pop | failure
      let v ← if op == bytes "=" then pure r.toCode else combine op.dropLast l r
      return ⟨2+v.size,fun o => write dst.slot (v.atId (o+2)),false⟩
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
      return ⟨1+v.size,fun o => clause o 8 (v.atId (o+1)),false⟩
    | .ret a =>
      let v ← match a with
        | none => pure trivialTerm
        | some b => do pure (← sub b true).toCode
      return ⟨1+v.size,fun o => returning (v.atId (o+1)),true⟩
    | _ => failure

private def recover (ts : Types) (b : Body) (f : Source.Function) : Read Function := do
  let ps ← b.sig.inputs.zipIdx.mapM fun (p,i) => do
    guard (p.mode != .mut && (← binding p.name) == i)
    let some t := typeAt ts p.ty | failure
    return Parameter.mk t (p.mode == .move)
  let some result := typeAt ts b.sig.result | failure
  let sub := fun a => annotate ts maxDepth a true
  let mut o := 0
  let mut pre := []
  let mut post := []
  for c in f.contracts do
    match c with
    | .requires cond =>
      let p ← sub cond
      pre := clause o 4 (p.atId o)::pre
      o := o+p.size
    | .ensures k cond =>
      let i ← k.mapM binding
      let p ← sub cond
      post := (i,clause o 5 (p.atId o))::post
      o := o+p.size
  let body ← sub f.body
  return function ps result pre.reverse (body.atId o) post.reverse

def source (s : Selection) : Option Function := do
  let r ← resolve s
  let [b] := r.program.bodies | none
  let c ← s.index
  let d ← c.resolve (.root s.entry)
  let .function f := d.decl.item | none
  guard (b.calls.isEmpty && f.generics.isEmpty)
  let events := b.steps.filter fun
    | .bind _ | .load _ | .take _ | .store _ | .typed _ => true
    | _ => false
  let (result,[]) ← recover r.program.types b f events | none
  return result

end Oath.Source.Numeric
