import Oath.Source.Operators

namespace Oath.Source
set_option backward.match.sparseCases false

def useConstant (s : Scope) (path : Path) : Check Idx := do
  let j ← specialize (← ask (.use s.origin path)) []
  guard j.sig.constant
  schedule j
  emit (.call j.sig)
  return j.sig.result

-- Match type parameters in a *formal* against known arguments. Always
-- elaborate the entire signature afterwards, including repeated parameters,
-- nominal owners and array extents; this walk only fills holes.
private def collect (gs : List Bytes) : Nat → Subst → Ty → Idx → Check Subst
  | 0,_,_,_ => failure
  | n+1,env,ty,i => do
    let f ← form i
    let mut acc := env
    match ty,f with
    | .named [k] [],_ =>
      let key := spelling k
      if gs.contains key then
        if let some prev := env.lookup key then guard (prev == i)
        else acc := (key,i)::acc
    | .named _ [v],.vec t _ | .named _ [v],.buffer t | .slice v,.slice t
    | .array v _,.array t _ | .view v,.view t => return ← collect gs n env v t
    | .tuple vs,.tuple ts | .named _ vs,.record _ ts .. | .named _ vs,.enumeration _ ts .. =>
      for (v,t) in vs.zip ts do acc ← collect gs n acc v t
    | _,_ => pure ()
    return acc

private def actual (sub : Infer) (s : Scope) (access : Binder) (arg : Argument)
    (expected : Option Idx) : Check Idx := do
  let (mode,_,e) := arg
  if mode == .move then
    if let .name k := e then
      let ty ← takeLocal k
      guard (expected.all (· == ty))
      return ty
    guard ((rootName e).isNone)
  if access == .move then return ← owned sub e expected
  let i ← sub e expected
  if mode == .mut then store s e
  -- Keep the loan until the call, including through nested calls in
  -- later arguments. A shadowing binding gets a distinct slot.
  if let some k := rootName e then
    if let some x := readLocal (← get).locals k then
      modify fun c => {c with loans := (x.slot,mode == .mut)::c.loans}
  return i

private def arguments (ps : List Param) (args : List Argument) : Check Unit := do
  guard (args.length == ps.length)
  for (p,(m,label,_)) in ps.zip args do
    -- Blood collects labels in a single inferred options record.
    -- The positional reader cannot treat them as parameter names.
    guard label.isNone
    guard (m == p.access || (m == .view && p.access == .move))

def directCall (sub : Infer) (s : Scope) (path : Path) (written : List Ty)
    (args : List Argument) (expected : Option Idx) : Check Idx := do
  let d ← ask (.use s.origin path)
  let .function f := d.decl.item | failure
  arguments f.params args
  let before := (← get).loans
  let infer := written.isEmpty && !f.generics.isEmpty
  let mut values := []
  let mut types ← written.mapM s.typeOf
  if infer then
    let gs := f.generics.map (spelling ·.name)
    let mut env := []
    if let some out := expected then
      if let some t := f.result then env ← collect gs maxDepth env t out
    for (p,arg) in f.params.zip args do
      let hint := match p.ty with
        | .named [k] [] => env.lookup (spelling k)
        | _ => none
      let value ← actual sub s p.access arg hint
      values := value::values
      env ← collect gs maxDepth env p.ty value
    types ← gs.mapM fun k => need (env.lookup k)
  let j ← specialize d types
  -- All admitted exports are needs-free. Check the immediate caller,
  -- even for a scheduled callee: a plain helper inherits no root status.
  if j.scope.root matches .exported then
    guard (s.origin.package == d.origin.package)
    match s.root with
    | .exported => pure ()
    | .main => guard ((← get).jobs.head?.any fun entry => entry.sig.symbol.package == s.origin.package)
    | .ordinary => failure
  if infer then
    guard (values.reverse == j.sig.inputs.map Input.ty)
  else
    for (p,arg) in j.sig.inputs.zip args do
      let _ ← actual sub s p.mode arg (some p.ty)
  modify fun c => {c with loans := before}
  schedule j
  emit (.call j.sig)
  return j.sig.result

def armAt (s : Scope) (i : Idx) (p : Path) : Check Arm := do
  let .enumeration id _ arms _ ← form i | failure
  let key ← need p.getLast?
  if p.dropLast != [[]] then
    let d ← ask (.use s.origin (pathOf p.dropLast))
    guard (d.symbol = id)
  let (a,j) ← need (arms.zipIdx.find? fun (a,_) => a.name == spelling key)
  emit (.arm i j)
  return a

def positional (sub : Infer) (s : Scope) (i : Idx) (p : Path) (args : List Argument) :
    Check Idx := do
  let arm ← armAt s i p
  guard (arm.fields.length == args.length && (args.isEmpty || arm.positional))
  for (x,m) in (← plainArgs args).zip arm.fields do
    let _ ← owned sub x (some m.ty)
  return i

def upper (p : Path) : Bool := p.getLast?.any fun k => k.head?.any fun x => 65 ≤ x && x ≤ 90

def appliedHead : Expr → Option (Path × List Ty)
  | .applyTypes e args => do return (← staticPath e,args)
  | e => do return (← staticPath e,[])

def enumOwner (s : Scope) (e : Expr) (expected : Option Idx) : Check (Idx × Path) := do
  let (p,args) ← need (appliedHead e)
  if args.isEmpty then
    if let some i := expected then
      if (← form i) matches .enumeration .. then return (i,p)
  return (← s.typeOf (.named p args),p)

def methodCall (sub : Infer) (s : Scope) (base : Expr) (k : Bytes) (types : List Ty)
    (args : List Argument) (expected : Option Idx) : Check Idx := do
  if (← hasLocal base) || (appliedHead base).isNone then
    guard types.isEmpty
    return ← intrinsicMethod sub s base k args
  let (p,params) ← need (appliedHead base)
  let path := p ++ [spelling k]
  if p.head? == some (bytes "std") && p != [bytes "std",bytes "Vec"] then
    guard (types.isEmpty && params.isEmpty)
    return ← stdCall sub path args
  if p == [bytes "Vec"] || p == [bytes "std",bytes "Vec"] then
    guard (params.isEmpty || types.isEmpty)
    let ts ← (params ++ types).mapM s.typeOf
    let hint ← match ts with
      | [] => do
        if let some (.vec t _) ← asForm expected then pure (some t) else pure none
      | [i] => pure (some i)
      | _ => failure
    let xs ← plainArgs args
    if k == bytes "new" && xs.isEmpty then return ← vectorType (← need hint)
    let [n,x] := xs | failure
    guard (k == bytes "filled")
    let _ ← sub n (some (← indexType))
    return ← vectorType (← sub x hint)
  if upper p && upper [k] then
    guard types.isEmpty
    let (i,_) ← enumOwner s base expected
    return ← positional sub s i path args
  guard params.isEmpty
  directCall sub s path types args expected

def fieldList (s : Scope) (i : Idx) (p : Path) : Check (List Member) := do
  match ← form i with
  | .record id _ fs _ =>
    if !p.isEmpty then guard ((← ask (.use s.origin p)).symbol = id)
    guard (sameHome s id || fs.all (!·.hidden))
    return fs
  | .enumeration id .. =>
    let a ← armAt s i p
    guard (!a.positional && (sameHome s id || a.fields.all (!·.hidden)))
    return a.fields
  | _ => failure

def construct (sub : Infer) (s : Scope) (e : Expr) (fields : List (Bytes × Expr))
    (expected : Option Idx) : Check Idx := do
  let (i,path) ← match e with
    | .variant k => do pure (← need expected,if k.isEmpty then [] else [[],k])
    | .field base k => do
      let (p,_) ← need (appliedHead base)
      if upper p && upper [k] then
        let (i,_) ← enumOwner s base expected
        pure (i,p ++ [spelling k])
      else
        let p ← need (staticPath e)
        pure (← s.typeOf (.named p []),p)
    | _ => do
      let (p,gs) ← need (appliedHead e)
      pure (← s.typeOf (.named p gs),p)
  let fs ← fieldList s i path
  guard (fs.length == fields.length)
  for (k,v) in fields do
    let (m,j) ← need (fs.zipIdx.find? fun (m,_) => m.name == spelling k)
    let _ ← owned sub v (some m.ty)
    emit (.field i j)
  return i

end Oath.Source
