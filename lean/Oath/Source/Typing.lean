import Oath.Source.Calls

/- Bidirectional typing. The type of a tail flows into both arms and
   through each block. Only a path that returned may omit the tail.
   The event stream records slots and resolved operands in traversal
   order; the original syntax remains available in the declaration. -/
namespace Oath.Source
set_option backward.match.sparseCases false

-- A match discharges one outer tag test per arm. Its payload must be
-- irrefutable. Only `let assert` permits tests at arbitrary depth.
private inductive PatternMode where
  | binding | asserted | arm | payload

private def bindPattern (s : Scope) (mode : PatternMode) : Nat → Pattern → Idx → Check Unit
  | 0,_,_ => failure
  | n+1,p,i => do
    let owner := mode matches .binding | .asserted
    let mayTest := mode matches .asserted | .arm
    let sub := bindPattern s (if owner then mode else .payload) n
    match p with
    | .wild => guard (!(← cell i).plan.drop)
    | .name k =>
      let copy := !affine (← get).types i
      -- A copied match payload can be moved but remains read-only.
      bindLocal k i owner (owner || copy)
    | .tuple ps =>
      let .tuple ts ← form i | failure
      guard (ps.length == ts.length)
      for (q,t) in ps.zip ts do sub q t
    | .record path fields rest =>
      if (← form i) matches .enumeration .. then guard mayTest
      let fs ← fieldList s i (pathOf path)
      guard (rest || fs.length == fields.length)
      if rest && owner then guard (!(← cell i).plan.drop)
      for (k,q) in fields do
        let m ← need (fs.find? fun m => m.name == spelling k)
        sub q m.ty
    | .variant path ps =>
      guard mayTest
      let a ← armAt s i path
      guard (ps.length == a.fields.length && (ps.isEmpty || a.positional))
      for (q,m) in ps.zip a.fields do sub q m.ty
    | _ => failure

private def introduce (s : Scope) (mode : PatternMode) (p : Pattern) (i : Idx) : Check Unit := do
  let before := (← get).locals.length
  bindPattern s mode maxDepth p i
  let xs := (← get).locals
  guard (Reader.distinct ((xs.take (xs.length-before)).map Local.name))

private def binding (sub : Infer) (s : Scope) (p : Pattern) (ty : Option Ty)
    (e : Expr) (asserted : Bool) : Check Idx := do
  let i ← owned sub e (← ty.mapM s.typeOf)
  if asserted then emit .assertion
  introduce s (if asserted then .asserted else .binding) p i
  intern .unit

private def boolean (sub : Infer) (e : Expr) : Check Unit := do
  let _ ← sub e (some (← intern .boolean))
  guard (!(← get).stopped)

private def branch (sub : Infer) (cond yes : Expr) (no : Option Expr)
    (hint : Option Idx) : Check Idx := do
  boolean sub cond
  let start ← flow
  emit .fork
  let i ← owned sub yes hint
  let left ← flow
  restore start
  emit .alternative
  let j ← match no with
    | some e => owned sub e (if left.stopped then hint else some i)
    | none => intern .unit
  let right ← flow
  guard (left.stopped || right.stopped || i == j)
  mergeFlow left right
  emit .join
  return if left.stopped then j else i

private def casesOf (sub : Infer) (s : Scope) (value : Expr)
    (arms : List (Pattern × Option Expr × Expr)) (hint : Option Idx) : Check Idx := do
  let i ← sub value none
  let .enumeration _ _ variants _ ← form i | failure
  let start ← flow
  let mut remaining := variants.map Arm.name
  let mut joined := {start with stopped := true}
  let mut out := hint
  emit .fork
  for (p,g,body) in arms do
    guard (!remaining.isEmpty && g.isNone)
    restore start
    emit .alternative
    match p with
    | .wild => remaining := []
    | .variant path _ | .record path .. =>
      let k := spelling (← need path.getLast?)
      guard (remaining.contains k)
      remaining := remaining.erase k
    | _ => failure
    -- Take the loan before a pattern can shadow the scrutinee's name.
    let ty ← withBorrow value i do
      introduce s .arm p i
      let result ← owned sub body out
      closeLocals start.locals.length
      pure result
    if !(← get).stopped then out := some ty
    joined ← need (joinFlow joined (← flow))
  guard remaining.isEmpty
  restore joined
  emit .join
  if joined.stopped then return ← intern .unit
  need out

private def loopBody (sub : Infer) (cond body : Expr) : Check Idx := do
  let start ← flow
  emit .loopHead
  boolean sub cond
  let test ← flow
  guard (test.locals = start.locals)
  let u ← intern .unit
  let _ ← sub body (some u)
  mergeFlow start (← flow)
  emit .backEdge
  return u

private def blockType (sub : Infer) (items : List Expr) (hint : Option Idx) : Check Idx := do
  let keep := (← get).locals.length
  for e in items.dropLast do
    let t ← sub e none
    guard ((← form t) matches .unit)
  let t ← match items.getLast? with
    | none => intern .unit
    | some e => owned sub e hint
  closeLocals keep
  return t

private def aggregate (sub : Infer) (items : List Expr) (repeatCount : Option Nat)
    (hint : Option Idx) : Check Idx := do
  let h ← asForm hint
  let mut elem := match h with
    | some (.array t _) | some (.vec t _) => some t
    | _ => none
  for e in items do elem := some (← owned sub e elem)
  let i ← need elem
  if h matches some (.vec ..) then
    guard repeatCount.isNone
    return ← vectorType i
  if repeatCount.isSome then guard (!affine (← get).types i)
  intern (.array i (repeatCount.getD items.length))

private def tupleType (sub : Infer) (items : List Expr) (hint : Option Idx) : Check Idx := do
  if items.isEmpty then return ← intern .unit
  let ts := match ← asForm hint with | some (.tuple ts) => ts | _ => []
  intern (.tuple (← items.zipIdx.mapM fun (e,j) => owned sub e (byIndex ts j)))

private def projection (sub : Infer) (s : Scope) (base : Expr) (k : Bytes)
    (hint : Option Idx) : Check Idx := do
  if !(← hasLocal base) then
    if let some (p,args) := appliedHead base then
      let path := p ++ [spelling k]
      if upper p && upper [k] then
        let (i,_) ← enumOwner s base hint
        return ← positional sub s i path []
      guard args.isEmpty
      return ← useConstant s path
  fieldType s (← sub base none) k

private def assign (sub : Infer) (s : Scope) (op : Bytes) (place e : Expr) : Check Idx := do
  let i ← sub place none
  guard (!(← cell i).plan.drop)
  let j ← owned sub e (some i)
  if op != bytes "=" then guard ((← binaryType op.dropLast i j e) == i)
  store s place
  intern .unit

private def returnType (sub : Infer) (e : Option Expr) (ret : Idx) : Check Idx := do
  match e with
  | some value =>
    let _ ← owned sub value (some ret)
  | none => guard ((← form ret) matches .unit)
  leaveBody
  intern .unit

private def expression (sub : Infer) (s : Scope) (ret : Idx) (e : Expr) (hint : Option Idx) :
    Check Idx := do
  match e with
  | .name k =>
    if ← hasLocal e then load k else useConstant s [spelling k]
  | .literal v => intern (← need (literalForm v (← asForm hint)))
  | .unary op x => unary sub op x hint
  | .binary op x y => binary sub op x y hint
  | .assign op x y => assign sub s op x y
  | .field x k => projection sub s x k hint
  | .index x j =>
    let i ← sub x none
    let _ ← withReceiver x (sub j (some (← indexType)))
    seqElem i
  | .slice x lo hi _ =>
    let .name k := x | failure
    let slot ← need (readLocal (← get).locals k)
    -- An arm borrow ends at the join, even if the slice was stored
    -- inside a record in an enclosing scope.
    guard slot.viewParam
    let i ← sub x none
    for j in lo.toList ++ hi.toList do
      let _ ← sub j (some (← indexType))
    intern (.slice (← seqElem i))
  | .call (.variant k) args => positional sub s (← need hint) [[],k] args
  | .call head args =>
    let (path,gs) ← need (appliedHead head)
    let xs := (← get).locals
    guard (path.head?.all fun k => (localAt xs k).isNone)
    directCall sub s path gs args hint
  | .method x k gs args => methodCall sub s x k gs args hint
  | .variant k => positional sub s (← need hint) [[],k] []
  | .construct head fields none => construct sub s head fields hint
  | .tuple xs => tupleType sub xs hint
  | .array xs => aggregate sub xs none hint
  | .repeat x n => aggregate sub [x] (some n) hint
  | .block xs => blockType sub xs hint
  | .binding p ty x asserted none => binding sub s p ty x asserted
  | .branch cond yes no => branch sub cond yes no hint
  | .whileLoop cond body => loopBody sub cond body
  | .cases x arms => casesOf sub s x arms hint
  | .ret x => returnType sub x ret
  | .check cond =>
    guard (!(← get).pureOnly)
    boolean sub cond
    emit .assertion
    intern .unit
  | _ => failure

def infer (s : Scope) (ret : Idx) : Nat → Infer
  | 0,_,_ => failure
  | n+1,e,hint => do
    spend
    guard (!(← get).stopped)
    let i ← expression (infer s ret n) s ret e hint
    if (← get).stopped then guard (e matches .ret _ | .branch .. | .cases .. | .block _)
    else guard (hint.all (· == i))
    emit (.typed i)
    return i

structure Body where
  sig : Signature
  slots : Nat
  steps : List Step
  deriving DecidableEq

-- Preserve the written syntax for source identity. The compiler allocates
-- expression numbers and result bindings in two stable passes.
def Function.orderedContracts (f : Function) : List Contract :=
  let (pre,post) := f.contracts.partition (fun c => c matches .requires _)
  pre ++ post

def elaborate (j : Job) : Check Body := do
  modify fun c => {c with locals := [],nextSlot := 0,steps := [],stopped := false,pureOnly := true}
  let sub := infer j.scope j.sig.result maxDepth
  match j.loc.decl.item with
  | .constant _ e =>
    let _ ← sub e (some j.sig.result)
  | .function f =>
    for p in j.sig.inputs do
      bindLocal p.name p.ty (p.mode != .view) (p.mode == .move) (viewParam := p.mode == .view)
    for clause in f.orderedContracts do
      let keep := (← get).locals.length
      match clause with
      | .requires cond => emit (.contract true); boolean sub cond
      | .ensures none _ => failure
      | .ensures (some k) cond =>
        emit (.contract false)
        bindLocal k j.sig.result false false
        boolean sub cond
      closeLocals keep
    modify fun c => {c with pureOnly := false}
    let _ ← sub f.body (some j.sig.result)
    if !(← get).stopped then leaveBody
  | _ => failure
  let c ← get
  return ⟨j.sig,c.nextSlot,c.steps.reverse⟩

end Oath.Source
