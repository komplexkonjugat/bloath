import Oath.Source.Ownership

namespace Oath.Source
set_option backward.match.sparseCases false

abbrev Infer := Expr → Option Idx → Check Idx
abbrev Argument := Binder × Option Bytes × Expr

-- A scalar read copies. Ownership of an affine value must transfer at
-- a sink. Do not silently duplicate a borrow, or move a subplace out of
-- its containing record.
def sink (e : Expr) (ty : Idx) : Check Unit := do
  if (rootName e).isSome && affine (← get).types ty then
    let .name k := e | failure
    guard ((← takeLocal k) == ty)

def owned (sub : Infer) (e : Expr) (hint : Option Idx) : Check Idx := do
  let t ← sub e hint
  sink e t
  return t

def staticPath : Expr → Option Path
  | .name k => some [spelling k]
  | .field e k => do return (← staticPath e) ++ [spelling k]
  | _ => none

def hasLocal (e : Expr) : Check Bool := do
  let some root := rootName e | return false
  return (localAt (← get).locals root).isSome

def asForm (expected : Option Idx) : Check (Option Form) :=
  expected.mapM form

def isOp (op : Bytes) (names : List String) := names.any fun k => op == bytes k

private def digit (b : Nat) :=
  if decimal b then b-48 else if b ≥ 97 then b-87 else b-55

private def numeral (bs : Bytes) : Nat × Bytes := Id.run do
  let radix := match bs with
    | 48::x::_ => if x == 120 || x == 88 then 16 else if x == 98 || x == 66 then 2
                  else if x == 111 || x == 79 then 8 else 10
    | _ => 10
  let digits := if radix == 10 then bs else bs.drop 2
  let body := digits.takeWhile fun x => x == 95 || digit x < radix
  return (body.foldl (fun n x => if x == 95 then n else radix*n + digit x) 0,digits.drop body.length)

-- Context may choose the width of an unsuffixed literal. A suffix is
-- binding, even when the value fits in the expected representation.
def literalForm (raw : Bytes) (hint : Option Form) : Option Form := do
  if isOp raw ["true","false"] then return .boolean
  let neg := raw.head? == some 45
  let text := if neg then raw.tail else raw
  let [t] := (← lex text).tokens | none
  if t.kind == .string then
    guard (!neg && !raw.contains 36)
    return .text
  if t.kind == .float then
    if (bytes "f32").isSuffixOf text then return .float 32
    if (bytes "f64").isSuffixOf text then return .float 64
    let some (.float w) := hint | none
    return .float w
  guard (t.kind == .integer || t.kind == .signedMin)
  let (value,suffix) := numeral text
  let .int w signed ← if suffix.isEmpty then hint else primitive suffix | none
  let bound := 2 ^ (if signed then w-1 else w)
  guard (if neg then signed && value ≤ bound else value < bound)
  return .int w signed

def binaryType (op : Bytes) (a b : Idx) : Check Idx := do
  let f ← form a
  let g ← form b
  if isOp op ["<<",">>"] then
    let .int w signed := f | failure
    let .int v signedCount := g | failure
    guard (a == b || (!signed && !signedCount && v < w))
    return a
  guard (a == b)
  if isOp op ["||","&&"] then
    guard (f matches .boolean)
    return a
  if isOp op ["<",">","<=",">=","==","!="] then
    if let .lanes _ n false := f then return ← intern (.mask n)
    guard ((f matches .int .. | .float _) ||
      (isOp op ["==","!="] && (f matches .boolean | .text)))
    return ← intern .boolean
  if isOp op ["+","-","*","/"] then
    guard (f matches .int .. | .float _ | .lanes _ _ false)
  else
    guard (isOp op ["%","&","|","^"] && (f matches .int ..))
  return a

def binary (sub : Infer) (op : Bytes) (left right : Expr) (expected : Option Idx) : Check Idx := do
  let hint := if isOp op ["<",">","<=",">=","==","!="] then none else expected
  if let .literal v := left then
    if (literalForm v none).isNone && hint.isNone then
      let b ← sub right none
      return ← binaryType op (← sub left (some b)) b
  let a ← sub left hint
  let before ← flow
  -- Only shifts allow an independently typed, narrower unsigned count.
  -- Unsuffixed literals still get their width from the left operand.
  let needsHint := match right with
    | .literal v => (literalForm v none).isNone
    | _ => false
  let rhs := if isOp op ["<<",">>"] && !needsHint then none else some a
  let b ← withBorrow left a (sub right rhs)
  if isOp op ["||","&&"] then mergeFlow before (← flow)
  binaryType op a b

def unary (sub : Infer) (op : Bytes) (e : Expr) (expected : Option Idx) : Check Idx := do
  if op == bytes "move" then
    let .name k := e | failure
    return ← takeLocal k
  let a ← sub e expected
  let f ← form a
  guard ((op == bytes "!" && (f matches .boolean)) ||
         (op == bytes "~" && (f matches .int ..)) ||
         (op == bytes "-" && (f matches .int _ true | .float _)))
  return a

def indexType : Check Idx := intern (.int 64 false)

def seqElem (i : Idx) : Check Idx := do
  let f ← form i
  let f ← match f with | .view j => form j | _ => pure f
  match f with
  | .array t _ | .slice t | .vec t _ | .buffer t => return t
  | _ => failure

def fieldType (s : Scope) (base : Idx) (k : Bytes) : Check Idx := do
  let f ← form base
  if k == bytes "len" then
    if f matches .array .. | .slice _ | .text then return ← indexType
    if let .view i := f then
      guard ((← form i) matches .array .. | .slice _ | .text)
      return ← indexType
  let (j,ty) ← match f with
    | .tuple ts => do
      guard (!k.isEmpty && k.all decimal)
      let n := (numeral k).1
      pure (n,← need (byIndex ts n))
    | .record id _ fs _ => do
      let (m,i) ← need (fs.zipIdx.find? fun (m,_) => m.name == spelling k)
      guard (!m.hidden || s.origin.package == id.package)
      pure (i,m.ty)
    | .vec _ b => do guard (k == bytes "items"); pure (0,b)
    | _ => failure
  emit (.field base j)
  return ty

def plainArgs (args : List Argument) : Check (List Expr) :=
  args.mapM fun (mode,label,e) => do
    guard (mode == .view && label.isNone)
    return e

-- Blood 0.0.27 defines the floating SIMD methods only for these shapes.
private def floatShapes : List (Nat × Nat) := [(32,2),(32,4),(32,8),(64,2),(64,4)]

def intrinsicMethod (sub : Infer) (s : Scope) (base : Expr) (member : Bytes) (args : List Argument) :
    Check Idx := do
  let xs ← plainArgs args
  let ty ← sub base none
  let f ← form ty
  if xs.isEmpty then
    if (bytes "to_").isPrefixOf member && (f matches .int .. | .float _) then
      if member == bytes "to_bits" then
        let .float w := f | failure
        return ← intern (.int w false)
      let dest ← need (primitive (member.drop 3))
      guard ((dest matches .int .. | .float _) && dest != f)
      return ← intern dest
    if isOp member ["abs","sqrt","floor","ceil","trunc","round"] && (f matches .float _) then
      return ty
    if let .lanes bits count false := f then
      guard (member == bytes "reduce_add" && floatShapes.contains (bits,count))
      return ← intern (.float bits)
    if member == bytes "len" && (f matches .vec .. | .buffer _) then return ← indexType
    if member == bytes "pop" && (f matches .buffer _) then
      store s base
      return ← seqElem ty
  if let [v] := xs then
    if member == bytes "byte" && (f matches .text) then
      let _ ← withReceiver base (sub v (some (← indexType)))
      return ← intern (.int 8 false)
    if member == bytes "get" && (f matches .buffer _) then
      let _ ← withReceiver base (sub v (some (← indexType)))
      return ← seqElem ty
    if f matches .buffer _ | .vec .. then
      guard (isOp member ["push","truncate"])
      let arg ← if member == bytes "push" then seqElem ty else indexType
      let _ ← withReceiver base (sub v (some arg))
      store s base
      return ← intern .unit
  failure

def stdCall (sub : Infer) (p : Path) (args : List Argument) : Check Idx := do
  let xs ← plainArgs args
  if let [_,name,op] := p then
    let some (.float w) := primitive name | failure
    let [v] := xs | failure
    guard (op == bytes "from_bits")
    let _ ← sub v (some (← intern (.int w false)))
    return ← intern (.float w)
  let [_,simd,lane,op] := p | failure
  guard (simd == bytes "simd")
  let (w,n) ← need (floatShapes.find? fun (w,n) =>
    lane == bytes s!"f{w}x{n}")
  let elem ← intern (.float w)
  let t ← intern (.lanes w n false)
  match xs with
  | [x] =>
    guard (isOp op ["splat","from_array"])
    let goal ← if op == bytes "splat" then pure elem else intern (.array elem n)
    let _ ← sub x (some goal)
  | [c,x,y] =>
    guard (op == bytes "select")
    let _ ← sub c (some (← intern (.mask n)))
    let _ ← sub x (some t)
    let _ ← sub y (some t)
  | _ => failure
  return t

-- Reuse the exact radix and separator rules after literalForm has
-- checked the token, suffix and contextual type.
def magnitude (raw : Bytes) := (numeral (if raw.head? == some 45 then raw.tail else raw)).1

end Oath.Source
