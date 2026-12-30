import Oath.Source.Ownership
import Oath.Source.Scalar.Values
import Oath.BIR.Generic.Floats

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

private def digits (xs : Bytes) := xs.foldl (fun n d => n*10 + (d-48)) 0

-- Blood resolves an explicit f32 directly. An unsuffixed decimal is
-- first stored as binary64, even if checking will narrow it to binary32.
-- Only literal conversions reject infinity. Underflow retains its sign.
private def decimalLiteral (neg : Bool) (text : Bytes) (hint : Option Form) :
    Option (Form × Nat) := do
  guard (text.length + neg.toNat ≤ 1024)
  let direct := (bytes "f32").isSuffixOf text
  let .float w ← if direct then some (.float 32)
    else if (bytes "f64").isSuffixOf text then some (.float 64) else hint | none
  let dst ← BIR.Generic.FP.ofWidth w
  let src : BIR.Generic.FP := if direct then .f32 else .f64
  let body := (text.filter (· != 95)).takeWhile (· != 102)
  let sig := body.takeWhile fun d => d != 101 && d != 69
  let exp := body.drop (sig.length+1)
  let e := digits (exp.filter decimal)
  guard (e ≤ 4096)
  let a := digits (sig.filter decimal)
  let n := sig.length - ((sig.takeWhile decimal).length+1)
  let pos := exp.head? != some 45
  let num := if pos then a * 10^e else a
  let den := if pos then 10^n else 10^(n+e)
  let parsed := src.round neg (num*src.scale) den
  guard (src.mag parsed < src.infinity)
  let value := if src = dst then parsed else src.convert dst parsed
  guard (dst.mag value < dst.infinity)
  return (.float w,value)

-- Context may choose the width of an unsuffixed literal. A suffix is
-- binding, even when the value fits in the expected representation.
def checkedLiteral (raw : Bytes) (hint : Option Form) : Option (Form × Nat) := do
  if isOp raw ["true","false"] then return (.boolean,(raw == bytes "true").toNat)
  let neg := raw.head? == some 45
  let text := if neg then raw.tail else raw
  -- The lexer permits the extra signed magnitude only directly after '-'.
  let tokens := (← lex raw).tokens
  let [t] := if neg then tokens.tail else tokens | none
  guard (t.text == text)
  if t.kind == .string then
    guard (!neg && !raw.contains 36)
    return (.text,0)
  if t.kind == .float then return ← decimalLiteral neg text hint
  guard (t.kind == .integer || t.kind == .signedMin)
  let (value,suffix) := numeral text
  let .int w signed ← if suffix.isEmpty then hint else primitive suffix | none
  let bound := 2 ^ (if signed then w-1 else w)
  guard (if neg then signed && value ≤ bound else value < bound)
  return (.int w signed,if neg then (2^w-value) % 2^w else value)

def literalForm (raw : Bytes) (hint : Option Form) : Option Form :=
  (checkedLiteral raw hint).map Prod.fst

def Scalar.operator (op : Bytes) (t : BIR.Generic.Integer) : Option Scalar.Op := do
  for (name,k) in [("+",BIR.Generic.Arithmetic.add),("-",.sub),("*",.mul),("/",.div),
      ("%",.rem),("<<",.shl),(">>",.shr)] do
    if op == bytes name then return .checked t k
  for (name,k) in [("&",Scalar.Pure.land),("|",.lor),("^",.xor),("==",.eq),("!=",.ne),
      ("<",.lt),("<=",.le),(">",.gt),(">=",.ge)] do
    if op == bytes name then return .binary t k
  none

def Scalar.wrapMethod (k : Bytes) : Option Scalar.Pure := do
  if k == bytes "wrapping_add" then return .wrapAdd
  if k == bytes "wrapping_sub" then return .wrapSub
  if k == bytes "wrapping_mul" then return .wrapMul
  none

-- Blood counts this suffix walk against the same visit limit as the
-- fold. A narrower unsigned shift amount must be computed at its own
-- width (including bitwise complement) before zero-extension.
private structure CountType where
  width : Option Nat
  unary : Bool
  fuel : Nat

-- The checked divisor has the origin of its final value, even after
-- statements. Inside a literal expression Blood only peels blocks
-- containing a single expression. Peeling precedes the fold's visit count.
private def blockValue (tail : Bool) : Nat → Expr → Expr
  | n+1,e@(.block es) =>
    match es.getLast? with
    | some v => if tail || es.length == 1 then blockValue tail n v else e
    | none => e
  | _,e => e

private def countType : Nat → Nat → Expr → Option CountType
  | 0,_,_ | _,0,_ => none
  | depth+1,fuel+1,e => do
    match blockValue false maxDepth e with
    | .literal v =>
      let suffix := (numeral v).2
      if suffix.isEmpty then return ⟨none,false,fuel⟩
      let .int w false ← primitive suffix | none
      return ⟨some w,false,fuel⟩
    | .unary op a =>
      guard (op == bytes "~")
      return {← countType depth fuel a with unary := true}
    | .binary op a b =>
      let l ← countType depth fuel a
      let r ← countType depth l.fuel b
      let shift := isOp op ["<<",">>"]
      if let some x := l.width then
        guard (r.width.all fun y => y == x || (shift && y < x))
      else if shift && r.width.isSome then guard (!l.unary)
      return ⟨l.width <|> r.width,l.unary || r.unary,r.fuel⟩
    | _ => none

-- Only fold an already typed, closed integer literal expression. A local
-- (even one initialized to zero), call or trapping computation remains
-- dynamic. Use the same word operations as the source evaluator.
private def literalInteger (t : BIR.Generic.Integer) : Nat → Nat → Expr → Option (Nat × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,fuel+1,e => do
    match blockValue false maxDepth e with
    | .literal v =>
      let f := Form.int t.bits t.signed
      let (actual,n) ← checkedLiteral v (some f)
      guard (actual == f)
      return (n,fuel)
    | .unary op a =>
      let (v,left) ← literalInteger t depth fuel a
      if op == bytes "~" then return (t.modulus-1-v,left)
      guard (op == bytes "-" && t.signed)
      return (← (Scalar.arithmetic t .neg v v).toOption,left)
    | .binary op a b =>
      let k ← Scalar.operator op t
      let (rhs,fuel) ← if !t.signed && isOp op ["<<",">>"] then do
        let c ← countType depth fuel b
        let w := c.width.getD t.bits
        guard (w ≤ t.bits)
        pure ({t with bits := w},c.fuel)
      else pure (t,fuel)
      let (x,left) ← literalInteger t depth fuel a
      let (y,rest) ← literalInteger rhs depth left b
      return (← (k.run x y).toOption,rest)
    | _ => none

def binaryType (op : Bytes) (a b : Idx) (right : Expr) : Check Idx := do
  let f ← form a
  let g ← form b
  if isOp op ["<<",">>"] then
    let .int w signed := f | failure
    let .int v signedCount := g | failure
    guard (a == b || (!signed && !signedCount && v < w))
    return a
  guard (a == b)
  if let .int w signed := f then
    if isOp op ["/","%"] then
      let origin := blockValue true maxDepth right
      guard (!(literalInteger ⟨w,signed⟩ 17 128 origin).any (·.1 == 0))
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
      return ← binaryType op (← sub left (some b)) b right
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
  binaryType op a b right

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
    if member == bytes "len" && (f matches .vec .. | .buffer _ | .array ..) then return ← indexType
    if member == bytes "pop" && (f matches .buffer _) then
      store s base
      return ← seqElem ty
  if let [v] := xs then
    -- Keep the method node intact: a wrapping call in a divisor is
    -- dynamic even when both arguments are integer literals.
    if (Scalar.wrapMethod member).isSome then
      guard (f matches .int ..)
      let _ ← sub v (some ty)
      return ty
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

end Oath.Source
