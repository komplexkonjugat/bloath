import Oath.Source.Parser

namespace Oath.Source.Reader
set_option backward.match.sparseCases false

/- A header stops before the body's `{`. Parentheses, arguments, and
   indices reset this flag. The other argument is the binding threshold.
   Thresholds 0, 1, 2 allow assignment, range, `??` respectively.
   Larger thresholds select the Blood Pratt levels below. -/
abbrev Sub := Bool → Nat → P Expr

def level (op : Token) : Nat :=
  if op.is "||" then 1 else if op.is "&&" then 2 else if op.is "is" then 3
  else if op.oneOf ["==","!="] then 4 else if op.oneOf ["<","<=",">",">="] then 5
  else if op.is "|" then 6 else if op.is "^" then 7 else if op.is "&" then 8
  else if op.oneOf ["<<",">>"] then 9 else if op.oneOf ["+","-"] then 10
  else if op.oneOf ["*","/","%"] then 11 else 0

private def compound (op : Token) (rest : List Token) :=
  level op ≥ 6 && rest.head?.any (fun t => t.is "=" && t.gap.isEmpty)

-- Blood's `prefix_expr_head_is_name`: keep `fail` and `try` as names
-- only where the following tokens rule out a prefix operand.
private def prefixIsName : List Token → Bool
  | [] => true
  | t::rest =>
    if t.line then true
    else if t.is "." then t.gap.isEmpty
    else if t.is "?" then t.gap.isEmpty && !rest.head?.any (fun u =>
      !u.line && [Kind.integer,.float,.signedMin].contains u.kind)
    else if t.oneOf ["-","|"] then compound t rest
    else if t.is "||" then !rest.head?.any (·.is "->")
    else level t != 0 || t.oneOf ["else","requires","ensures",",","]",")","}",";","=>","??","..","="]

private def newStatement (op : Token) (rest : List Token) :=
  op.line && rest.head?.any (fun t =>
    t.gap.isEmpty && (op.is "-" || (op.is "is" && t.is "(")))

-- A binary RHS must bind strictly tighter. `is` consumes a pattern
-- instead of a right operand and may itself be followed by another test.
private def infixes (sub : Sub) (ctors : Bool) (power : Nat) : Nat → Expr → P Expr
  | 0, _ => failure
  | n+1, left => do
    let op::rest ← get | return left
    let k := level op
    if k == 0 || k + 2 < power || compound op rest || newStatement op rest then return left
    set rest
    let e ← if k == 3 then do
        let p ← pattern ctors
        pure (Expr.test left p)
      else do
        let right ← sub ctors (k+3)
        pure (Expr.binary op.text left right)
    infixes sub ctors power n e

def inclusive : P Bool := do
  expect ".."
  if (← get).head?.any (fun t => t.is "=" && t.gap.isEmpty) then return ← eat "="
  return false

private def place : Expr → Bool
  | .name _ | .literal _ => true
  | .field e _ | .index e _ => place e
  | _ => false

private def operators (sub : Sub) (ctors : Bool) (power : Nat) (head : Expr) : P Expr := do
  let mut left ← infixes sub ctors power scanSteps head
  if power > 2 then return left
  if ← eat "??" then
    -- Coalescing associates right, below the entire operator chain.
    left := .binary (bytes "??") left (← sub ctors 2)
  if power > 1 then return left
  if !(← newline) && (← sees "..") then
    let inc ← inclusive
    let right ← sub ctors 2
    guard (!(← sees "..") || (← newline))
    return .range left right inc
  if power > 0 then return left
  let op::rest ← get | return left
  if op.is "=" then
    set rest
    return .assign op.text left (← sub ctors 0)
  if compound op rest then
    guard (place left)
    set rest.tail
    return .assign (op.text ++ [61]) left (← sub ctors 0)
  return left

def label : P (Option Bytes) := do
  if ← nextIs ":" then
    let k ← identifier
    expect ":"
    return some k
  return none

private def arguments (sub : Sub) : P (List (Binder × Option Bytes × Expr)) := do
  expect "("
  let args ← separated ")" (do
    let key ← label
    let mode ← if key.isSome then pure Binder.view else binder
    return (mode,key,← sub true 0))
  let named := args.dropWhile fun a => a.2.1.isNone
  guard (named.all (fun a => a.2.1.isSome) && distinct (named.filterMap (·.2.1)))
  return args

-- Look through an angle list without committing to it. An operand after
-- the closing angle leaves `a < b > c` to the relational operators.
private def typeArgs : P (List Ty) := do
  let op::rest ← get | return []
  if op.line || !op.is "<" then return []
  if let some (args,ts) := (nonempty ">" ty).run rest then
    if ts.isEmpty || ts.head?.any (fun t => t.line || t.oneOf ["(","{",".",")","]","}",",",";"]) then
      set ts
      return args
  return []

private def applied (base : Expr) (args : List Ty) :=
  if args.isEmpty then base else Expr.applyTypes base args

private def index (sub : Sub) (base : Expr) : P Expr := do
  expect "["
  let lo ← if ← sees ".." then pure none else some <$> sub true 2
  if ← sees ".." then
    let inc ← inclusive
    let hi ← if ← sees "]" then pure none else some <$> sub true 2
    guard (!inc || hi.isSome)
    expect "]"
    return .slice base lo hi inc
  let some i := lo | failure
  expect "]"
  return .index base i

def construct (sub : Sub) (head : Expr) : P Expr := do
  let (fields,update) ← recordBody (do
    let key ← identifier
    let value ← if ← eat ":" then sub true 0 else pure (Expr.name key)
    return (key,value)) (sub true 0)
  guard (distinct (fields.map Prod.fst))
  return .construct head fields update

private def suffixes (sub : Sub) (ctors : Bool) : Nat → Expr → P Expr
  | 0, _ => failure
  | n+1, e => do
    let t::rest ← get | return e
    if t.is "." then
      if t.line && rest.head?.any (fun u =>
          u.is "{" || u.text.head?.any (fun c => c ≥ 65 && c ≤ 90)) then return e
      set rest
      let k ← member
      let types ← typeArgs
      if !(← newline) && (← sees "(") then
        return ← suffixes sub ctors n (.method e k types (← arguments sub))
      return ← suffixes sub ctors n (applied (.field e k) types)
    if t.is "?" then
      set rest
      return ← suffixes sub ctors n (.propagate e)
    if t.line then return e
    if t.is "[" then return ← suffixes sub ctors n (← index sub e)
    if t.is "(" then
      if let .propagate _ := e then failure
      return ← suffixes sub ctors n (.call e (← arguments sub))
    if ctors && t.is "{" then
      match e with
      | .name _ | .field .. | .applyTypes .. | .variant _ =>
        return ← suffixes sub ctors n (← construct sub e)
      | _ => return e
    return e

private def array (sub : Sub) : P Expr := do
  expect "["
  if ← eat "]" then return .array []
  let first ← sub true 0
  if ← eat ";" then
    let n ← size
    guard (n > 0)
    expect "]"
    return .repeat first n
  sep "]"
  return .array (first :: (← separated "]" (sub true 0)))

private def binding (sub : Sub) : P Expr := do
  let asserted := (← sees "assert") && !(← nextIs "=") && !(← nextIs ":")
  if asserted then expect "assert"
  let p ← pattern true
  let ty ← annotation
  expect "="
  let value ← sub true 0
  let mut fallback := none
  if ← eat "else" then
    guard (!asserted && (← sees "{"))
    if let .name _ := p then failure
    let body ← sub true 14
    guard (body matches .block _)
    fallback := some body
  return .binding p ty value asserted fallback

-- Only a statement head can introduce a deferred action. A tight
-- line-leading minus after an unterminated statement must be the tail.
private def blockItems (sub : Sub) : Nat → Bool → List Expr → P Expr
  | 0, _, _ => failure
  | n+1, previous, acc => do
    if ← eat "}" then return .block acc.reverse
    let t::rest ← get | failure
    if t.oneOf ["defer","errdefer"] then
      guard (!rest.head?.any (fun u => !u.line && !u.oneOf ["=",".",":","}",";"]))
    let tightMinus := previous && t.is "-" && newStatement t rest
    let stmt ← if ← eat "let" then binding sub else sub true 0
    let semi ← eat ";"
    guard ((← sees "}") || (!tightMinus && (semi || (← newline))))
    let hasElse := stmt matches .binding _ _ _ _ (some _)
    blockItems sub n (!semi && !hasElse) (stmt::acc)

def blockRest (sub : Sub) := blockItems sub scanSteps false []

def block (sub : Sub) : P Expr := do
  expect "{"
  blockRest sub

private def ifExpr (sub : Sub) : Nat → P Expr
  | 0 => failure
  | n+1 => do
    expect "if"
    let cond ← sub false 0
    let yes ← block sub
    if ← eat "else" then
      let no ← if ← sees "if" then ifExpr sub n else block sub
      return .branch cond yes (some no)
    return .branch cond yes none

private def control (sub : Sub) (ctors : Bool) : P Expr := do
  if ← sees "if" then return ← ifExpr sub maxDepth
  if ← eat "while" then return .whileLoop (← sub false 0) (← block sub)
  if ← eat "for" then
    let p ← pattern true
    let ty ← annotation
    expect "in"
    let mode ← binder
    let mut src ← sub false 2
    if ← sees ".." then
      let inc ← inclusive
      src := .range src (← sub false 2) inc
    let body ← block sub
    let other ← if ← eat "else" then some <$> block sub else pure none
    return .forLoop p ty mode src body other
  if ← eat "loop" then
    let state ← if ← eat "(" then separated ")" (do
        let name ← identifier
        let ty ← annotation
        expect "="
        return (name,ty,← sub true 0))
      else pure []
    return .loop state (← block sub)
  if ← eat "match" then
    let value ← sub false 0
    expect "{"
    let arms ← nonempty "}" (do
      let p ← pattern true
      let cond ← if ← eat "if" then some <$> sub true 0 else pure none
      expect "=>"
      return (p,cond,← sub true 0))
    return .cases value arms
  if ← eat "assert" then return .check (← sub ctors 0)
  if ← eat "continue" then
    if ← eat "(" then return .next (← separated ")" (sub true 0))
    return .next []
  let t ← pop
  guard (t.oneOf ["break","return"])
  let empty := (← get).head?.any (fun a => a.line || a.oneOf ["}",";",",",")"])
  let value ← if empty then pure none else some <$> sub ctors 0
  return if t.is "break" then .exit value else .ret value

private def atom (sub : Sub) (ctors : Bool) : P Expr := do
  let t ← peek
  if t.oneOf ["if","for","loop","match","while","continue","return","break"] then
    return ← control sub ctors
  if t.is "assert" then
    if let _::u::rest ← get then
      let operand := isName u || literal u || u.oneOf ["self","Self","if","match","loop","!","-","~","(","["] ||
        (u.is "." && !u.line && !u.gap.isEmpty)
      if operand && !compound u rest then return ← control sub ctors
  if t.is "{" then return ← block sub
  if t.is "[" then return ← array sub
  if ← eat "(" then return ← tuple (sub true 0) Expr.tuple false
  if ← eat "." then
    if ← sees "{" then return ← construct sub (.variant [])
    return .variant (← member)
  if t.is "-" then
    let _ ← pop
    let num ← pop
    guard ([Kind.integer,.float,.signedMin].contains num.kind)
    return .literal (45::num.text)
  let _ ← pop
  if literal t then return .literal t.text
  guard (isName t || t.is "self" || (t.is "Self" && (← sees ".")))
  if t.oneOf ["fail","try"] then guard (prefixIsName (← get))
  guard (!(t.oneOf ["quote","provide","scope","fork","all","race","race_ok","with_timeout"] &&
    (← sees "{")))
  return applied (.name t.text) (← typeArgs)

private def operand (sub : Sub) (ctors : Bool) : P Expr := do
  let ops ← gather (do
    let t::rest ← get | failure
    return !t.oneOf ["!","~","-"] || (t.is "-" &&
      rest.head?.any (fun u => [Kind.integer,.float,.signedMin].contains u.kind))) pop scanSteps []
  let moved ← eat "move"
  let head ← atom sub ctors
  let strong ← suffixes sub ctors scanSteps head
  let arg := if moved then Expr.unary (bytes "move") strong else strong
  return ops.reverse.foldl (fun x op => Expr.unary op.text x) arg

def readExpr : Nat → Sub
  | 0, _, _ => failure
  | n+1, ctors, power => do
    let head ← operand (readExpr n) ctors
    operators (readExpr n) ctors power head

def expr := readExpr maxDepth

end Oath.Source.Reader
