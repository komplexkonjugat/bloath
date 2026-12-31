import Oath.Source.Syntax

/- Only the unconsumed suffix is mutable. A failed parse returns no
   state. Sequence length and nesting depth are independent limits. -/
namespace Oath.Source.Reader
set_option backward.match.sparseCases false

abbrev P := StateT (List Token) Option

def pop : P Token := do
  let t::ts ← get | failure
  set ts
  return t

def peek : P Token := do
  let t::_ ← get | failure
  return t

def sees (s : String) : P Bool := do return (← get).head?.any (·.is s)
def nextIs (s : String) : P Bool := do return (← get).tail.head?.any (·.is s)
def newline : P Bool := do return (← get).head?.any (·.line)

def eat (s : String) : P Bool := do
  if ← sees s then
    let _ ← pop
    return true
  return false

def expect (s : String) : P Unit := do guard (← eat s)

def isName (t : Token) := t.kind == .word || t.kind == .contextual
def identifier : P Bytes := do
  let t ← pop
  guard (isName t)
  return t.text

def member : P Bytes := do
  let t ← pop
  guard (isName t || (t.kind == .keyword && !t.oneOf ["move","mut"]) ||
    (t.kind == .integer && t.text.length ≤ 128 && t.text.all decimal))
  return t.text

def literal (t : Token) :=
  [Kind.integer,.float,.character,.string,.byteString].contains t.kind || t.oneOf ["true","false"]

def binder : P Binder := do
  if ← eat "mut" then return .mut
  if ← eat "move" then return .move
  return .view

def size : P Nat := do
  let some n := (← pop).typeSize | failure
  return n

def distinct (names : List Bytes) : Bool :=
  let keys := names.map fun n => if (bytes "r#").isPrefixOf n then n.drop 2 else n
  keys.eraseDups.length == keys.length

-- A stop must be explicit. Exhausting the bound never produces the
-- prefix accumulated so far.
def gather (stop : P Bool) (item : P α) : Nat → List α → P (List α)
  | 0, _ => failure
  | n+1, acc => do
    if ← stop then return acc.reverse
    let a ← item
    gather stop item n (a::acc)

def series (sep : String) (item : P α) : P (List α) := do
  let first ← item
  gather (do return !(← eat sep)) item scanSteps [first]

def path (ns : Bool) : P Path := do
  let first ← identifier
  gather (do return !(← eat ".")) (do
    if ns then guard ((← peek).kind != .integer)
    member) scanSteps [first]

def endLine : P Unit := do
  unless ← eat ";" do guard ((← get).isEmpty || (← newline))

-- `>>` and `>=` keep the second byte on the cursor. In particular
-- `x: Vec<Vec<T>>=...` and `a >> b` need no lexer mode switch.
def close (s : String) : P Bool := do
  if ← eat s then return true
  if bytes s == [62] then
    let t::ts ← get | return false
    if t.oneOf [">>",">="] then
      set ({ t with gap := [], start := t.start+1, text := t.text.tail } :: ts)
      return true
  return false

def sep (s : String) : P Unit := do
  unless ← eat "," do
    let t ← peek
    guard (t.line || t.is s || (bytes s == [62] && t.oneOf [">>",">="]))

def separated (s : String) (item : P α) : P (List α) :=
  gather (close s) (do
    let x ← item
    sep s
    return x) scanSteps []

def nonempty (s : String) (item : P α) : P (List α) := do
  let first ← item
  sep s
  return first :: (← separated s item)

def tuple (item : P α) (pack : List α → α) (lineSep : Bool) : P α := do
  if ← eat ")" then return pack []
  let first ← item
  if ← eat ")" then return first
  if lineSep then sep ")" else expect ","
  return pack (first :: (← separated ")" item))

private def typeAtom (sub : Bool → P Ty) : P Ty := do
  if ← eat "(" then return ← tuple (sub true) Ty.tuple true
  if ← eat "[" then
    let ty ← sub true
    let value ← if ← eat ";" then pure (Ty.array ty (← size)) else pure (Ty.slice ty)
    expect "]"
    return value
  if ← eat "Self" then return .named [bytes "Self"] []
  let t ← peek
  guard (!t.oneOf ["String","Substring","dyn"])
  if t.is "simd" && (← nextIs "<") then
    let _ ← pop
    expect "<"
    let lane ← pop
    guard (lane.oneOf ["bool","i8","i16","i32","i64","u8","u16","u32","u64","f16","f32","f64"])
    expect ","
    let n ← size
    guard (n > 0 && n ≤ 64 && (← close ">"))
    return .simd lane.text n
  if t.is "view" then
    if let _::u::_ ← get then
      if !u.line && (u.oneOf ["[","(","Self"] || (isName u &&
          !u.oneOf ["from","needs","fails","is","in","where","as","catch"])) then
        let _ ← pop
        -- `view A -> B` takes only the head A. An explicit callable
        -- `(A) -> B` has its own arrow and stays inside the view.
        return .view (← sub (u.is "("))
  let p ← path false
  let args ← if ← eat "<" then nonempty ">" (sub true) else pure []
  if p == [bytes "buf"] && !args.isEmpty then guard (args.length == 1)
  return .named p args

private def readType : Nat → Bool → P Ty
  | 0, _ => failure
  | n+1, allowArrow => do
    let ty ← typeAtom (readType n)
    if !allowArrow then return ty
    if ← eat "->" then return .arrow ty (← readType n true)
    return ty

def readTy (n : Nat) := readType n true
def ty := readTy maxDepth
def annotation : P (Option Ty) := do
  if ← eat ":" then return some (← ty)
  return none

-- `..` in a record is a final entry, with an optional trailing comma.
def recordBody (field : P α) (rest : P β) : P (List α × Option β) := do
  expect "{"
  let fields ← gather (do return (← sees "}") || (← sees "..")) (do
    let f ← field
    sep "}"
    return f) scanSteps []
  let suffix ← if ← eat ".." then do
      let r ← rest
      let _ ← eat ","
      pure (some r)
    else pure none
  expect "}"
  return (fields,suffix)

private def patRecord (sub : P Pattern) (p : Path) : P Pattern := do
  let (fields,rest) ← recordBody (do
    let k ← identifier
    let value ← if ← eat ":" then sub else pure (Pattern.name k)
    return (k,value)) (pure ())
  guard (distinct (fields.map Prod.fst))
  return .record p fields rest.isSome

-- At a newline `is:` starts a label even with space before `:`.
-- `is(` starts a call only when the parenthesis touches the name.
def isTest : List Token → Bool
  | [] => false
  | t::ts => t.is "is" && !(t.line && ts.head?.any (fun u =>
      u.is ":" || (u.is "(" && u.gap.isEmpty)))

-- Headers reserve a brace for the body. Only direct `if` conditions
-- use the constructor preference, including in their `is` patterns.
inductive Mode where
  | value
  | header
  | condition (preferFields : Bool)

inductive BraceShape where
  | fields
  | shorthand
  | other

-- Look just past `{`. Only a newline can separate shorthand names
-- without a comma. A range in a body, e.g. `lo..hi`, is not an update.
def braceShape : List Token → BraceShape
  | [] => .other
  | t::ts =>
    if t.is "}" then .shorthand
    else if t.is ".." then
      if ts.head?.any (·.is "=") then .other else .fields
    else if !isName t then .other
    else match ts with
      | [] => .other
      | u::rest =>
        if u.is "," then .fields
        else if u.is ":" then
          if rest.head?.any (·.is ":") then .other else .fields
        else if u.is "}" then .shorthand
        else if u.line then braceShape ts else .other

-- Starting after `{`, return the suffix after its matching `}`.
-- An unclosed brace has no following tokens and fails at consumption.
def afterBrace : List Token → Nat → List Token
  | [], _ => []
  | t::ts, depth =>
    if t.is "}" && depth == 0 then ts
    else afterBrace ts (if t.is "{" then depth+1 else if t.is "}" then depth-1 else depth)

-- A tight newline-leading `|` may start a closure after the body.
-- Probe the parameter list only; closures remain unsupported. A lone
-- untyped parameter with a newline before the second pipe stays infix.
private def pipeParams : Nat → Bool → P Unit
  | 0, _ => failure
  | n+1, first => do
    let t ← pop
    let hasBinder := t.oneOf ["mut","move"] || (t.is "view" &&
      (← get).head?.any (fun u => !u.line && (isName u || u.is "_")))
    let name ← if hasBinder then pop else pure t
    guard (isName name || name.is "_")
    let ty ← annotation
    sep "|"
    let bar::rest ← get | failure
    if !bar.is "|" then return ← pipeParams n false
    guard (!bar.line || !first || hasBinder || ty.isSome)
    guard (!rest.head?.any (fun u => u.is "=" && u.gap.isEmpty))

def linePipe (op : Token) (rest : List Token) :=
  op.line && op.is "|" && rest.head?.any (·.gap.isEmpty) &&
    ((pipeParams scanSteps true).run rest).isSome

private def patFieldsFollow (mode : Mode) (brace : Token) (fields : List Token) : Bool := Id.run do
  let next := afterBrace fields 0
  let after::rest := next | return false
  if after.oneOf ["&&","||"] then return true
  if after.is "{" then
    if !after.line then return true
    return match braceShape fields with
      | .fields => true
      | .shorthand => !brace.line && !fields.head?.any (·.is "}")
      | .other => false
  let pipe := after.is "|"
  let direct := mode matches .condition _
  if !direct && !pipe then return false
  let test := direct && isTest next
  let prefer := mode matches .condition true
  return match braceShape fields with
    | .fields => test || pipe || prefer
    | .shorthand => (prefer && test) || (pipe && !linePipe after rest)
    | .other => false

private def patAtom (sub : P Pattern) (mode : Mode) : P Pattern := do
  if ← eat "_" then return .wild
  if ← eat "(" then return ← tuple sub Pattern.tuple true
  if ← eat "-" then
    let t ← pop
    guard ([Kind.integer,.float,.signedMin].contains t.kind && !(← sees ".."))
    return .literal (45::t.text)
  let t ← peek
  if literal t && t.kind != .byteString then
    let _ ← pop
    guard (!(← sees ".."))
    return .literal t.text
  let leading ← eat "."
  let head ← if leading then member else do if ← eat "Self" then pure t.text else identifier
  let tail ← gather (do
    let a::_ ← get | return true
    if !a.is "." || !a.gap.isEmpty then return true
    let _ ← pop
    return false) member scanSteps []
  let p := (if leading then [[]] else []) ++ head::tail
  -- Decide before parsing: malformed fields cannot fall back to a body.
  if let brace::fields ← get then
    if brace.is "{" && ((mode matches .value) || patFieldsFollow mode brace fields) then
      return ← patRecord sub p
  if !(← newline) && (← sees "(") then
    expect "("
    return .variant p (← nonempty ")" sub)
  if leading || !tail.isEmpty then return .variant p []
  return .name head

def readPattern : Nat → Mode → P Pattern
  | 0, _ => failure
  | n+1, mode => do
    let choices ← series "|" (patAtom (readPattern n .value) mode)
    if let [p] := choices then return p
    return .alternatives choices

def pattern := readPattern maxDepth

end Oath.Source.Reader
