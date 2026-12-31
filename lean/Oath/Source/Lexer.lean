import Std

/- The input is the consumer's file, including comments and line breaks.
   Keep octets throughout: an invalid encoding must never acquire a spelling
   by replacement, and a column in Unicode scalars is not a byte offset. -/
namespace Oath.Source
set_option backward.match.sparseCases false

abbrev Bytes := List Nat
def bytes (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat

-- Independent reader limits. The last scan step checks for EOF after
-- the final token. Sequence parsers can use the same upper bound.
def maxBytes := 262144
def scanSteps := 65536 + 1
def maxDepth := 128

inductive Kind where
  | word | keyword | contextual | integer | signedMin | float | character | string | byteString | punct
  | doc
  deriving BEq

structure Token where
  kind : Kind
  gap : Bytes
  start : Nat
  text : Bytes
  deriving BEq

def Token.stop (t : Token) := t.start + t.text.length
def Token.line (t : Token) := t.gap.any (fun c => c == 10 || c == 13)
def Token.is (t : Token) (s : String) := t.text == bytes s
def Token.oneOf (t : Token) (ss : List String) := ss.any t.is

structure Stream where
  tokens : List Token
  trailing : Bytes

def Stream.source (s : Stream) : Bytes :=
  s.tokens.flatMap (fun t => t.gap ++ t.text) ++ s.trailing

private def between (c lo hi : Nat) := lo ≤ c && c ≤ hi
private def cont (c : Nat) := between c 128 191

-- RFC 3629: exclude overlong forms, surrogates, stray continuation bytes,
-- truncation and values above U+10FFFF. Blood files also exclude NUL.
private def width : Bytes → Nat
  | [] => 0
  | x :: xs =>
    if between x 1 127 then 1 else
    match xs with
    | [] => 0
    | y :: ys =>
      if !cont y then 0 else
      if between x 194 223 then 2 else
      match ys with
      | [] => 0
      | z :: zs =>
        if !cont z then 0 else
        if between x 224 239 && (x != 224 || y ≥ 160) && (x != 237 || y < 160) then 3
        else if between x 240 244 && (x != 240 || y ≥ 144) && (x != 244 || y < 144) &&
            zs.head?.any cont then 4
        else 0

private def utf8 : Nat → Bytes → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, b@(_::_) =>
    let k := width b
    if k == 0 then false else utf8 n (b.drop k)

def validInput (b : Bytes) : Bool := b.length ≤ maxBytes && utf8 b.length b

def decimal (x : Nat) := between x 48 57
private def nameStart (x : Nat) := between x 65 90 || between x 97 122 || x == 95
private def nameByte (x : Nat) := nameStart x || decimal x
private def digit (x : Nat) : Nat :=
  if decimal x then x-48 else if between x 65 70 then x-55 else if between x 97 102 then x-87 else 16

private def wordKind (w : Bytes) : Kind :=
  if ["_", "namespace", "priv", "fn", "struct", "enum", "const", "test", "requires", "ensures",
      "mut", "move", "let", "if", "else", "match", "loop", "for", "recur", "continue", "while",
      "return", "break", "region", "self", "Self", "true", "false"].any (fun s => w == bytes s)
    then .keyword
  else if ["pub", "view", "assert", "as", "is", "in", "where", "type", "needs", "fails",
      "from", "prop", "catch", "extern", "service", "layer", "bundle", "default", "trait",
      "impl", "linear", "defer", "copy", "errdefer", "shareable", "fail", "try", "provide",
      "scope", "fork", "all", "race", "quote", "race_ok", "with_timeout", "dyn", "buf",
      "simd", "String", "Substring"].any (fun s => w == bytes s) then .contextual
  else .word

private def radix : Bytes → Nat
  | 48::x::_ =>
    if x == 120 || x == 88 then 16 else if x == 98 || x == 66 then 2
    else if x == 111 || x == 79 then 8 else 10
  | _ => 10

-- The one extra signed magnitude has to be consumed directly by unary
-- minus. A subtraction or a positive literal cannot use that allowance.
private def integerKind (base : Nat) (ds suf : Bytes) : Option Kind := do
  let (bits,sgn) ← match suf with
    | [] => some (64,false)
    | x::rest => do
      guard (x == 105 || x == 117)
      let n ← [8,16,32,64].find? fun n =>
        rest == (if n == 8 then [56] else [48 + n/10,48 + n%10])
      pure (n,x == 105)
  let bound := 2 ^ (if sgn then bits-1 else bits)
  let value := ds.foldl (fun v c =>
    if c == 95 || v > bound then v else base*v + digit c) 0
  if value < bound then return .integer
  guard (sgn && value == bound)
  return .signedMin

private def digits (base : Nat) (b : Bytes) := b.takeWhile fun x => x == 95 || digit x < base

-- Array and SIMD lengths have a narrower grammar than value literals.
def Token.typeSize (t : Token) : Option Nat := do
  guard (t.kind == .integer)
  let base := radix t.text
  let body := if base == 10 then t.text else t.text.drop 2
  let ds := digits base body
  let suf := body.drop ds.length
  guard (suf.isEmpty || suf == bytes "u32" || suf == bytes "u64")
  let size := ds.foldl (fun v c => if c == 95 then v else base*v + digit c) 0
  guard (size ≤ 4294967295)
  return size

-- A dot starts a fraction only between digits. After a field dot the
-- next integer is a tuple index, so `p.0.1` contains two projections.
private def number (b : Bytes) (field : Bool) : Option (Kind × Nat) := do
  let base := radix b
  let skip := if base == 10 then 0 else 2
  let body := b.drop skip
  guard (body.head?.any fun c => digit c < base)
  let ds := digits base body
  let mut count := skip + ds.length
  let mut rest := body.drop ds.length
  let mut lastSep := ds.getLast? == some 95
  let mut real := false
  if base == 10 then
    if !field && rest.head? == some 46 && rest.tail.head?.any decimal then
      guard (!lastSep)
      let frac := digits 10 rest.tail
      count := count + 1 + frac.length
      rest := rest.tail.drop frac.length
      lastSep := frac.getLast? == some 95
      real := true
    if rest.head?.any (fun c => c == 101 || c == 69) then
      guard (!lastSep)
      let n := if rest.tail.head?.any (fun c => c == 43 || c == 45) then 2 else 1
      rest := rest.drop n
      guard (rest.head?.any decimal)
      let exp := digits 10 rest
      count := count + n + exp.length
      rest := rest.drop exp.length
      lastSep := exp.getLast? == some 95
      real := true
  let suf := rest.takeWhile nameByte
  if base == 10 && (suf == bytes "f32" || suf == bytes "f64") then
    return (.float,count + suf.length)
  guard (!lastSep)
  if real then
    guard suf.isEmpty
    return (.float,count)
  return (← integerKind base ds suf,count + suf.length)

private def unicodeEscape (rest : Bytes) : Option Nat := do
  let n := if rest.head? == some 43 then 1 else 0
  let ds := (rest.drop n).takeWhile (fun x => digit x < 16)
  guard (!ds.isEmpty && (rest.drop (n + ds.length)).head? == some 125)
  let v := ds.foldl (fun a c => if a > 0x10ffff then a else 16*a + digit c) 0
  guard (v ≤ 0x10ffff && !between v 0xd800 0xdfff)
  return n + ds.length + 4

private def escape (raw : Bool) : Bytes → Option Nat
  | 92::120::a::b::_ =>
    if digit a < (if raw then 16 else 8) && digit b < 16 then some 4 else none
  | 92::117::123::rest => if raw then none else unicodeEscape rest
  | 92::c::_ => if [34,39,92,110,114,116,48].contains c then some 2 else none
  | _ => none

-- Literal strings only. An interpolation is executable syntax and must
-- never become inert literal text by passing through this reader.
private def quoted (quote : Nat) (raw : Bool) : Nat → Nat → Bytes → Option Nat
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, n, b@(c::_) => do
    if c == quote then
      guard (quote != 39 || n > 1)
      return n+1
    guard (quote != 39 || (n == 1 && c != 10 && c != 13))
    guard (!raw || c < 128)
    let k ← if c == 92 then escape raw b
      else if quote == 34 && !raw && c == 36 then
        if b.tail.head? == some 36 then some 2
        else if b.tail.head?.any (fun x => x == 123 || nameStart x) then none else some 1
      else some (width b)
    guard (k > 0)
    quoted quote raw fuel (n+k) (b.drop k)

private def rawEnd (hashes : Bytes) : Bytes → Nat → Option Nat
  | [], _ => none
  | c::cs, n =>
    if c == 34 && hashes.isPrefixOf cs then some (n+1+hashes.length)
    else rawEnd hashes cs (n+1)

-- As in Blood, the parser recognizes touching `=` suffixes for ranges
-- and compound assignments and splits `>>` and `>=` in a type context.
private def punctuation (b : Bytes) : Option Nat := do
  guard (!(bytes "/*").isPrefixOf b && (!(bytes "::").isPrefixOf b || (bytes "::<").isPrefixOf b))
  for s in ["...", "..", "->", "=>", "==", "!=", "<=", ">=", "<<", ">>", "&&", "||", "??"] do
    let p := bytes s
    if p.isPrefixOf b then return p.length
  guard (b.head?.any fun x => (bytes "@$?(){}[],;:.=<>+-*/%&|^!~").contains x)
  return 1

private def token (field : Bool) (b : Bytes) : Option (Kind × Nat) := do
  let c::rest := b | none
  if [47,47,47].isPrefixOf b then
    return (.doc,(b.takeWhile fun x => x != 10 && x != 13).length)
  if c == 34 || c == 39 then
    guard (![34,34,34].isPrefixOf b)
    return (if c == 39 then .character else .string, ← quoted c false maxBytes 1 rest)
  if c == 98 && rest.head? == some 34 then
    guard (![34,34,34].isPrefixOf rest)
    return (.byteString, ← quoted 34 true maxBytes 2 rest.tail)
  if c == 114 then
    let hashes := rest.takeWhile (· == 35)
    let r := rest.drop hashes.length
    if r.head? == some 34 then return (.string,← rawEnd hashes r.tail (2+hashes.length))
  if decimal c then return ← number b field
  if nameStart c then
    let escaped := c == 114 && rest.head? == some 35
    let word := (if escaped then rest.tail else b).takeWhile nameByte
    guard (word.head?.any nameStart && word.length ≤ 128)
    return (if escaped then .word else wordKind word,word.length + if escaped then 2 else 0)
  return (.punct, ← punctuation b)

private def trivia : Bytes → Bool → Nat → Nat
  | [], _, n => n
  | c::rest, comment, n =>
    if c == 10 || c == 13 then trivia rest false (n+1)
    else if comment || (c == 47 && rest.head? == some 47 && rest.tail.head? != some 47) then
      trivia rest true (n+1)
    else if c == 32 || between c 9 13 then trivia rest false (n+1)
    else n

-- A line of `///` documentation needs a declaration target. Ordinary
-- comment lines may intervene; a blank line detaches the documentation.
private def attached : Bytes → Bool → Bool → Bool
  | [], _, _ => true
  | c::cs, seenLine, bare =>
    if c == 13 && cs.head? == some 10 then attached cs seenLine bare
    else if c == 10 || c == 13 then
      if seenLine && bare then false else attached cs true true
    else attached cs seenLine (bare && (c == 32 || between c 9 12))

private def scan : Nat → Nat → List Token → Bytes → Option Stream
  | 0, _, _, _ => none
  | fuel+1, pos, acc, b => do
    let k := trivia b false 0
    let rest := b.drop k
    let pending := acc.head?.any (·.kind == .doc)
    if rest.isEmpty then
      guard (!pending)
      return ⟨acc.reverse,b⟩
    let (kind,n) ← token (acc.head?.any (·.is ".")) rest
    guard (n > 0 && (kind != .signedMin || acc.head?.any (·.is "-")))
    let t := Token.mk kind (b.take k) (pos+k) (rest.take n)
    guard (kind != .doc || acc.isEmpty || t.line)
    guard (!pending || attached t.gap false true)
    scan fuel (pos+k+n) (t::acc) (rest.drop n)

def aligned : Nat → List Token → Bool
  | _, [] => true
  | p, t::ts => t.start == p+t.gap.length && !t.text.isEmpty && aligned t.stop ts

private def tokenize (b : Bytes) : Option Stream := do
  let bom := if [239,187,191].isPrefixOf b then 3 else 0
  let line := b.drop bom
  let start := if [35,33].isPrefixOf line then
    bom + (line.takeWhile fun x => x != 10 && x != 13).length else bom
  let s ← scan scanSteps start [] (b.drop start)
  let stream := match s.tokens with
    | [] => { s with trailing := b.take start ++ s.trailing }
    | t::ts => { s with tokens := {t with gap := b.take start ++ t.gap} :: ts }
  return stream

def lex (b : Bytes) : Option Stream :=
  if validInput b then
    match tokenize b with
    | none => none
    | some s => if aligned 0 s.tokens ∧ s.source = b then some s else none
  else none

end Oath.Source
