import Oath.Source.Expression

namespace Oath.Source
set_option backward.match.sparseCases false
namespace Reader

private def docs : P Unit := do
  modify (fun ts => ts.dropWhile (·.kind == .doc))

private def attrs (allowDocs : Bool) : P (List Attribute) :=
  gather (do
    if allowDocs then docs
    return !(← sees "@")) (do
    expect "@"
    let name ← path false
    let args ← if ← eat "(" then separated ")" (do
        let key ← label
        return (key,← expr true 0))
      else pure []
    return ⟨name,args⟩) scanSteps []

private def visibility : P Visibility := do
  if ← eat "priv" then return .priv
  if let t::u::_ ← get then
    if t.is "pub" && !u.line && (isName u || u.kind == .keyword) then
      let _ ← pop
      return .pub
  return .unspecified

private def trailingDefaults (items : List α) (hasDefault : α → Bool) :=
  (items.dropWhile (fun x => !hasDefault x)).all hasDefault

private def generic (defaults : Bool) : P Generic := do
  let name ← identifier
  let bounds ← if ← eat ":" then series "+" (do
      let relax ← eat "?"
      guard (isName (← peek))
      return (relax,← ty))
    else pure []
  let initial ← if ← eat "=" then do
      guard defaults
      some <$> ty
    else pure none
  return ⟨name,bounds,initial⟩

private def generics (defaults : Bool) : P (List Generic) := do
  unless ← eat "<" do return []
  let gs ← nonempty ">" (generic defaults)
  guard (distinct (gs.map (·.name)) && trailingDefaults gs (·.initial.isSome))
  return gs

private def field : P Field := do
  let a ← attrs true
  let vis ← visibility
  let name ← identifier
  expect ":"
  let typ ← ty
  let initial ← if ← eat "=" then some <$> expr true 0 else pure none
  return ⟨a,vis,name,typ,initial⟩

private def fields : P (List Field) := do
  expect "{"
  let fs ← separated "}" field
  guard (distinct (fs.map (·.name)))
  return fs

private def variant : P Variant := do
  let a ← attrs true
  let vis ← visibility
  let name ← identifier
  if ← sees "{" then return ⟨a,vis,name,← fields,[]⟩
  if ← eat "(" then return ⟨a,vis,name,[],← nonempty ")" ty⟩
  return ⟨a,vis,name,[],[]⟩

private def param (defaults : Bool) : P Param := do
  let a ← attrs false
  let access ← binder
  let name ← if ← eat "_" then pure [] else identifier
  expect ":"
  let typ ← ty
  let initial ← if ← eat "=" then do
      guard (defaults && access != .mut && a.isEmpty)
      some <$> expr true 0
    else pure none
  return ⟨a,access,name,typ,initial⟩

private def params (defaults : Bool) : P (List Param) := do
  expect "("
  let ps ← separated ")" (param defaults)
  guard (distinct ((ps.map (·.name)).filter (!·.isEmpty)) && trailingDefaults ps (·.initial.isSome))
  return ps

private def contract : P Contract := do
  if ← eat "ensures" then
    expect "{"
    let name ← if ← eat "_" then pure [] else identifier
    expect "=>"
    let body ← blockRest subExpr
    return .ensures (some name) body
  expect "requires"
  guard (!(← sees "{"))
  return .requires (← expr false 0)

private def row (keyword : String) : P (Option (List Path)) := do
  unless ← eat keyword do return none
  expect "{"
  return some (← separated "}" (path false))

private def function : P Function := do
  let gs ← generics false
  let ps ← params true
  let result ← if ← eat "->" then some <$> ty else pure none
  let origins ← if ← eat "from" then do
      if ← eat "{" then some <$> separated "}" identifier else some <$> series "," identifier
    else pure none
  let needs ← row "needs"
  let fails ← row "fails"
  let cs ← gather (do return !(← peek).oneOf ["requires","ensures"]) contract scanSteps []
  let body ← block subExpr
  return ⟨gs,ps,result,origins,needs,fails,cs,body⟩

private def item (head : Token) : P Item := do
  if head.is "fn" then return .function (← function)
  if head.is "const" then
    expect ":"
    let typ ← ty
    expect "="
    let value ← expr true 0
    endLine
    return .constant typ value
  if head.is "type" then
    expect "="
    let typ ← ty
    -- Keep the surface shape for diagnostics and cycle controls.
    -- The catalog rejects a missing rule before name lookup.
    let rule ← if ← eat "where" then some <$> expr true 0 else pure none
    endLine
    return .alias typ rule
  if head.is "struct" then return .record (← generics true) (← fields)
  if head.oneOf ["bundle","layer"] then
    expect "="
    expect "{"
    let providers ← nonempty "}" ty
    endLine
    return .bundle providers
  if head.is "enum" then
    let gs ← generics true
    expect "{"
    let vs ← separated "}" variant
    guard (distinct (vs.map (·.name)))
    return .enumeration gs vs
  guard (head.oneOf ["test","prop"])
  let ps ← if ← sees "(" then params false else pure []
  let condition ← if ← eat "where" then do
      guard (head.is "prop")
      some <$> expr false 0
    else pure none
  return .test (head.is "prop") ps condition (← block subExpr)

def top : P Top := do
  docs
  if ← eat "namespace" then
    let p ← path true
    guard ((p.map List.length).sum + p.length ≤ 1025)
    endLine
    return .scope p
  let a ← attrs true
  let vis ← visibility
  let head ← pop
  let name ← if head.oneOf ["test","prop"] then do
      let t ← pop
      guard (t.kind == .string)
      pure [t.text]
    else path false
  return .decl ⟨a,vis,name,← item head⟩

def unit : P File := do
  let items ← gather (do return (← get).isEmpty) top scanSteps []
  return .module items

def descriptor : P File := do
  expect "Package"
  return .package (← construct subExpr (.name (bytes "Package")))

def file : P File := do
  docs
  if ← sees "Package" then descriptor else unit

end Reader

-- Only complete parses cross the boundary. Consumers expecting a module
-- can select `Reader.unit` to exclude package descriptors altogether.
def complete (p : Reader.P α) (s : Stream) : Option α :=
  match p.run s.tokens with
  | some (a,[]) => some a
  | _ => none

def parseTokens := complete Reader.file
def parse (input : Bytes) : Option File := (lex input).bind parseTokens
def parseExpr (input : Bytes) : Option Expr :=
  (lex input).bind (complete (Reader.expr true 0))

end Oath.Source
