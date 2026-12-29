import Oath.BIR.Pin
import Oath.BIR.Release
import Oath.BIR.Reference
import Oath.GraphFrame
import Lean.Data.Json

/- Standalone file interface. The consumer supplies the original BIR,
   Oath manifest, public module occurrence and Oath hash. No source path
   lookup or producer executable is involved. The JSON reader and digest
   comparisons are outside the calculus. -/
namespace Oath.BIR.Validate
open Lean (Json)

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

-- Only unsigned integer tokens occur outside the strings of a manifest.
-- In particular, do not normalize an exponent to a witness, or spend time
-- computing its (possibly very large) power in the general JSON parser.
def manifestJson (text : String) (maxDepth := 3) : Except String Json := do
  let mut quoted := false
  let mut escaped := false
  let mut depth := 0
  let mut digits := 0
  for c in text.toList do
    if escaped then escaped := false
    else if quoted && c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted then
      if c == '[' || c == '{' then depth := depth + 1
      if c == ']' || c == '}' then depth := depth - 1
      digits := if c.isDigit then digits + 1 else 0
      if depth > maxDepth || digits > 20 || (!c.isDigit && !" \r\n\t{}[],:".contains c) then
        throw "expected a manifest with unsigned integer fields"
  Json.parse text

private def binder (s : String) : Bool :=
  let reserved := ["_","def","theorem","infix","Type","forall","fn","induction","import",
    "cases","let","rw","refl","cong","symm","trans","rewrite","pair","fst","snd",
    "Nat","Zero","Succ","NatElim","Vector","Nil","Cons","VecElim","Id","Refl","IdElim",
    "Sigma","Pair","First","Second","Bool","True","False","BoolElim","BoolElim1",
    "List","Empty","Link","ListElim","ListElim1"]
  let start := fun (c : Char) => c == '_' || c.isAlpha
  s.utf8ByteSize ≤ 64 && s.toList.head?.any start &&
    s.toList.all (fun c => start c || c.isDigit) && !reserved.contains s

private def qualified (full name : String) : Bool :=
  match full.splitOn ":" with
  | [pkg,n] => !pkg.isEmpty && !n.isEmpty && n == name
  | _ => false

private def viewTy (s : String) : Except String Ty := do
  match s with
  | "u32" => return .u32
  | "u64" => return .u64
  | "[u32]" => return .view none
  | _ =>
    let some n := ((s.drop 5).dropEnd 1).toString.trimAscii.toString.toNat?
      | throw "unsupported view type"
    unless s.startsWith "[u32;" && s.endsWith "]" && n < 2^32 &&
        ((s.drop 5).dropEnd 1).toString.trimAscii.toString == toString n do
      throw "invalid array length"
    return .view (some n)

private def argument (t : Ty) (v : Json) : Except String Generic.Immutable.Arg := do
  let x ← match t with
    | .u32 => pure (Generic.Immutable.Arg.u32 (← v.getNat?))
    | .u64 => pure (.u64 (← v.getNat?))
    | .view n => pure (.view n (← (← v.getArr?).toList.mapM Json.getNat?))
    | _ => throw "invalid argument type"
  unless x.valid do throw "invalid admission witness"
  return x

structure Selection where
  hash : String
  platform : String
  entry : String
  leaf : Option String
  segment : Nat

structure Bound where
  specification : Generic.Specification
  request : Generic.Selection

def select (p : Selection) (j : Json) (g : Graph) : Except String Bound := do
  let field := j.getObjValAs? String
  let name ← field "target"
  let spec ← field "spec"
  let dom ← field "domain"
  let val ← field "function"
  let params ← j.getObjValAs? (List String) "inputs"
  let result ← field "result"
  let witness ← j.getObjValAs? (List Json) "witness"
  let fields := (← j.getObj?).size
  unless (← field "model") == "oath-bir-v4" && qualified p.entry name &&
      spec.endsWith ".proof" && binder (spec.dropEnd 6).toString &&
      !params.isEmpty && params.length == witness.length do throw "invalid Oath manifest or entry"
  let roles := fun (names : List String) => do
    unless names.all binder && g.getLast?.bind (fun s => s.deps.head?) == some p.segment do
      throw "wrong public module or role"
    let some selected := names.mapM (Pin.occurrence g p.segment)
      | throw "absent or ambiguous role"
    pure selected
  let m := Graph.statements g
  match ← j.getObjValAs? Nat "version", ← field "mode" with
  | 1,"oath" | 1,"frozen" =>
    unless fields == 10 && params == ["i64"] && result == "i64" && p.leaf.isNone do
      throw "expected a unary i64 Oath manifest"
    let [x] := witness | throw "expected a single admission witness"
    let w ← x.getNat?
    let selected ← roles [dom,val]
    unless w ≤ 64 && Public.scalarReady g selected do throw "scalar roles or admission witness"
    let some d := definitionAt m 202 | throw "missing domain"
    let some f := definitionAt m 203 | throw "missing function"
    return ⟨.mathematical ⟨octets p.entry,d,f,w⟩,{purpose := .mathematical,arguments := .signed w}⟩
  | 2,"slices" =>
    let leaf ← field "callee"
    let ts ← params.mapM viewTy
    let ret ← viewTy result
    unless fields == 13 && ts.length ≤ 64 && ts.any Ty.isView && !ret.isView &&
        (match p.leaf with | none => leaf.isEmpty | some k => qualified k leaf) do
      throw "wrong slice interface or callee"
    let xs ← (ts.zip witness).mapM fun (t,v) => argument t v
    let selected ← roles [dom,← field "limit",← field "condition",val]
    let some c := Pin.selectView g selected ts ret | throw "invalid view roles or support"
    return ⟨.immutable c ⟨octets p.entry,p.leaf.map octets,xs⟩,{purpose := .immutable,arguments := .views xs}⟩
  | _,_ => throw "unsupported Oath manifest version or mode"

-- A target and an explicit logical coordinate are required even when
-- the candidate is provided. Derive the operation and spans afresh.
structure Proposal where
  request : Opt.Request
  row : Generic.Batch.Request
  bytes : List Nat
  coversExport : Bool

def Proposal.fields (p : Proposal) := p.row.fields

def proposal (a : Wire.Annotated α) (profile : Opt.Profile) (target : List Nat)
    (src : List Nat) (site : Opt.Site) : Option Proposal := do
  let f ← a.frames.head?
  let op ← (← f.blocks[site.block]?)[site.pc]?
  let r : Opt.Request := ⟨target,profile,0,0,site,← Opt.suggest op.op⟩
  let row ← r.row (← Generic.V31.decode src)
  guard (row.fields = op.fields)
  return ⟨r,row,← r.apply a src,false⟩

structure Link where
  platform : String
  symbol : String
  original : List Nat
  candidate : List Nat

-- The existing CLI names one export and one edit. Recover the whole map
-- from the consumer's original. Both profiles replay the same transaction.
def bound (hash : Opt.Release.Measure) (l : Link) (p : Proposal) (src : List Nat) :
    Option Opt.Release.Receipt := do
  let arch ← [Opt.Release.Platform.web,.linux].find? (fun t => decide (t.name = octets l.platform))
  let m ← Generic.V31.decodeModule src
  let roster ← Opt.Release.inventory m [(m.entry,octets l.symbol)]
  Opt.Release.replay hash roster p.request.target arch [p.row] src p.bytes l.original l.candidate

theorem bound_checked {hash : Opt.Release.Measure} (h : bound hash l p src = some pin) :
    ∃ arch m roster, arch.name = octets l.platform ∧ Generic.V31.decodeModule src = some m ∧
      Opt.Release.inventory m [(m.entry,octets l.symbol)] = some roster ∧
      Opt.Release.check hash pin roster p.request.target arch [p.row] src p.bytes l.original l.candidate := by
  obtain ⟨arch,target,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,wire,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨roster,selected,pass⟩ := Option.bind_eq_some_iff.mp rest
  have hit := List.find?_some target
  exact ⟨arch,m,roster,of_decide_eq_true hit,wire,selected,decide_eq_true pass⟩

def inspectEdit (target src : List Nat) (a : Wire.Annotated Program) (valid : Bool)
    (opt : Option (Opt.Site × Option (List Nat))) (coversExport := false) : Except String (Option Proposal) := do
  unless valid && a.target == target do throw "BIR, platform or original roots"
  let some (site,bytes) := opt | return none
  let some t := proposal a .report target src site | throw "unsupported edit"
  let dst := bytes.getD t.bytes
  unless Opt.validate t.request src dst do throw "candidate BIR"
  return some {t with coversExport}

def immutableEdit (target src : List Nat) (a : Wire.Annotated Generic.Immutable.Image) (valid : Bool)
    (opt : Option (Opt.Site × Option (List Nat))) (coversExport := false) : Except String (Option Proposal) := do
  unless valid && a.target == target do throw "BIR, platform or original roots"
  let some (site,bytes) := opt | return none
  let some (edit,row) := Opt.ReadOnly.select a.image site | throw "unsupported edit"
  let r : Opt.Request := ⟨target,.library,0,0,site,edit⟩
  let dst := Opt.replace src row.check.tags.2 row.fields
  unless bytes.all (· == dst) && Opt.validateView r src dst do throw "candidate BIR"
  return some ⟨r,row,dst,coversExport⟩

-- The linked instruction supplies both the arithmetic operands and the
-- spans. Restrict the single-site CLI to the existing Report edit policy.
def recursiveEdit (p : Generic.V31.Image) (src : List Nat)
    (opt : Option (Opt.Site × Option (List Nat))) : Except String (Option Proposal) := do
  let some (site,bytes) := opt | return none
  let k : Generic.Site := ⟨0,site.block,site.pc⟩
  let some i := Generic.fetch p.code k | throw "unsupported edit"
  let .guard check .checked := i.action | throw "unsupported edit"
  let .arithmetic d ⟨64,true⟩ op x y := check | throw "unsupported edit"
  let tag ← match op with
    | .add => pure Opt.Arithmetic.add
    | .sub => pure .sub
    | .mul => pure .mul
    | .rem => pure .rem
    | _ => throw "unsupported edit"
  let request : Opt.Request := ⟨p.target,.report,0,0,site,.binary d .i64 tag x y i.origin⟩
  let dst := Opt.replace src check.tags.2 i.fields
  unless p.entry == 0 && Opt.enabled .report request.edit && bytes.all (· == dst) &&
      request.batch src dst do throw "candidate BIR"
  return some ⟨request,⟨k,i.frame,check,i.origin,i.fields⟩,dst,false⟩

-- Scalar and loop paths retain the 128-step depth limit. The v32 traversal
-- also charges both children and repeated joins to one work counter per
-- image. Direct references can branch on domain checks before the body.
private def walkBudget (recursive : Bool) (directReference := false) :=
  if recursive then 128 else if directReference then 512 else 256

-- Verify one original and retain its selection policy. Every site is
-- resolved on that original, including sites after a relocated mirror.
private abbrev Reader := Option (Opt.Site × Option (List Nat)) → Except String (Option Proposal)

private def inspectReader (p : Selection) (manifest : String) (g : Graph) (src : List Nat) :
    Except String Reader := do
  unless checkGraph Graph.maxFuel g do throw "graph check"
  let target := octets p.platform
  let choice ← select p (← manifestJson manifest) g
  let some image := Generic.V31.decodeModule src | throw "BIR decode"
  let some sig := Generic.Entry.select image (octets p.entry) | throw "entry signature"
  let recursive := Generic.Recursion.libraries g
  unless sig.target == target &&
      Pin.verify choice.specification choice.request p.hash {wire := src,budget := walkBudget recursive} g do
    throw "oath hash, BIR, platform or original roots"
  return fun opt => do
    if opt.isNone then return none
    match sig.abi with
    | .report =>
      if recursive then return ← recursiveEdit image.image src opt
      let some a := annotated src | throw "Report edit"
      inspectEdit target src a true opt
    | .library =>
      let some a := Opt.ReadOnly.annotated src | throw "Library edit"
      immutableEdit target src a true opt
    | .program => throw "unexpected program entry"

def inspect (p : Selection) (manifest : String) (g : Graph) (src : List Nat)
    (opt : Option (Opt.Site × Option (List Nat))) : Except String (Option Proposal) := do
  (← inspectReader p manifest g src) opt

abbrev referenceHash := Pin.referenceHash

private def directReader (hash platform refName name : String) (d : Reference.Interval) (w : Nat)
    (g : Graph) (ref src : List Nat) : Except String Reader := do
  unless checkGraph Graph.maxFuel g do throw "graph check"
  let some a := Generic.V31.decodeModule ref | throw "reference decode"
  let some b := Generic.V31.decodeModule src | throw "implementation decode"
  let some l := Generic.Entry.select a (octets refName) | throw "reference signature"
  let some r := Generic.Entry.select b (octets name) | throw "implementation signature"
  unless l.abi == .report && r.abi == .report && l.target == octets platform && l.target == r.target do
    throw "reference ABI or platform"
  let recursive := Generic.Recursion.Direct.libraries g
  let budget := walkBudget recursive true
  let [⟨_,.number arg⟩] := l.inputs | throw "expected a unary reference"
  let .number ret := l.result | throw "reference result"
  let some t := Generic.Scalar.integer arg | throw "reference input width"
  let some u := Generic.Scalar.integer ret | throw "reference result width"
  let c : Reference.Request := ⟨octets refName,octets name,t,u,d,w⟩
  let request : Generic.Selection := ⟨.reference,.words [t] u [w],none,some d⟩
  unless Pin.verify (.reference c ref) request hash {wire := src, other := ref, budget} g do
    throw "reference oath hash, BIR or original roots"
  return fun opt => do
    if opt.isNone then return none
    if recursive then return ← recursiveEdit b.image src opt
    let some edit := annotated src | throw "implementation edit"
    inspectEdit (octets platform) src edit true opt (c.coversExport edit.image && edit.frames.length == 1)

def direct (hash platform refName name : String) (d : Reference.Interval) (w : Nat)
    (g : Graph) (ref src : List Nat) (opt : Option (Opt.Site × Option (List Nat))) :
    Except String (Option Proposal) := do
  (← directReader hash platform refName name d w g ref src) opt

private def zeroArg : Ty → Option Generic.Immutable.Arg
  | .u32 => some (.u32 0)
  | .u64 => some (.u64 0)
  | .view size => do
    let n := size.getD 0
    guard (n ≤ 1048576)
    some (.view size (List.replicate n 0))
  | _ => none

private def totalReader (platform name : String) (leaf : Option String) (g : Graph) (src : List Nat) :
    Except String Reader := do
  unless checkGraph Graph.maxFuel g do throw "graph check"
  let some a := Opt.ReadOnly.annotated src | throw "Library decode"
  let ts := a.image.main.params
  unless (ts.map (fun t => match t with | .view (some n) => n | _ => 0)).sum ≤ 1048576 do
    throw "oversized fixed array admission"
  let some xs := ts.mapM zeroArg | throw "expected read-only arguments"
  let req := Generic.Immutable.Request.mk (octets name) (leaf.map octets) xs
  let request : Generic.Selection := {purpose := .total,arguments := .views xs}
  unless a.target == octets platform && Pin.verify (.total req) request "" {wire := src,budget := 128} g do
    throw "BIR, platform or original roots"
  return fun opt => immutableEdit (octets platform) src a true opt true

def total (platform name : String) (leaf : Option String) (g : Graph) (src : List Nat)
    (opt : Option (Opt.Site × Option (List Nat))) : Except String (Option Proposal) := do
  (← totalReader platform name leaf g src) opt

-- Compact proof-bearing images (including each side of a release)
-- must fit both the Report and immutable Library readers. A safety or
-- descriptor image can contain the runtime and uses V31.maxWireBytes.
def compactLimit : Nat := 65536

private def read (path : String) : IO (List Nat) := do
  return (← Oath.Frame.readFile path compactLimit).data.toList.map UInt8.toNat

def measurement (bytes : List Nat) :=
  (sha256 (ByteArray.mk (bytes.map Nat.toUInt8).toArray)).data.toList.map UInt8.toNat

private def hex (bytes : List Nat) := Pin.hex (ByteArray.mk (bytes.map Nat.toUInt8).toArray)

private def digest (bytes : List Nat) := hex (measurement bytes)

private def coordinates : List String → Option (List Opt.Site × List String)
  | "--opt" :: coord :: more => do
    let ["0",b,j] := coord.splitOn "." | none
    let site := Opt.Site.mk (← b.toNat?) (← j.toNat?)
    guard (coord = s!"0.{site.block}.{site.pc}")
    let (sites,rest) ← coordinates more
    return (site::sites,rest)
  | rest => some ([],rest)

private def batch (selectEdit : Reader) (src : List Nat) (sites : List Opt.Site)
    (candidate : Option (List Nat)) (link : Option Link) :
    Except String (List Proposal × List Nat × Option (Link × Opt.Release.Receipt)) := do
  if sites.isEmpty then return ([],src,none)
  let edits ← sites.mapM fun k => do
    let some p ← selectEdit (some (k,none)) | throw "missing edit"
    return p
  let rows := edits.map Proposal.row
  let dst := candidate.getD (rows.foldl (fun bs r => Opt.replace bs r.check.tags.2 r.fields) src)
  unless Generic.Batch.validate rows src dst do throw "candidate BIR"
  let receipt ← link.mapM fun l => do
    unless edits.all (·.coversExport) do throw "uncovered export"
    let some arch := [Opt.Release.Platform.web,.linux].find? (fun t => t.name == octets l.platform)
      | throw "release link correspondence"
    let some m := Generic.V31.decodeModule src | throw "original link"
    let some roster := Opt.Release.inventory m [(m.entry,octets l.symbol)] | throw "release inventory"
    let some pin := Opt.Release.replay measurement roster m.target arch rows src dst l.original l.candidate
      | throw "release link correspondence"
    pure (l,pin)
  return (edits,dst,receipt)

private def files (ogs ogp bir entry platform detail : String) (tail : List String)
    (verify : Graph → List Nat → Except String Reader) : IO UInt32 := do
  let some (sites,rest) := coordinates tail | return 2
  if sites.isEmpty && !rest.isEmpty then return 2
  let (candidate,rest) := match rest with
    | [] | "--release" :: _ => (none,rest)
    | name :: more => (some name,more)
  let mut link := none
  if !rest.isEmpty then
    let ["--release",arch,symbol,before,after] := rest | return 2
    link := some (Link.mk arch symbol (← read before) (← read after))
  let (s,p) ← Oath.Frame.graphFiles ogs ogp
  let src ← read bir
  let dst ← candidate.mapM read
  let result := do
    let g ← Oath.Frame.decodeGraph s p
    batch (← verify g src) src sites dst link
  match result with
  | .error msg =>
    IO.eprintln s!"REJECTED (BIR): {msg}"
    return 1
  | .ok (edits,candidate,receipt) =>
    IO.println s!"CHECKED BIR {entry} {platform} {detail} original SHA-256 {digest src}"
    for t in edits do
      let site := t.request.site
      IO.println s!"O1 0.{site.block}.{site.pc} bytes {t.fields.map (·.first)} candidate SHA-256 {digest candidate}"
    if let some (l,pin) := receipt then
      IO.println s!"Library correspondence {l.platform} {l.symbol} {hex pin.original} {hex pin.candidate} (all represented inputs)"
    return 0

private def withLeaf (tail : List String) :=
  match tail with
  | "--leaf" :: name :: rest => (some name,rest)
  | _ => (none,tail)

def run (args : List String) : IO UInt32 := do
  let ogs :: ogp :: bir :: manifest :: expect :: hash :: "--entry" :: entry ::
      "--platform" :: platform :: "--spec-module" :: segment :: tail := args | return 2
  unless expect == "--expect-oath" do return 2
  let some i := segment.toNat? | return 2
  let (leaf,tail) := withLeaf tail
  let some text := String.fromUTF8? (← Oath.Frame.readFile manifest 16384)
    | throw (IO.userError "expected UTF-8 manifest")
  files ogs ogp bir entry platform s!"oath hash {hash}" tail (inspectReader ⟨hash,platform,entry,leaf,i⟩ text)

def runDirect (args : List String) : IO UInt32 := do
  let ogs :: ogp :: ref :: bir :: expect :: hash :: "--reference-entry" :: left :: "--entry" :: entry ::
      "--platform" :: platform :: "--domain" :: bounds :: "--witness" :: w :: tail := args | return 2
  unless expect == "--expect-oath" do return 2
  let [lo,hi] := bounds.splitOn ":" | return 2
  let some a := lo.toNat? | return 2
  let some b := hi.toNat? | return 2
  let some x := w.toNat? | return 2
  unless a ≤ x && x ≤ b && b < 2^64 do return 2
  let original ← read ref
  files ogs ogp bir entry platform s!"reference {left} oath hash {hash}" tail
    (fun g => directReader hash platform left entry ⟨a,b⟩ x g original)

def runTotal (args : List String) : IO UInt32 := do
  let ogs :: ogp :: bir :: "--entry" :: entry :: "--platform" :: platform :: tail := args | return 2
  let (leaf,tail) := withLeaf tail
  files ogs ogp bir entry platform "all represented inputs" tail (totalReader platform entry leaf)

end Oath.BIR.Validate
