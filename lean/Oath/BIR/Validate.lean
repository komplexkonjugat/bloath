import Oath.BIR.Pin
import Oath.BIR.Release
import Oath.BIR.Files
import Oath.BIR.KernelWire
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

def wordPoint (p : Selection) (j : Json) (g : Graph) (params : List Ty) (result : Ty) :
    Except String (Nat × Nat) := do
  let field := j.getObjValAs? String
  let spec ← field "spec"
  let mode ← field "mode"
  let inputs ← j.getObjValAs? (List String) "inputs"
  let witness ← j.getObjValAs? (List Nat) "witness"
  let label := fun t : Ty => if t == .i64 then "i64" else s!"u{t.width}"
  unless (← j.getObj?).size == 10 && (← j.getObjValAs? Nat "version") == 1 &&
      (mode == "oath" || mode == "frozen") && (← field "model") == "oath-bir-v4" &&
      qualified p.entry (← field "target") && p.leaf.isNone &&
      spec.endsWith ".proof" && binder (spec.dropEnd 6).toString && !params.isEmpty &&
      inputs == params.map label && (← field "result") == label result &&
      witness.length == params.length && (params.zip witness).all (fun (t,n) => n < 2^t.bits) &&
      g.getLast?.bind (fun s => s.deps.head?) == some p.segment do
    throw "invalid word point manifest, witness or module"
  let slot := fun name => do
    let some r := Pin.occurrence g p.segment name | throw "absent or ambiguous role"
    unless binder name do throw "invalid role"
    pure (Graph.start g p.segment + r.localSlot)
  let d ← slot (← field "domain")
  let f ← slot (← field "function")
  unless Pin.pointHash (Graph.statements g) params result d f == some p.hash do
    throw "wrong point specification"
  return (d,f)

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

-- Every coordinate is resolved against the same, consumer-checked image.
-- No input can supply a replacement instruction, a frame or a byte span.
open Generic

-- A report used for a mathematical or contract claim has plain value
-- parameters. Counted frame metadata must agree with the initial slots.
def plainEntry (m : V31.Module) : Bool :=
  m.abi != .report || m.frames.all fun frame =>
    let f := frame.fn
    let slots := f.params.map (·.slot)
    (f.counted.regs ++ f.counted.slots).all (· == (false,false)) &&
      f.counted.blocks.head?.any fun b =>
        b.runs.flatMap (fun (n,v) => List.replicate n v) ==
          (List.range f.slots.length).map (fun i => if slots.contains i then 1 else 0)

structure Reader where
  image : V31.Module
  coversExport : Bool

set_option backward.match.sparseCases false in
def enabled : V31.EntryAbi → Check → Bool
  | .report, .arithmetic _ ⟨64,true⟩ op .. => [.add,.sub,.mul,.rem].contains op
  | .report, .load _ _ _ ⟨8,.owned _⟩ | .report, .store _ _ _ ⟨8,.owned _⟩ => true
  | .library, .arithmetic _ ⟨32,false⟩ .add .. | .library, .load _ _ _ ⟨32,.slice _⟩ => true
  | _, _ => false

set_option backward.match.sparseCases false in
def request (m : V31.Module) (k : Site) : Option Batch.Request := do
  guard (k.definition = m.entry)
  let some i := fetch m.image.code k | none
  let .guard check .checked := i.action | none
  guard (enabled m.abi check)
  return ⟨k,i.frame,check,i.origin,i.fields⟩

structure Proposal where
  rows : List Batch.Request
  bytes : List Nat
  coversExport : Bool

-- The immutable interpretation includes the parameter layout and helper
-- signatures. Reconstruct these on the actual candidate, too.
def viewInterface (src dst : List Nat) :=
  (Immutable.decode src).any fun p => (Immutable.decode dst).any fun q =>
    decide (q.main = p.main ∧ q.leaves = p.leaves)

def proposal (r : Reader) (src : List Nat) (sites : List Site)
    (candidate : Option (List Nat)) : Except String (Option Proposal) := do
  if sites.isEmpty then
    unless candidate.isNone do throw "candidate without edits"
    return none
  let some rows := sites.mapM (request r.image) | throw "unsupported edit"
  let dst := candidate.getD (rows.foldl (fun bs row =>
    row.fields.foldl (fun b f => b.set f.first row.check.tags.2) bs) src)
  unless Batch.validate rows src dst do throw "candidate BIR"
  unless r.image.abi != .library || viewInterface src dst do throw "candidate Library interface"
  return some ⟨rows,dst,r.coversExport⟩

structure Link where
  platform : String
  symbol : String
  original : List Nat
  candidate : List Nat

def viewLink (src dst before after : List Nat) :=
  (Immutable.decode src).any fun p => (Immutable.decode dst).any fun q =>
    (Immutable.decode before).any fun a => (Immutable.decode after).any fun b =>
      decide (p.key = a.key ∧ q.key = b.key ∧ b.main = a.main ∧ b.leaves = a.leaves)

-- Relocate the entire transaction and check both release links.
def bound (hash : Opt.Release.Measure) (l : Link) (p : Proposal) (src : List Nat) :
    Option Opt.Release.Receipt := do
  let arch ← [Opt.Release.Platform.web,.linux].find? (fun t => decide (t.name = octets l.platform))
  let m ← V31.decodeModule src
  let roster ← Opt.Release.inventory m [(m.entry,octets l.symbol)]
  guard (m.abi != .library || viewLink src p.bytes l.original l.candidate)
  Opt.Release.replay hash roster m.target arch p.rows src p.bytes l.original l.candidate

theorem bound_checked {hash : Opt.Release.Measure} (h : bound hash l p src = some pin) :
    ∃ arch m roster, arch.name = octets l.platform ∧ Generic.V31.decodeModule src = some m ∧
      Opt.Release.inventory m [(m.entry,octets l.symbol)] = some roster ∧
      Opt.Release.check hash pin roster m.target arch p.rows src p.bytes l.original l.candidate ∧
      (m.abi = .library → viewLink src p.bytes l.original l.candidate = true) := by
  obtain ⟨arch,target,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,wire,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨roster,selected,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,views,pass⟩ := Option.bind_eq_some_iff.mp rest
  have hit := List.find?_some target
  refine ⟨arch,m,roster,of_decide_eq_true hit,wire,selected,decide_eq_true pass,?_⟩
  intro lib
  simp [guard,lib] at views
  exact views

-- Scalar and loop paths retain the 128-step depth limit. The v33 traversal
-- also charges both children and repeated joins to one work counter per
-- image. Direct references can branch on domain checks before the body.
private def walkBudget (recursive : Bool) (directReference := false) :=
  if recursive then 128 else if directReference then 512 else 256

-- Legacy standalone graph checking has been removed in favor of
-- OathKernel proof-graph replay (`OathKernel.Dependent.replay` / `G 03`).
def checkedGraph (_ : Graph) : Except String (PLift (∃ D, Generic.Checked (Graph.statements []) D)) :=
  .error "legacy graph format removed; use OathKernel proof-graph replay"

private def inspectReader (p : Selection) (manifest : String) (g : Graph) (src : List Nat) :
    Except String Reader := do
  let target := octets p.platform
  let choice ← select p (← manifestJson manifest) g
  let some image := Generic.V31.decodeModule src | throw "BIR decode"
  unless plainEntry image do throw "entry ownership"
  let some sig := Generic.Entry.select image (octets p.entry) | throw "entry signature"
  let recursive := Generic.Recursion.libraries g
  unless sig.target == target &&
      Pin.verify choice.specification choice.request p.hash {wire := src,budget := walkBudget recursive} g do
    throw "oath hash, BIR, platform or original roots"
  unless sig.abi == .report || sig.abi == .library do throw "unexpected program entry"
  return ⟨image,false⟩

def inspect (p : Selection) (manifest : String) (g : Graph) (src : List Nat)
    (sites : List Site) (candidate : Option (List Nat) := none) : Except String (Option Proposal) := do
  proposal (← inspectReader p manifest g src) src sites candidate

abbrev referenceHash := Pin.referenceHash

def coversExport (c : Reference.Request) (m : V31.Module) (budget : Nat) :=
  m.frames.length == 1 && c.input.width >= 8 && c.input != .i64 &&
    (Recursion.Side.select m c.implementation budget).any fun a =>
      Recursion.Prefix.accepts c.interval c.input a.prefixOf

private def directReader (hash platform refName name : String) (d : Reference.Interval) (w : Nat)
    (g : Graph) (ref src : List Nat) : Except String Reader := do
  let some a := Generic.V31.decodeModule ref | throw "reference decode"
  let some b := Generic.V31.decodeModule src | throw "implementation decode"
  unless plainEntry a && plainEntry b do throw "entry ownership"
  let some l := Generic.Entry.select a (octets refName) | throw "reference signature"
  let some r := Generic.Entry.select b (octets name) | throw "implementation signature"
  unless l.abi == .report && r.abi == .report && l.target == octets platform && l.target == r.target do
    throw "reference ABI or platform"
  let recursive := Generic.Recursion.Direct.libraries g
  let budget := walkBudget recursive true
  let [⟨_,.number arg⟩] := l.inputs | throw "expected a unary reference"
  let some t := Generic.Scalar.integer arg | throw "reference input width"
  let u ← match l.result with
    | .boolean => pure Ty.bool
    | .number ret => do
      let some u := Generic.Scalar.integer ret | throw "reference result width"
      pure u
    | _ => throw "reference result"
  let c : Reference.Request := ⟨octets refName,octets name,t,u,d,w⟩
  let request : Generic.Selection := ⟨.reference,.words [t] u [w],none,some d⟩
  unless Pin.verify (.reference c ref) request hash {wire := src, other := ref, budget} g do
    throw "reference oath hash, BIR or original roots"
  return ⟨b,coversExport c b budget⟩

def direct (hash platform refName name : String) (d : Reference.Interval) (w : Nat)
    (g : Graph) (ref src : List Nat) (sites : List Site) (candidate : Option (List Nat) := none) :
    Except String (Option Proposal) := do
  proposal (← directReader hash platform refName name d w g ref src) src sites candidate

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
  let some (a,p) := Immutable.source src | throw "Library decode"
  let ts := p.main.params
  unless (ts.map (fun t => match t with | .view (some n) => n | _ => 0)).sum ≤ 1048576 do
    throw "oversized fixed array admission"
  let some xs := ts.mapM zeroArg | throw "expected read-only arguments"
  let req := Generic.Immutable.Request.mk (octets name) (leaf.map octets) xs
  let request : Generic.Selection := {purpose := .total,arguments := .views xs}
  unless a.target == octets platform && Pin.verify (.total req) request "" {wire := src,budget := 128} g do
    throw "BIR, platform or original roots"
  return ⟨a,true⟩

def total (platform name : String) (leaf : Option String) (g : Graph) (src : List Nat)
    (sites : List Site) (candidate : Option (List Nat) := none) : Except String (Option Proposal) := do
  proposal (← totalReader platform name leaf g src) src sites candidate

-- Compact proof-bearing images (including each side of a release)
-- must fit both the Report and immutable Library readers. A safety or
-- descriptor image can contain the runtime and uses V31.maxWireBytes.
def compactLimit : Nat := 65536

def measurement (bytes : List Nat) :=
  (sha256 (ByteArray.mk (bytes.map Nat.toUInt8).toArray)).data.toList.map UInt8.toNat

private def coordinates : List String → Option (List Site × List String)
  | "--opt" :: coord :: more => do
    let ["0",b,j] := coord.splitOn "." | none
    let site := Site.mk 0 (← b.toNat?) (← j.toNat?)
    guard (coord = s!"0.{site.block}.{site.pc}")
    let (sites,rest) ← coordinates more
    return (site::sites,rest)
  | rest => some ([],rest)

private def read (path : String) : IO (List Nat) := do
  return (← Files.readFile path compactLimit).data.toList.map UInt8.toNat

private def hex (bytes : List Nat) := Pin.hex (ByteArray.mk (bytes.map Nat.toUInt8).toArray)

private def digest (bytes : List Nat) := hex (measurement bytes)

private def files (oks okp bir entry platform detail : String) (tail : List String)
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
  let (s,p) ← Files.graphFiles oks okp
  let src ← read bir
  let dst ← candidate.mapM read
  let result := do
    let some expected := KernelWire.decodeOKS1 s.data.toList
      | throw "invalid OKS1 statement graph"
    let some (g, _) := KernelWire.replayOKP1 OathKernel.GraphCheck.workCap p.data.toList (some expected)
      | throw "invalid OKP1 proof graph, codec stream, statement binding or residual obligation"
    let prop ← proposal (← verify g src) src sites dst
    let receipt ← link.mapM fun l => do
      let some batch := prop | throw "release without edits"
      unless batch.coversExport do throw "uncovered export"
      let some pin := bound measurement l batch src | throw "release link correspondence"
      pure (l,pin)
    pure (prop,receipt)
  match result with
  | .error msg =>
    IO.eprintln s!"REJECTED (BIR): {msg}"
    return 1
  | .ok (prop,receipt) =>
    IO.println s!"CHECKED BIR {entry} {platform} {detail} original SHA-256 {digest src}"
    if let some batch := prop then
      let hash := digest batch.bytes
      for row in batch.rows do
        let k := row.site
        IO.println s!"O1 {k.definition}.{k.block}.{k.pc} bytes {row.fields.map (·.first)} candidate SHA-256 {hash}"
    if let some (l,pin) := receipt then
      IO.println s!"Library correspondence {l.platform} {l.symbol} {hex pin.original} {hex pin.candidate} (all represented inputs)"
    return 0

private def withLeaf (tail : List String) :=
  match tail with
  | "--leaf" :: name :: rest => (some name,rest)
  | _ => (none,tail)

def run (args : List String) : IO UInt32 := do
  let pinFile :: proofFile :: bir :: manifest :: expect :: hash :: "--entry" :: entry ::
      "--platform" :: platform :: "--spec-module" :: segment :: tail := args | return 2
  unless expect == "--expect-oath" do return 2
  let some i := segment.toNat? | return 2
  let (leaf,tail) := withLeaf tail
  let some text := String.fromUTF8? (← Oath.BIR.Files.readFile manifest 16384)
    | throw (IO.userError "expected UTF-8 manifest")
  files pinFile proofFile bir entry platform s!"oath hash {hash}" tail (inspectReader ⟨hash,platform,entry,leaf,i⟩ text)

def runDirect (args : List String) : IO UInt32 := do
  let pinFile :: proofFile :: _ :: bir :: expect :: hash :: "--reference-entry" :: left :: "--entry" :: entry ::
      "--platform" :: platform :: "--domain" :: bounds :: "--witness" :: w :: tail := args | return 2
  unless expect == "--expect-oath" do return 2
  let [lo,hi] := bounds.splitOn ":" | return 2
  let some a := lo.toNat? | return 2
  let some b := hi.toNat? | return 2
  let some x := w.toNat? | return 2
  unless a ≤ x && x ≤ b && b < 2^64 do return 2
  files pinFile proofFile bir entry platform s!"reference {left} oath hash {hash}" tail
    (fun g => directReader hash platform left entry ⟨a,b⟩ x g [])

def runTotal (args : List String) : IO UInt32 := do
  let pinFile :: proofFile :: bir :: "--entry" :: entry :: "--platform" :: platform :: tail := args | return 2
  let (leaf,tail) := withLeaf tail
  files pinFile proofFile bir entry platform "all represented inputs" tail (totalReader platform entry leaf)

end Oath.BIR.Validate
