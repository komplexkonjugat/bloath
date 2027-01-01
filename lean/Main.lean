import Oath.BIR.Standalone
import Oath.BIR.Generic.SafetyAuthorization
import Oath.BIR.KernelWire
import Oath.X64.Replay.Validate
import Oath.Wasm.Replay.Validate
import OathKernel.Cert
import OathKernel.Codec
import OathKernel.Replay

open Oath

private def safetySite (text : String) : Option BIR.Generic.Site := do
  let [d,b,i] := text.splitOn "." | none
  let site := BIR.Generic.Site.mk (← d.toNat?) (← b.toNat?) (← i.toNat?)
  guard (text = s!"{site.definition}.{site.block}.{site.pc}")
  return site

-- The original and entry are consumer inputs. Only the checked selection
-- has a replacement image. Mixed frames require a second, read-only plan.
private def replaySafety (bir plan entry : String) (options : List String) : IO UInt32 := do
  let (edited,rest) := match options with
    | "--edited" :: path :: more => (some path,more)
    | _ => (none,options)
  let (inferred,sites) := match rest with
    | "--inferred" :: path :: more => (some path,more)
    | _ => (none,rest)
  let some targets := sites.mapM safetySite | return 2
  -- A linked Vec image may include the runtime closure. Use the existing
  -- v33 envelope limit for that input; the candidate keeps its own limit.
  let original ← BIR.Files.readFile bir BIR.Generic.V31.maxWireBytes
  let candidate ← BIR.Files.readFile plan
  let other ← inferred.mapM fun path => do
    return (← BIR.Files.readFile path).data.toList.map UInt8.toNat
  let src := original.data.toList.map UInt8.toNat
  let dst ← match edited with
    | some path => (fun b => b.data.toList.map UInt8.toNat) <$> BIR.Files.readFile path BIR.Generic.V31.maxWireBytes
    | none => pure src
  if BIR.Generic.Safety.replay (entry.toUTF8.data.toList.map UInt8.toNat) src dst
      ⟨candidate.data.toList.map UInt8.toNat,other⟩ targets then
    IO.println s!"CHECKED safety plan {bir}: {String.intercalate ", " sites}"
    return 0
  IO.eprintln "REJECTED (safety plan): invalid entry, original, plan, guard selection or edit"
  return 1

private def toBytes (b : ByteArray) : OathKernel.Bytes := b.data.toList

private def replayProofGraph (pinPath proofPath : String) (fuel : Nat) : IO UInt32 := do
  let pinRaw ← BIR.Files.readFile pinPath OathKernel.GraphCheck.byteCap
  let proofRaw ← BIR.Files.readFile proofPath (OathKernel.GraphCheck.byteCap - pinRaw.size)
  let some (pin, proof) := BIR.KernelWire.expandStreams fuel (toBytes pinRaw, toBytes proofRaw) | do
    IO.eprintln "REJECTED (proof graph): invalid G 03 / Codec C/D stream or budget"
    return 1
  match OathKernel.GraphCheck.checkGraph fuel pin proof with
  | none =>
    IO.eprintln "REJECTED (proof graph): invalid G 03 pin, payload or budget"
    return 1
  | some e =>
    if e.residual.isEmpty then
      IO.println s!"CHECKED {pinPath}: {e.reg.net.size} frames, {e.state.batch.ticks} ticks, residual 0"
      return 0
    IO.eprintln s!"REJECTED (proof graph): {e.residual.length} residual obligation(s)"
    return 1

private def replayCompact (pinPath leftPath rightPath : String) (fuel : Nat) : IO UInt32 := do
  let pin ← BIR.Files.readFile pinPath OathKernel.GraphCheck.byteCap
  let left ← BIR.Files.readFile leftPath OathKernel.GraphCheck.byteCap
  let right ← BIR.Files.readFile rightPath OathKernel.GraphCheck.byteCap
  match OathKernel.Codec.checkCompact .D fuel (toBytes pin) (toBytes left,toBytes right) with
  | none =>
    IO.eprintln "REJECTED (compact proof graph): invalid streams, pin or budget"
    return 1
  | some e =>
    if e.residual.isEmpty then
      IO.println s!"CHECKED compact {pinPath}: {e.reg.net.size} frames, {e.state.batch.ticks} ticks, residual 0"
      return 0
    IO.eprintln s!"REJECTED (compact proof graph): {e.residual.length} residual obligation(s)"
    return 1

private def replayOkp (certPath : String) (fuel : Nat) : IO UInt32 := do
  let raw ← BIR.Files.readFile certPath BIR.KernelWire.maxOkpBytes
  match BIR.KernelWire.replayOKP1 fuel (toBytes raw) with
  | none =>
    IO.eprintln "REJECTED (OKP1): invalid certificate, codec stream, statement recovery, budget or residual obligation"
    return 1
  | some (g, e) =>
    IO.println s!"CHECKED OKP1 {certPath}: {g.length} modules, {e.reg.net.size} frames, {e.state.batch.ticks} ticks, residual 0"
    return 0

private def checkOkc (certPath : String) : IO UInt32 := do
  let raw ← BIR.Files.readFile certPath BIR.KernelWire.maxOkcBytes
  match BIR.KernelWire.checkOKC1 OathKernel.GraphCheck.workCap (toBytes raw) with
  | none =>
    IO.eprintln "REJECTED (OKC1): invalid certificate framing, digest, codec D stream, proof graph or nonzero residual"
    return 1
  | some (c, e) =>
    IO.println s!"CHECKED OKC1 {certPath}: {e.reg.net.size} frames, {e.state.batch.ticks} ticks, residual 0, compact ({c.compact.1.length}, {c.compact.2.length}) bytes"
    return 0

namespace GroundReplay
open Lean (Json)
open Oath.Source (bytes)

private def word (t : BIR.Ty) := if t = .i64 then "i64" else s!"u{t.width}"

private def signature (m : BIR.Generic.V31.Module) (name : List Nat) : Option (BIR.Ty × BIR.Ty) := do
  guard (BIR.Validate.plainEntry m && m.abi == .report && m.target == BIR.Opt.Release.Platform.linux.name)
  let s ← BIR.Generic.Entry.select m name
  let [⟨_,.number x⟩] := s.inputs | none
  let .number y := s.result | none
  return (← BIR.Generic.Scalar.integer x,← BIR.Generic.Scalar.integer y)

-- Blood writes a tab as \t; Lean's JSON printer uses \u0009. Split the
-- decoded text so that literal backslashes are still escaped exactly once.
private def quoted (s : String) :=
  "\"" ++ String.intercalate "\\t" ((s.splitOn "\t").map fun part => Json.escape part) ++ "\""

private def file (path text : String) :=
  "{\"path\":" ++ quoted path ++ ",\"text\":" ++ quoted text ++ "}"

private def validPath (path : String) :=
  path.utf8ByteSize ≤ 1024 && !path.contains '\\' && !path.contains ':' && !path.contains '\x00' &&
    (path.splitOn "/").all fun p => !p.isEmpty && p != "." && p != ".." && p.utf8ByteSize ≤ 255

-- The package reader takes an already selected source closure. Support
-- one literal unloaded baseline in the root manifest. Keep the original
-- descriptor in both pins and all measurements; only the source stage
-- consumes the remaining fields, including the original FFI declaration.
private def unloaded (s : Source.Selection) : Option (String × Source.Selection) := do
  let [("package.blood",raw)] := s.descriptors | none
  let stream ← Source.lex raw
  let .package (.construct _ fields none) ← Source.parseTokens stream | none
  let .array [.literal name] ← fields.lookup (bytes "unloaded") | none
  let [key] := stream.tokens.filter (·.is "unloaded") | none
  let _::colon::left::lit::right::rest := stream.tokens.dropWhile (·.start != key.start) | none
  guard (colon.is ":" && left.is "[" && lit.text == name && right.is "]" && lit.kind == .string)
  let path ← String.fromUTF8? ⟨(name.drop 1 |>.dropLast |>.map Nat.toUInt8).toArray⟩
  guard (validPath path && path.endsWith ".blood" && path != "package.blood" &&
    path.toList.all (fun c => c.isAlphanum || "._-/".contains c) &&
    !s.sources.any (fun src => src.1 == path))
  let stop := if rest.head?.any (·.is ",") then (rest.headD right).stop else right.stop
  let manifest := raw.take key.start ++ raw.drop stop
  return (path,{s with descriptors := [("package.blood",manifest)]})

private def loaded (s : Source.Selection) :=
  ((unloaded s).map Prod.snd).getD s

-- These are snapshot data only. Neither paths nor text select files or
-- supply evidence to the checker. Rebuild every object in wire order.
private def metadata (entry : Json) : Except String String := do
  let proofs ← entry.getObjValAs? (List Json) "proofs"
  let attachment ← entry.getObjValAs? String "attachment"
  unless proofs.length ≤ 32 do throw "too many locked proofs"
  let mut seen := []
  let mut files := []
  for proof in proofs do
    let path ← proof.getObjValAs? String "path"
    let text ← proof.getObjValAs? String "text"
    unless validPath path && !path.contains '/' && path.endsWith ".proof" && !seen.contains path do
      throw "locked proof path"
    seen := path :: seen
    files := file path text :: files
  unless (if seen.isEmpty then attachment.isEmpty else seen.contains attachment) do
    throw "locked attachment"
  return ",\"proofs\":[" ++ String.intercalate "," files.reverse ++ "],\"attachment\":" ++ quoted attachment

-- A standalone v1 baseline has its own entry and no package descriptors,
-- even when the implementing function belongs to a package.
private def locked (snapshot hash fn : String) (source : Source.Selection)
    (reference original : List Nat)
    (check : Source.Selection → List Nat → List Nat → Bool)
    (start : Nat → Nat → Nat → BIR.Generic.Config) : Except String BIR.Reference.Request := do
  let entry : Source.Symbol := ⟨[],(fn.splitOn ".").map bytes⟩
  let refName := Source.Scalar.linkedName entry
  let name := Source.Scalar.linkedName source.entry
  let some m := BIR.Generic.V31.decodeModule reference | throw "baseline BIR"
  let some (x,y) := signature m refName | throw "reference signature"
  unless ((BIR.Generic.V31.decodeModule original).bind (signature · name)) == some (x,y) do
    throw "implementation signature"
  let [_,tail] := snapshot.splitOn "\"entries\":" | throw "lock entries"
  let [body,_] := tail.splitOn ",\"checksum\":" | throw "lock checksum"
  let checksum := BIR.Pin.hex (sha256 ("oath.lock.v1\n" ++ body).toUTF8)
  unless snapshot == "{\"version\":1,\"entries\":" ++ body ++ ",\"checksum\":\"" ++ checksum ++ "\"}\n" do
    throw "invalid oath.lock"
  -- Bound nesting and numeric tokens, admitting the one Boolean field.
  -- A global replacement would corrupt an escaped tab followed by "rue".
  let _ ← BIR.Validate.manifestJson (body.replace "\"standalone\":true" "\"standalone\":1") 6
  let [item] := (← (← Json.parse body).getArr?).toList | throw "expected one locked function"
  let sig ← item.getObjVal? "signature"
  let domain ← sig.getObjVal? "domain"
  let lo ← domain.getObjValAs? Nat "lo"
  let hi ← domain.getObjValAs? Nat "hi"
  let [w] ← sig.getObjValAs? (List Nat) "witness" | throw "witness"
  let value ← sig.getObjValAs? Nat "value"
  let label ← sig.getObjValAs? String "bir"
  let [base] ← item.getObjValAs? (List Json) "baseline" | throw "standalone baseline"
  let path ← base.getObjValAs? String "path"
  let src ← base.getObjValAs? String "text"
  let expected := "[{\"function\":" ++ quoted fn ++ ",\"source\":" ++ quoted path ++
    ",\"standalone\":true,\"signature\":{\"model\":\"oath-bir-v4\",\"mode\":\"reference\",\"target\":" ++
    quoted fn ++ ",\"platform\":\"x86_64-unknown-linux-gnu\",\"inputs\":[" ++ quoted (word x) ++
    "],\"result\":" ++ quoted (word y) ++ ",\"domain\":{\"lo\":" ++ toString lo ++
    ",\"hi\":" ++ toString hi ++ "},\"witness\":[" ++ toString w ++ "],\"value\":" ++
    toString value ++ ",\"bir\":" ++ quoted label ++ ",\"oath_hash\":" ++ quoted hash ++
    ",\"claim\":" ++ quoted hash ++ "},\"baseline\":[" ++ file path src ++ "]" ++ (← metadata item) ++ "}]"
  unless body == expected && validPath path && path.endsWith ".blood" && label.length == 64 &&
      label.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do throw "lock signature"
  if let some (excluded,_) := unloaded source then
    unless excluded == path do throw "unloaded baseline"
  let baseline : Source.Selection := ⟨.linux64,entry,[],[(path,bytes src)]⟩
  unless check baseline reference [x.width] do throw "baseline source"
  unless BIR.Generic.OCV.run m.image.code 512 (start m.entry x.width w) == some (.normal value) do
    throw "baseline admission"
  let request : BIR.Reference.Request := ⟨refName,name,x,y,⟨lo,hi⟩,w⟩
  unless BIR.Pin.referenceHash request reference == hash do throw "reference oath hash"
  return request

end GroundReplay

/- Independently selected directories. Each contains selection, toolchain,
   source.0 ... source.N, original.bir, edited.bir, batch, release.bir,
   optimized.bir, installation and entry.so. A structural retry can retain
   declined.so for replay. A reference also pins oath.lock, oath.hash,
   reference.bir and statements.oks. Only the second directory supplies
   proof.okp or safety.plan (and inferred.plan for a mixed inventory).
   No file name is taken from the source closure or the proof. -/
namespace NativeReplay
open Oath.X64.Replay

private def packageStage (reader : SourceStage) : SourceStage where
  check s := reader.check (GroundReplay.loaded s)
  denotes s := reader.denotes (GroundReplay.loaded s)
  sound ok read := reader.sound ok read

private def raw (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩

private def graph : Reader where
  referenceHash := BIR.Pin.referenceHash
  decode statements proof := do
    let expected ← BIR.KernelWire.decodeOKS1 (statements.map Nat.toUInt8)
    let (⟨g, hok⟩, _) ← BIR.KernelWire.replayOKP1Checked OathKernel.GraphCheck.workCap
      (proof.map Nat.toUInt8) (some expected)
    return ⟨g, Oath.Graph.statements g, BIR.KernelWire.checked_of_graphDerivable hok⟩

private def regular (path : System.FilePath) (limit := BIR.Files.maxBytes) : IO ByteArray := do
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError s!"expected file: {path}")
  BIR.Files.readFile path limit

private def data (path : System.FilePath) (limit := BIR.Files.maxBytes) : IO (List Nat) := do
  return (← regular path limit).data.toList.map UInt8.toNat

private def text (path : System.FilePath) (limit := 16384) : IO String := do
  let some s := String.fromUTF8? (← regular path limit) | throw (IO.userError "expected UTF-8")
  return s

private def lines (path : System.FilePath) : IO (List String) := do
  let s ← text path
  if s.isEmpty then return []
  unless s.endsWith "\n" do throw (IO.userError s!"missing newline: {path}")
  return (s.splitOn "\n").dropLast

private def pair (dir : System.FilePath) (before after : String) (sites : List BIR.Generic.Site) :
    IO Ground.GroundGate.Pair := do
  let a ← data (dir / before) BIR.Files.maxGraphBytes
  let b ← data (dir / after) BIR.Files.maxGraphBytes
  let some m := BIR.Generic.V31.decodeModule a | throw (IO.userError before)
  let some rs := sites.mapM (fun k => do
      let i ← BIR.Generic.fetch m.image.code k
      let .guard c .checked := i.action | none
      return BIR.Generic.Batch.Request.mk k i.frame c i.origin i.fields)
    | throw (IO.userError "batch site")
  return ⟨a,b,rs⟩

private def lock (snapshot hash fn : String) (source : Source.Selection)
    (reference original statements : List Nat) : Except String Lock := do
  let r ← GroundReplay.locked snapshot hash fn source reference original
    (fun s b ws => scalar.check s b ws || control.check s b ws)
    (fun id width w => start id [width] (fun _ => w))
  return ⟨octets snapshot,hash,statements,reference,r.input,r.result,r.interval,r.witness⟩

-- selection is newline-terminated, one field per line: profile, source
-- validator (scalar/control/numeric/compose), [package:]namespace.function, export, comma-separated bit
-- widths, route, authority, then ordered logical source file names.
private def bundle (dir : System.FilePath) (evidence : Bool) : IO (List String × Pin × Option Witness) := do
  unless (← dir.symlinkMetadata).type == .dir do throw (IO.userError "bundle directory")
  let files := (← dir.readDir).toList.map (·.fileName)
  let selection ← lines (dir / "selection")
  let "native-ground-v1"::kind::entry::symbol::bits::route::mode::names := selection
    | throw (IO.userError "selection")
  let (pkg,fn) ← match entry.splitOn ":" with
    | [fn] => pure ("",fn)
    | [p,fn] => pure (p,fn)
    | _ => throw (IO.userError "entry")
  let some widths := (if bits.isEmpty then [] else bits.splitOn ",").mapM String.toNat?
    | throw (IO.userError "argument widths")
  unless (kind == "compose" || (stage kind).isSome) && widths.length ≤ 64 && widths.all ([8,16,32,64].contains ·) &&
      bits == String.intercalate "," (widths.map toString) && !names.isEmpty && names.length ≤ 512 &&
      names.all (·.endsWith ".blood") && names.eraseDups.length == names.length do
    throw (IO.userError "source closure or ABI")
  let tag ← match route with
    | "llvm" => pure Ground.GroundGate.Route.llvm
    | "structural" => pure Ground.GroundGate.Route.structural
    | _ => throw (IO.userError "native route")
  let paths := (List.range names.length).map fun i => s!"source.{i}"
  let mut expected := ["selection","toolchain","original.bir","edited.bir","batch","release.bir",
    "optimized.bir","installation","entry.so"] ++ paths
  let mut left := BIR.Files.maxGraphBytes
  let mut src := []
  for (name,path) in names.zip paths do
    let b ← data (dir / path) (min left 262144)
    left := left - b.length
    src := (name,b) :: src
  let (descs,sources) := src.reverse.partition fun (n,_) => n == "package.blood" || n.endsWith "/package.blood"
  let mut manifest := []
  if pkg.isEmpty && !descs.isEmpty then
    let [("package.blood",b)] := descs | throw (IO.userError "standalone manifest")
    manifest := b
  let source : Source.Selection := ⟨.linux64,⟨octets pkg,(fn.splitOn ".").map octets⟩,
    if pkg.isEmpty then [] else descs,sources⟩
  let some sites := (← lines (dir / "batch")).mapM safetySite | throw (IO.userError "batch")
  let v ← pair dir "original.bir" "edited.bir" sites
  let r ← pair dir "release.bir" "optimized.bir" sites
  let mut claim := none
  let mut w := none
  match mode with
  | "reference" =>
    expected := ["oath.lock","oath.hash","reference.bir","statements.oks"] ++ expected
    let statements ← data (dir / "statements.oks") BIR.Files.maxGraphBytes
    claim := some (← IO.ofExcept (lock (← text (dir / "oath.lock") 8388608)
      (← text (dir / "oath.hash") 64) fn source (← data (dir / "reference.bir") BIR.Validate.compactLimit)
      v.original statements))
    if evidence then
      expected := "proof.okp" :: expected
      w := some (Witness.graph (← data (dir / "proof.okp") (BIR.Files.maxGraphBytes - statements.length)))
  | "safety" =>
    if evidence then
      expected := "safety.plan" :: expected
      let mut inferred := none
      if files.contains "inferred.plan" then
        expected := "inferred.plan" :: expected
        inferred := some (← data (dir / "inferred.plan"))
      w := some (Witness.safety ⟨← data (dir / "safety.plan"),inferred⟩)
  | _ => throw (IO.userError "authorization")
  let mut declined := none
  if files.contains "declined.so" then
    expected := "declined.so" :: expected
    declined := some (← regular (dir / "declined.so") 16777216).data
  unless files.length == expected.length && expected.all files.contains do
    throw (IO.userError "incomplete or unexpected file inventory")
  let p : Pin := ⟨source,manifest,symbol,widths,← data (dir / "toolchain"),claim,⟨v,r⟩,
    ← data (dir / "installation"),tag,(← regular (dir / "entry.so") 16777216).data,declined⟩
  return (selection,p,w)

private def row (line : String) : Option (Nat × Nat) := do
  let [addr,len] := line.splitOn ":" | none
  let a ← addr.toNat?
  let n ← len.toNat?
  guard (line == s!"{a}:{n}")
  return (a,n)

def run (args : List String) : IO UInt32 := do
  try
    let pin::candidate::opts := args | throw (IO.userError "expected PIN_DIR BUNDLE_DIR")
    let (cached,rest) := match opts with
      | "--cached"::more => (true,more)
      | _ => (false,opts)
    let idx ← match rest with
      | [] => pure none
      | ["--sidecar",file] => do
        let some rows := (← lines file).mapM row | throw (IO.userError "invalid sidecar")
        pure (some rows)
      | _ => throw (IO.userError "expected [--cached] [--sidecar FILE]")
    let (header,p,_) ← bundle pin false
    let (other,q,some witness) ← bundle candidate true | throw (IO.userError "missing witness")
    let some kind := header[1]? | throw (IO.userError "source validator")
    let digest := fun bytes => (sha256 ⟨bytes⟩).data.toList.map UInt8.toNat
    unless header == other && (if p.lock.isSome && !p.source.entry.package.isEmpty then
        (if kind == "compose" then some composed else stage kind).any fun reader =>
          X64.Replay.check (packageStage reader) graph digest p q witness idx
      else if kind == "compose" then
        X64.Replay.check composed graph digest p q witness idx
      else X64.Replay.replay kind graph digest p q witness idx) do
      throw (IO.userError "subject, witness, translation or installation mismatch")
    let route := if p.route = .llvm then "llvm" else "structural"
    IO.println s!"CHECKED native-ground {p.symbol} {route} {if cached then "cached" else "fresh"}"
    return 0
  catch e =>
    IO.eprintln s!"REJECTED (native-ground): {e}"
    return 1

end NativeReplay

/- The consumer and the delivery each contain selection, toolchain,
   installation, source.0 ... source.N, original.bir, edited.bir, batch,
   release.bir, optimized.bir, baseline.wasm, entry.wasm and optionally
   declined.wasm. A reference adds oath.lock, oath.hash, reference.bir
   and statements.oks. The delivery alone supplies proof.okp or safety.plan
   (plus inferred.plan for a mixed inventory), and digests: concatenated
   SHA-256 values in Pin.measure order. Cached replay reads the same data.
   The optional sidecar contains "function-index:type-index:op-count\n". -/
namespace WasmReplay
open Oath.Wasm.Replay

private def packageStage (reader : SourceStage) : SourceStage where
  check s := reader.check (GroundReplay.loaded s)
  denotes s := reader.denotes (GroundReplay.loaded s)
  sound ok read := reader.sound ok read

private def raw (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩

private def graph : Reader where
  referenceHash := BIR.Pin.referenceHash
  decode statements proof := do
    let expected ← BIR.KernelWire.decodeOKS1 (statements.map Nat.toUInt8)
    let (⟨g, hok⟩, _) ← BIR.KernelWire.replayOKP1Checked OathKernel.GraphCheck.workCap
      (proof.map Nat.toUInt8) (some expected)
    return ⟨g, Oath.Graph.statements g, BIR.KernelWire.checked_of_graphDerivable hok⟩

private def regular (path : System.FilePath) (limit := BIR.Files.maxBytes) : IO ByteArray := do
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError s!"expected file: {path}")
  BIR.Files.readFile path limit

private def data (path : System.FilePath) (limit := BIR.Files.maxBytes) : IO Wasm.Bytes := do
  return (← regular path limit).data.toList.map UInt8.toNat

private def text (path : System.FilePath) (limit := 16384) : IO String := do
  let some s := String.fromUTF8? (← regular path limit) | throw (IO.userError "expected UTF-8")
  return s

private def pair (dir : System.FilePath) (before after : String) (sites : List BIR.Generic.Site) :
    IO Ground.GroundGate.Pair := do
  let a ← data (dir / before) BIR.Files.maxGraphBytes
  let b ← data (dir / after) BIR.Files.maxGraphBytes
  let some m := BIR.Generic.V31.decodeModule a | throw (IO.userError before)
  let some rs := sites.mapM (fun k => do
      let i ← BIR.Generic.fetch m.image.code k
      let .guard c .checked := i.action | none
      return BIR.Generic.Batch.Request.mk k i.frame c i.origin i.fields)
    | throw (IO.userError "batch site")
  return ⟨a,b,rs⟩

private def lock (snapshot hash fn : String) (source : Source.Selection)
    (reference original statements : Wasm.Bytes) : Except String Lock := do
  let r ← GroundReplay.locked snapshot hash fn source reference original
    (fun s b ws => scalar.check s b ws || control.check s b ws)
    (fun id _ w => Call.start ⟨[w],.contract⟩ id)
  return ⟨octets snapshot,hash,statements,reference,r.input,r.result,r.interval,r.witness⟩

-- selection: profile, source validator (including compose), [package:]namespace.function,
-- export, comma-separated word widths, route, authority, descriptor
-- names then source names. Each field occupies one newline-ended line.
private def bundle (dir : System.FilePath) (delivery : Bool) : IO (String × Pin × Option Witness) := do
  unless (← dir.symlinkMetadata).type == .dir do throw (IO.userError "bundle directory")
  let files := (← dir.readDir).toList.map (·.fileName)
  let header ← text (dir / "selection")
  let "wasm-ground-v1"::kind::entry::symbol::bits::route::mode::names :=
      (header.splitOn "\n").dropLast | throw (IO.userError "selection")
  let (pkg,fn) ← match entry.splitOn ":" with
    | [fn] => pure ("",fn)
    | [pkg,fn] => pure (pkg,fn)
    | _ => throw (IO.userError "entry")
  let some widths := (if bits.isEmpty then [] else bits.splitOn ",").mapM fun token =>
      if token.length ≤ 2 then token.toNat? else none | throw (IO.userError "argument widths")
  unless (kind == "compose" || (stage kind).isSome) && widths.length ≤ 64 && widths.all ([1,8,16,32,64].contains ·) &&
      !names.isEmpty && names.length ≤ 512 && names.eraseDups.length == names.length &&
      names.all (fun n => n.endsWith ".blood" && (n.splitOn "/").all (fun t =>
        !t.isEmpty && t != "." && t != ".." && !t.contains '\\')) do
    throw (IO.userError "source closure or ABI")
  let tag ← match route with
    | "llvm" => pure Ground.GroundGate.Route.llvm
    | "structural" => pure Ground.GroundGate.Route.structural
    | _ => throw (IO.userError "Wasm route")
  let paths := (List.range names.length).map fun i => s!"source.{i}"
  let mut expected := ["selection","toolchain","original.bir","edited.bir","batch","release.bir",
    "optimized.bir","installation","baseline.wasm","entry.wasm"] ++ paths
  if delivery then expected := "digests" :: expected
  let mut left := BIR.Files.maxGraphBytes
  let mut src := []
  for (name,path) in names.zip paths do
    let b ← data (dir / path) (min left Source.maxBytes)
    left := left - b.length
    src := (name,b) :: src
  let (descs,sources) := src.reverse.partition fun (n,_) => n == "package.blood" || n.endsWith "/package.blood"
  let source : Source.Selection := ⟨.linux64,⟨octets pkg,(fn.splitOn ".").map octets⟩,descs,sources⟩
  let batch ← text (dir / "batch")
  let some sites := (batch.splitOn "\n").dropLast.mapM safetySite | throw (IO.userError "batch")
  let v ← pair dir "original.bir" "edited.bir" sites
  let r ← pair dir "release.bir" "optimized.bir" sites
  let mut claim := none
  let mut w := none
  match mode with
  | "reference" =>
    expected := ["oath.lock","oath.hash","reference.bir","statements.oks"] ++ expected
    let statements ← data (dir / "statements.oks") BIR.Files.maxGraphBytes
    claim := some (← IO.ofExcept (lock (← text (dir / "oath.lock") 8388608)
      (← text (dir / "oath.hash") 64) fn source (← data (dir / "reference.bir") BIR.Validate.compactLimit)
      v.original statements))
    if delivery then
      expected := "proof.okp" :: expected
      w := some (Witness.graph (← data (dir / "proof.okp") (BIR.Files.maxGraphBytes - statements.length)))
  | "safety" =>
    if delivery then
      expected := "safety.plan" :: expected
      let mut inferred := none
      if files.contains "inferred.plan" then
        expected := "inferred.plan" :: expected
        inferred := some (← data (dir / "inferred.plan"))
      w := some (Witness.safety ⟨← data (dir / "safety.plan"),inferred⟩)
  | _ => throw (IO.userError "authorization")
  let mut declined := none
  if files.contains "declined.wasm" then
    expected := "declined.wasm" :: expected
    declined := some (← data (dir / "declined.wasm") BIR.Files.maxGraphBytes)
  unless files.length == expected.length && expected.all files.contains do
    throw (IO.userError "incomplete or unexpected file inventory")
  let p : Pin := ⟨source,symbol,widths,← data (dir / "toolchain"),claim,⟨v,r⟩,
    ← data (dir / "installation"),tag,← data (dir / "baseline.wasm") BIR.Files.maxGraphBytes,
    ← data (dir / "entry.wasm") BIR.Files.maxGraphBytes,declined⟩
  unless p.selection kind == octets header && p.batch == batch do
    throw (IO.userError "noncanonical selection or batch")
  return (kind,p,w)

private def index (s : String) : Option Index := do
  let [fn,ty,size] := s.trimAscii.toString.splitOn ":" | none
  let f ← fn.toNat?
  let t ← ty.toNat?
  let n ← size.toNat?
  guard (s == s!"{f}:{t}:{n}\n")
  return (f,t,n)

def run (args : List String) : IO UInt32 := do
  try
    let pin::candidate::opts := args | throw (IO.userError "expected PIN_DIR BUNDLE_DIR")
    let (cached,rest) := match opts with
      | "--cached"::more => (true,more)
      | _ => (false,opts)
    let hint ← match rest with
      | [] => pure none
      | ["--sidecar",file] => do
        let some i := index (← text file 64) | throw (IO.userError "invalid sidecar")
        pure (some i)
      | _ => throw (IO.userError "expected [--cached] [--sidecar FILE]")
    let (kind,p,_) ← bundle pin false
    let (other,q,some w) ← bundle candidate true | throw (IO.userError "missing witness")
    let hashes ← regular (System.FilePath.mk candidate / "digests") 32768
    unless hashes.size % 32 == 0 do throw (IO.userError "digest length")
    let receipt := (List.range (hashes.size / 32)).map fun i =>
      (hashes.extract (32*i) (32*i+32)).data.toList.map UInt8.toNat
    let digest := fun bytes => (sha256 (raw bytes)).data.toList.map UInt8.toNat
    unless kind == other && (if p.lock.isSome && !p.source.entry.package.isEmpty then
        decide (receipt = p.measure kind digest) &&
          (if kind == "compose" then some composed else stage kind).any fun reader =>
            Wasm.Replay.check (packageStage reader) graph digest p q w hint
      else if kind == "compose" then
        decide (receipt = p.measure kind digest) && Wasm.Replay.check composed graph digest p q w hint
      else Wasm.Replay.replay kind graph digest p q w receipt hint) do
      throw (IO.userError "subject, digest, witness, translation or installation mismatch")
    let route := if p.route = .llvm then "llvm" else "structural"
    IO.println s!"CHECKED wasm-ground {p.symbol} {route} {if cached then "cached" else "fresh"}"
    return 0
  catch e =>
    IO.eprintln s!"REJECTED (wasm-ground): {e}"
    return 1

end WasmReplay

private def native (action : IO UInt32) : IO UInt32 := do
  try action
  catch e =>
    IO.eprintln s!"REJECTED (native replay): {e}"
    return 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--native-okp1" :: rest => return ← native (OathKernel.Replay.CLI.certificate false rest)
    | "--native-okc1" :: rest => return ← native (OathKernel.Replay.CLI.certificate true rest)
    | "--native-ocv" :: rest => return ← native (OathKernel.Replay.CLI.counter rest)
    | "--native-wasm" :: rest => return ← native (OathKernel.Replay.CLI.ground true rest)
    | "--native-x64" :: rest => return ← native (OathKernel.Replay.CLI.ground false rest)
    | "--native-ground" :: rest => return ← NativeReplay.run rest
    | "--wasm-ground" :: rest => return ← WasmReplay.run rest
    | "--ocv" :: rest =>
      let result ← BIR.Standalone.counter rest
      if result != 2 then return result
    | "--contract" :: rest =>
      let result ← BIR.Standalone.contract rest
      if result != 2 then return result
    | "--descriptor" :: rest =>
      let result ← BIR.Standalone.descriptor rest
      if result != 2 then return result
    | "--equiv" :: rest | "--swap" :: rest =>
      let result ← BIR.Standalone.pair (if args.head? == some "--swap" then .swap else .equiv) rest
      if result != 2 then return result
    | "--safety-plan" :: bir :: plan :: "--entry" :: entry :: options =>
      let result ← replaySafety bir plan entry options
      if result != 2 then return result
    | "--bir" :: rest =>
      let result ← BIR.Validate.run rest
      if result != 2 then return result
    | "--direct" :: rest =>
      let result ← BIR.Validate.runDirect rest
      if result != 2 then return result
    | "--total" :: rest =>
      let result ← BIR.Validate.runTotal rest
      if result != 2 then return result
    | ["--okc",cert] => return ← checkOkc cert
    | ["--compact",pin,left,right] => return ← replayCompact pin left right OathKernel.GraphCheck.workCap
    | ["--compact",pin,left,right,"--fuel",n] =>
      if let some fuel := n.toNat? then
        if fuel ≤ OathKernel.GraphCheck.workCap then return ← replayCompact pin left right fuel
    | [cert] => if !cert.startsWith "-" then return ← replayOkp cert OathKernel.GraphCheck.workCap
    | [cert,"--fuel",n] =>
      if !cert.startsWith "-" then
        if let some fuel := n.toNat? then
          if fuel ≤ OathKernel.GraphCheck.workCap then return ← replayOkp cert fuel
    | [pin,proof] =>
      if !pin.startsWith "-" && !proof.startsWith "-" then
        return ← replayProofGraph pin proof OathKernel.GraphCheck.workCap
    | [pin,proof,"--fuel",n] =>
      if !pin.startsWith "-" && !proof.startsWith "-" then
        if let some fuel := n.toNat? then
          if fuel ≤ OathKernel.GraphCheck.workCap then return ← replayProofGraph pin proof fuel
    | _ => pure ()
    IO.eprintln "Usage: oath-replay CERT.okp [--fuel N] (0 ≤ N ≤ 16000000)"
    IO.eprintln "       oath-replay PIN.pin PROOF.pay [--fuel N] (0 ≤ N ≤ 16000000)"
    IO.eprintln "       oath-replay --compact PIN.pin COMPACT.1 COMPACT.2 [--fuel N] (0 ≤ N ≤ 16000000)"
    IO.eprintln "       oath-replay --okc CERT.okc"
    IO.eprintln "       oath-replay {--native-okp1|--native-okc1} STATEMENTS.oks PROOF [[--scalar|--views|--point] --expect-oath HASH] [--fuel N]"
    IO.eprintln "       oath-replay {--native-okp1|--native-okc1} STATEMENTS.oks PROOF --reference REF.bir IMPL.bir --reference-entry PKG:NAME --entry PKG:NAME --domain L:H --witness N --expect-oath HASH [--fuel N]"
    IO.eprintln "       oath-replay --native-ocv FILE.ocv FILE.bir --entry PKG:NAME --platform TARGET --binding HASH --point JSON {--contract|--scalar EXPECTED|--views EXPECTED} [--fuel N] (EXPECTED = N or trap)"
    IO.eprintln "       oath-replay {--native-wasm|--native-x64} PIN_DIR BUNDLE_DIR [--structural] [--cached] [--fuel N]"
    IO.eprintln "       oath-replay --ocv FILE.ocv FILE.bir --entry PKG:NAME --platform TARGET --binding HASH --point JSON --contract"
    IO.eprintln "       oath-replay --native-ground PIN_DIR BUNDLE_DIR [--cached] [--sidecar FILE]"
    IO.eprintln "       oath-replay --wasm-ground PIN_DIR BUNDLE_DIR [--cached] [--sidecar FILE]"
    IO.eprintln "       oath-replay --safety-plan ORIGINAL.bir SAFETY.plan --entry PKG:NAME [--edited EDITED.bir] [--inferred INFERRED.plan] [DEFINITION.BLOCK.PC ...]"
    IO.eprintln "       oath-replay --bir STATEMENTS.oks PROOF.okp FILE.bir FILE.oath --expect-oath HASH --entry PKG:NAME --platform TARGET --spec-module N [--leaf PKG:NAME]"
    IO.eprintln "       oath-replay --direct STATEMENTS.oks PROOF.okp REF.bir FILE.bir --expect-oath HASH --reference-entry PKG:NAME --entry PKG:NAME --platform TARGET --domain L:H --witness N"
    IO.eprintln "       oath-replay --total STATEMENTS.oks PROOF.okp FILE.bir --entry PKG:NAME --platform TARGET [--leaf PKG:NAME]"
    IO.eprintln "       oath-replay --contract STATEMENTS.oks PROOF.okp FILE.bir CONTRACT.json --entry PKG:NAME --platform TARGET [--fuel N]"
    IO.eprintln "       oath-replay --descriptor FILE.bir --entry PKG:NAME --platform TARGET --expect-oath HASH --witness 0[,0...]"
    IO.eprintln "       oath-replay {--equiv|--swap} STATEMENTS.oks PROOF.okp LEFT.bir RIGHT.bir LEFT.oath RIGHT.oath --expect-oath HASH --left-entry PKG:NAME --right-entry PKG:NAME --platform TARGET --spec-module N [--left-leaf PKG:NAME] [--right-leaf PKG:NAME]"
    IO.eprintln "       --bir, --direct, --total: [--opt 0.BLOCK.PC ... [CANDIDATE.bir] [--release TARGET SYMBOL BEFORE.bir AFTER.bir]]"
    return 2
  catch e =>
    IO.eprintln s!"REJECTED (file): {e}"
    return 2
