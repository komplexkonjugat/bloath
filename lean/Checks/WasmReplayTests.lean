import Checks.WasmReplay
import Checks.Graph
import Checks.Arrays
import Checks.Translator
import Oath.BIR.Pin
import Oath.BIR.CheckedRoots

/- Reproduce the standalone boundary with no compiler or producer on
   PATH. The pin contains neither proofs nor plans. With the Wasm tools
   enabled, compare fresh Blood links and plans to the frozen inputs,
   then run the accepted files through WABT and Node's V8. -/
namespace Checks.Wasm.Replay
open Oath.Wasm Oath.Wasm.Replay Oath.Ground
open Oath.BIR.Generic.V31 (decodeModule)
set_option backward.match.sparseCases false

private def dir : System.FilePath := "Checks/wasmreplay"
private def binary (bs : Bytes) : ByteArray := ⟨(bs.map Nat.toUInt8).toArray⟩
private def list (b : ByteArray) := b.data.toList.map UInt8.toNat
private def digest (bs : Bytes) := list (Oath.sha256 (binary bs))
private def load (path : System.FilePath) : IO Bytes := do return list (← IO.FS.readBinFile path)
private def reader : Reader where
  referenceHash := Oath.BIR.Pin.referenceHash
  decode statements proof := do
    let .ok g := Oath.Frame.decodeGraph (binary statements) (binary proof) | none
    if h : Oath.checkGraph Oath.Graph.maxFuel g then
      return ⟨g,g.statements,by
        obtain ⟨_,_,_,_,d⟩ := Oath.checkGraph_sound _ _ h
        exact ⟨_,Oath.BIR.checked_interface d⟩⟩
    else none

private def frozen (key : String) : IO Bytes := do
  let text ← IO.FS.readFile (dir / "capture.hex")
  let [row] := (text.splitOn "\n").filter (·.startsWith (key ++ " "))
    | throw (IO.userError key)
  let [_,hex] := row.splitOn " " | throw (IO.userError key)
  return list (← unhex hex)

private def unzip (file pin : String) : IO Bytes := do
  let proc ← IO.Process.spawn {cmd := "gzip",args := #["-dc",(dir / file).toString],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require file ((← proc.wait) == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) == pin)
  return list data

private def write (root : System.FilePath) (kind : String) (p : Pin) (w : Option Witness) : IO Unit := do
  IO.FS.createDirAll root
  let put := fun (name : String) bs => IO.FS.writeBinFile (root / name) (binary bs)
  put "selection" (p.selection kind)
  put "installation" p.installation
  put "toolchain" p.toolchain
  for ((_,bs),i) in (p.source.descriptors ++ p.source.sources).zipIdx do put s!"source.{i}" bs
  put "original.bir" p.links.verified.original
  put "edited.bir" p.links.verified.candidate
  put "batch" (octets p.batch)
  put "release.bir" p.links.release.original
  put "optimized.bir" p.links.release.candidate
  put "baseline.wasm" p.baseline
  put "entry.wasm" p.file
  if let some bs := p.declined then put "declined.wasm" bs
  if let some l := p.lock then
    put "oath.lock" l.snapshot
    put "oath.hash" (octets l.hash)
    put "reference.bir" l.reference
    put "statements.ogs" l.statements
  let some proof := w | return
  put "digests" (p.measure kind digest).flatten
  match proof with
  | .graph b => put "proof.ogp" b
  | .safety plans =>
    put "safety.plan" plans.primary
    if let some b := plans.inferred then put "inferred.plan" b

private def cli (tmp : System.FilePath) (p : Pin) (cached accept : Bool) (label : String) : IO Unit := do
  let cmd := (← IO.appPath).parent.getD "." / "oath-replay"
  let args := #["--wasm-ground",(tmp / "pin").toString,(tmp / "bundle").toString] ++
    if cached then #["--cached","--sidecar",(tmp / "index").toString] else #[]
  let r ← IO.Process.output {cmd := cmd.toString,args,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
  let route := if p.route = .llvm then "llvm" else "structural"
  let expected := s!"CHECKED wasm-ground {p.symbol} {route} {if cached then "cached" else "fresh"}\n"
  require s!"{p.symbol} {label}: {r.exitCode}, {r.stdout}, {r.stderr}"
    (if accept then r.exitCode == 0 && r.stdout == expected && r.stderr.isEmpty
     else r.exitCode == 1 && r.stdout.isEmpty && r.stderr.startsWith "REJECTED (wasm-ground): ")

private def change (tmp : System.FilePath) (p : Pin) (file : String) (other : Bytes) : IO Unit := do
  let path := tmp / "bundle" / file
  let old ← IO.FS.readBinFile path
  require s!"distinct {file}" (old != binary other)
  IO.FS.writeBinFile path (binary other)
  cli tmp p false false file
  cli tmp p true false file
  IO.FS.writeBinFile path old

private def signaling := 0x7f800123

private def node (path : System.FilePath) (symbol : String) (route : GroundGate.Route)
    (args : List Nat) : IO Nat := do
  discard <| IO.Process.run {cmd := "wasm-validate",args := #[path.toString]}
  let script := "
const [file, name, abi, ns] = process.argv.slice(1);
const mod = new WebAssembly.Module(require('fs').readFileSync(file));
const exports = new WebAssembly.Instance(mod).exports;
const args = JSON.parse(ns);
const x = exports[name](...(abi === 'raw' ? args.map(BigInt) : args));
console.log(Number(x) >>> 0);"
  let abi := if route = .structural then "raw" else "native"
  let out ← IO.Process.run {cmd := "node",args := #["-e",script,path.toString,symbol,abi,toString args]}
  let some x := out.trimAscii.toString.toNat? | throw (IO.userError out)
  return x

private def observe (tmp : System.FilePath) (p : Pin) (args : List Nat) (expected : Nat)
    (external : Bool) : IO Unit := do
  let some sub := LLVM.Fallback.resolve p.key | throw (IO.userError p.symbol)
  for mode in [Oath.BIR.Mode.contract,.frozen] do
    let c := Call.mk args mode
    let some (.stop _ (.returned (.word n)),_) :=
        Arrays.drive sub.image.image.code sub.bir.length (c.start sub.image.entry)
      | throw (IO.userError "release execution")
    require s!"{p.symbol} BIR" (n == expected)
  let call := match p.route with
    | .llvm => do (← LLVM.ABI.bind sub.image sub.symbol).invoke p.file (args.map Oath.BIR.Opt.Release.Arg.word)
    | .structural => do
      let mem ← (← Instance.create (← validate p.file)).memory
      Structural.Complete.startWith p.file sub.symbol mem args
  let some t := call.bind (run sub.bir.length) | throw (IO.userError "Wasm execution")
  let .returned [v] := t.control | throw (IO.userError "Wasm result")
  require s!"{p.symbol} Wasm" (!t.store.poisoned && v.bits == expected)
  if external then
    let path := tmp / "bundle"
    let actual ← node (path / "entry.wasm") p.symbol p.route args
    if p.symbol == "neutral" then
      let raw ← node (path / "declined.wasm") p.symbol .llvm args
      let f := Oath.BIR.Generic.FP.f32
      require "LLVM identity and structural quieting"
        (raw == signaling && actual != raw && expected == f.nan && f.nan ≤ f.mag actual)
    else require s!"{p.symbol} V8" (actual == expected)

private def exercise (external : Bool) (kind : String) (p : Pin) (w : Witness)
    (args : List Nat) (expected : Nat) (controls : System.FilePath → IO Unit) : IO Unit :=
    IO.FS.withTempDir fun tmp => do
  let receipt := p.measure kind digest
  let some (fn,ty,size) := p.index | throw (IO.userError "missing body")
  let ok := replay kind reader digest p p w receipt
  require s!"{p.symbol} Lean replay" (ok none && ok p.index && !ok (some (fn,ty,size+1)) &&
    !replay kind reader digest p p w receipt.reverse p.index)
  write (tmp / "pin") kind p none
  write (tmp / "bundle") kind p (some w)
  let index := tmp / "index"
  IO.FS.writeFile index s!"{fn}:{ty}:{size}\n"
  cli tmp p false true kind
  cli tmp p true true kind
  observe tmp p args expected external
  controls tmp
  IO.FS.writeFile index s!"{fn}:{ty}:{size+1}\n"
  cli tmp p true false "wrong body index"
  IO.FS.writeFile index "length=1\n"
  cli tmp p true false "hidden source fact"

-- Capture the standalone pin and reference graph with pin followed by
-- prove --emit-bir. Use the independent Library frame from goals --safety
-- --plan-out for the structural test. Retarget its two length-prefixed
-- platform strings; the verifier compares every table and function body.
private def reference (external : Bool) : IO Unit := do
  let report ← frozen "copy-report"
  let lib ← frozen "copy-library"
  let web := 22 :: octets "wasm32-unknown-unknown"
  let release := lib.take 5 ++ web ++ (lib.drop 30).take 12 ++ web ++ lib.drop 67
  let statements ← unzip "copy.ogs.gz" "a257ee6e5cade14a5f7c044029f30eab11409c0ef8e7dbf76139ae757c4bf7dd"
  let proof ← unzip "copy.ogp.gz" "f67d5607538505691bf2d322641b22f4b014933eb3013ee451132bfc808ed06e"
  let snapshot ← IO.FS.readFile (dir / "copy.lock")
  let hash := "cc908b8c58b32d85dc6b9189a7054ab9b5c3296daf1de0c149d04ec8fce74c49"
  let lock : Lock := ⟨octets snapshot,hash,statements,report,.u32,.u32,⟨0,4294967295⟩,0⟩
  let implementation ← load (dir / "identity.blood")
  let source : Oath.Source.Selection := ⟨.linux64,⟨[],[octets "example",octets "copy"]⟩,[],
    [("identity.blood",implementation)]⟩
  let p : Pin := ⟨source,"copy",[32],compiler,some lock,⟨⟨report,report,[]⟩,⟨release,release,[]⟩⟩,
    contract,.structural,[],[],none⟩
  let some (bs,_) := LLVM.Fallback.emit p.key | throw (IO.userError "copy export")
  let p := {p with file := bs}
  exercise external "scalar" p (.graph proof) [0xffffffff] 0xffffffff fun tmp => do
    change tmp p "oath.lock" (octets (snapshot.replace "\"witness\":[0]" "\"witness\":[1]"))
    change tmp p "oath.hash" (octets ("0" ++ (hash.drop 1).toString))
    change tmp p "reference.bir" release
    change tmp p "statements.ogs" (statements.set 0 0)
    -- Retain the statements and recompute every proof-frame checksum.
    -- The bad root must reach a fresh graph check even on a cache hit.
    let .ok g := Oath.Frame.decodeGraph (binary statements) (binary proof)
      | throw (IO.userError "copy graph")
    let some last := g.getLast? | throw (IO.userError "root module")
    let (a,b) := encodeGraph (g.dropLast ++ [{last with proofs := last.proofs.set 0 [.con .zero]}])
    let .ok other := Oath.Frame.decodeGraph a b | throw (IO.userError "reframed copy")
    require "intact statements, invalid root" (a == binary statements &&
      !Oath.checkGraph Oath.Graph.maxFuel other &&
      !replay "scalar" reader digest p p (.graph (list b)) (p.measure "scalar" digest) p.index)
    change tmp p "proof.ogp" (list b)

  -- A tab followed by "rue" is serialized as \true in both text fields.
  -- The baseline comment and proof metadata leave the BIR and graph intact.
  let renamed := (snapshot.replace "identity.blood" "ref.blood").replace
    "\"text\":\"namespace" "\"text\":\"//\\true\\nnamespace"
  let escaped := renamed.replace "\"proofs\":[],\"attachment\":\"\""
    "\"proofs\":[{\"path\":\"ref.proof\",\"text\":\"//\\true\\n\"}],\"attachment\":\"ref.proof\""
  require "escaped tab in baseline and proof" ((escaped.splitOn "\\true").length == 3)
  let [head,_] := escaped.splitOn ",\"checksum\":"
    | throw (IO.userError "copy lock checksum")
  let [_,entries] := head.splitOn "\"entries\":" | throw (IO.userError "copy lock entries")
  let checksum := Oath.BIR.Pin.hex (Oath.sha256 ("oath.lock.v1\n" ++ entries).toUTF8)
  let pinned := octets (head ++ ",\"checksum\":\"" ++ checksum ++ "\"}\n")
  let fast := {source with sources := [("fast.blood",implementation)]}
  let renamed := {p with source := fast,lock := some {lock with snapshot := pinned}}
  exercise external "scalar" renamed (.graph proof) [42] 42 fun _ => pure ()

private def pair (new : Bytes) (pos : Option Nat) : IO GroundGate.Pair := do
  let old := pos.elim new fun i => new.set i 13
  let some m := decodeModule old | throw (IO.userError "v33 original")
  let some f := Oath.BIR.Generic.Safety.recover m | throw (IO.userError "frame recovery")
  let some requests := (f.inventory false).mapM (Oath.BIR.Generic.Safety.request f)
    | throw (IO.userError "guard coordinates")
  require "checked inventory" (requests.length == pos.toList.length)
  return ⟨old,new,requests⟩

private def maskTwin (src : String) := (src.replace "45u32" "46u32").replace "39u32" "36u32"

private def live (app : String) (p : Pin) (host plan release wasm : Bytes) (ordinal : Nat) :
    IO Bytes := IO.FS.withTempDir fun tmp => do
  let root ← IO.FS.realPath tmp
  let pkg := root / "pkg"
  IO.FS.createDir pkg
  for (name,bs) in p.source.descriptors ++ p.source.sources do
    IO.FS.writeBinFile (pkg / name) (binary bs)
  let env := #[("BLOOD_DB",some (root / "db").toString),
    ("BLOOD_CACHE_DIR",some (root / "cache").toString),("TMPDIR",some root.toString)]
  let out := root / "capture"
  let target := (if p.symbol == "shift" then "example." else "llvm.") ++ p.symbol
  discard <| IO.Process.run {
    cmd := app,cwd := some pkg,env,
    args := #["goals",".",target,"--safety","--plan-out",out.toString]}
  require s!"live {target} host" ((← load (out / "original.bir")) == host)
  require s!"live {target} plan" ((← load (out / "safety.plan")) == plan)
  let compile := fun (web : System.FilePath) => IO.Process.run {
    cmd := app,cwd := some pkg,env,
    args := #["build",".","--translation","--compare",web.toString,"--release",
      "--target","wasm32-unknown-unknown","--lto","off","--opt","3"]}
  let web := root / "release"
  discard <| compile web
  for slot in ["original","candidate","release","optimized"] do
    require s!"live {target} {slot}" ((← load (web / s!"{ordinal}-{slot}.bir")) == release)
  let candidate ← load (web / "optimized.wasm")
  require s!"live {target} LLVM" (candidate == wasm && (← load (web / "baseline.wasm")) == wasm)
  if p.symbol == "mask" then
    -- Both pairs of constants fold to the same XOR operand. Rebuild to
    -- witness the erased distinction in the actual final module.
    let path := pkg / "neutral.blood"
    IO.FS.writeFile path (maskTwin (← IO.FS.readFile path))
    let twin := root / "twin"
    discard <| compile twin
    require "different release operands, identical LLVM Wasm"
      ((← load (twin / s!"{ordinal}-release.bir")) != release && (← load (twin / "optimized.wasm")) == wasm)
  return candidate

-- The compiler inferred the constant right shift. Restore its checked
-- opcode and the plan's checked selection bit to exercise a nonempty
-- edit, including the four-byte change in offsets at the target link.
private def safety (external : Bool) (app : Option String) (symbol kind : String)
    (args : List Nat) (expected : Nat) : IO Unit := do
  let edit := symbol == "shift"
  let retry := edit || symbol == "neutral"
  let root := if edit then dir / "shift" else System.FilePath.mk "Checks/wasm/llvm"
  let file := if edit then "shift.blood" else "neutral.blood"
  let source : Oath.Source.Selection := ⟨.linux64,⟨octets (if edit then "shift" else "llvm"),
    [octets (if edit then "example" else "llvm"),octets symbol]⟩,
    [("package.blood",← load (root / "package.blood"))],[(file,← load (root / file))]⟩
  let host ← frozen (symbol ++ "-host")
  let raw ← frozen (symbol ++ "-plan")
  let (base,release,ordinal) ← if edit then do
      let bs ← unzip "shift.wasm.gz" "943285c77363144ea1ce69796dc4e86ddef7e8c3f3fe5740202b5ac70987fd49"
      pure (bs,← frozen "shift-release",0)
    else do
      let first::rows := (← IO.FS.readFile (root / "release.hex")).splitOn "\n"
        | throw (IO.userError "missing Wasm baseline")
      let [(row,i)] := rows.zipIdx.filter fun x => x.1.startsWith (symbol ++ " ")
        | throw (IO.userError symbol)
      let [_,wire,"="] := row.splitOn " " | throw (IO.userError "release link")
      pure (list (← unhex first),list (← unhex wire),i)
  let v ← pair host (if edit then some 267 else none)
  let r ← pair release (if edit then some 263 else none)
  let p : Pin := ⟨source,symbol,args.map (fun _ => 32),compiler,none,⟨v,r⟩,contract,
    if retry then .structural else .llvm,base,base,none⟩
  let offer ← match app with
    | some cmd => live cmd p host raw release base ordinal
    | none => pure base
  let p ← if retry then do
      let some (bs,_) := LLVM.Fallback.emit p.key | throw (IO.userError "automatic fallback")
      require "real LLVM decline" (!LLVM.Fallback.fast p.base p.key offer none && bs != offer)
      pure {p with file := bs,declined := some offer}
    else pure {p with file := offer}
  let plan := if edit then raw.set 31 0 else raw
  let w := Witness.safety ⟨plan,none⟩
  let accepted := fun (q : Pin) => replay kind reader digest q q w (q.measure kind digest) q.index
  exercise external kind p w args expected fun tmp => do
    if edit then
      change tmp p "batch" []
      change tmp p "original.bir" host
      change tmp p "edited.bir" v.original
      change tmp p "release.bir" release
      change tmp p "optimized.bir" r.original
      change tmp p "safety.plan" raw
      change tmp p "installation" (octets "public memory")
      change tmp p "toolchain" (octets "BIR v32")
      require "failed edit even with matching pin and digests"
        (!accepted {p with links := {p.links with verified := {v with requests := []}}} &&
         !accepted {p with links := {p.links with release := {r with candidate := r.original}}})
    if symbol == "mask" then
      let other := octets (maskTwin (← IO.FS.readFile (root / file)))
      let q := {p with source := {source with sources := [(file,other)]}}
      require "same Wasm and body index, different source operands"
        (q.index == p.index && !accepted q && !replay kind reader digest p q w (p.measure kind digest) q.index)
      change tmp p "source.1" other
      change tmp p "source.0" (octets "Package {}")
    if symbol == "plus" || symbol == "neutral" then
      let pos := if retry then p.file.idxOf 0x94 else 0xfe5
      require "expected f32 operation" (p.file[pos]? == some (if retry then 0x94 else 0x92))
      let other := p.file.set pos 0x93
      let q := {p with file := other}
      require "changed instruction with a valid index and refreshed measurements"
        (q.index == p.index && !accepted q)
      change tmp p "entry.wasm" other
      change tmp p "digests" (q.measure kind digest).flatten
      if retry then change tmp p "declined.wasm" p.file
      let path := tmp / "bundle" / "entry.wasm"
      IO.FS.removeFile path
      discard <| IO.Process.run {cmd := "ln",args := #["-s",(← IO.FS.realPath (tmp / "pin" / "entry.wasm")).toString,
        path.toString]}
      cli tmp p false false "linked Wasm"
      cli tmp p true false "linked Wasm"
      IO.FS.removeFile path
      IO.FS.writeBinFile path (binary p.file)

def tests (cmd : Option String) : IO Unit := do
  let external := (← IO.getEnv "OATH_WASM_TOOLS") == some "1"
  let app ← if external then cmd.mapM fun path => do return (← IO.FS.realPath path).toString
    else pure none
  require "checked shift coordinates" shift
  reference external
  safety external app "plus" "numeric" [0x3f800000,0x40000000] 0x40400000
  safety external app "neutral" "numeric" [signaling] Oath.BIR.Generic.FP.f32.nan
  safety external app "mask" "aggregate" [15] 5
  safety external app "shift" "control" [64,3] 11
  IO.println "Checked fresh and cached Wasm replay, reference graph, four source stages and relocated shift"
  if app.isSome then IO.println "Compared live Wasm replay in WABT and V8, including structural sNaN quieting"

end Checks.Wasm.Replay
