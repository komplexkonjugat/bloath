import Checks.X64Replay
import Checks.X64FallbackExec
import Oath.BIR.KernelWire

/- The CLI runs with no producer on PATH. The pin has no proof files.
   The offline suite treats saved LLVM bytes as data. Only freshly built
   or structurally emitted files that passed replay reach dlopen. -/
namespace Checks.X64ReplayExec
open Oath.X64 Oath.X64.Replay Oath.Ground
open X64FallbackExec (Sample freeze compile saved digest dlopen probe)
set_option backward.match.sparseCases false

private def fixture (name : String) : IO (List Nat) := do
  let text ← IO.FS.readFile s!"Checks/x64replay/{name}.hex"
  return (← unhex text.trimAscii.toString).data.toList.map UInt8.toNat

private def unzip (name pin : String) : IO (List Nat) := do
  let proc ← IO.Process.spawn {cmd := "gzip",args := #["-dc",s!"Checks/x64replay/{name}"],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require name ((← proc.wait) == 0 && Oath.BIR.Pin.hex (Oath.sha256 data) == pin)
  return data.data.toList.map UInt8.toNat

private def bytes (s : List Nat) : ByteArray := ⟨(s.map Nat.toUInt8).toArray⟩

private def write (dir : System.FilePath) (kind : String) (p : Pin) (w : Option Witness) : IO Unit := do
  IO.FS.createDirAll dir
  let put := fun (name : String) data => IO.FS.writeBinFile (dir / name) (bytes data)
  let files := p.key.sources
  let route := if p.route = .llvm then "llvm" else "structural"
  let fields := ["native-ground-v1",kind,"example." ++ p.symbol,p.symbol,
    String.intercalate "," (p.widths.map toString),route,if p.lock.isSome then "reference" else "safety"]
  IO.FS.writeFile (dir / "selection") (String.join ((fields ++ files.map Prod.fst).map (· ++ "\n")))
  for ((_,data),i) in files.zipIdx do put s!"source.{i}" data
  put "toolchain" p.toolchain
  put "installation" p.installation
  put "original.bir" p.links.verified.original
  put "edited.bir" p.links.verified.candidate
  put "release.bir" p.links.release.original
  put "optimized.bir" p.links.release.candidate
  IO.FS.writeFile (dir / "batch") (String.join (p.links.verified.requests.map fun r =>
    s!"{r.site.definition}.{r.site.block}.{r.site.pc}\n"))
  IO.FS.writeBinFile (dir / "entry.so") ⟨p.file⟩
  if let some elf := p.declined then IO.FS.writeBinFile (dir / "declined.so") ⟨elf⟩
  if let some l := p.lock then
    put "oath.lock" l.snapshot
    IO.FS.writeFile (dir / "oath.hash") l.hash
    put "reference.bir" l.reference
    put "statements.oks" l.statements
  match w with
  | none => pure ()
  | some (.graph proof) => put "proof.okp" proof
  | some (.safety plans) => put "safety.plan" plans.primary

private def run (dir : System.FilePath) (cached accept : Bool) (label : String) : IO Unit := do
  let cmd := (← IO.appPath).parent.getD "." / "oath-replay"
  let args := #["--native-ground",(dir / "pin").toString,(dir / "bundle").toString] ++
    if cached then #["--cached","--sidecar",(dir / "index").toString] else #[]
  let o ← IO.Process.output {cmd := cmd.toString,args,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
  require s!"native-ground {label}: {o.exitCode} {o.stdout} {o.stderr}"
    (if accept then o.exitCode == 0 && o.stdout.startsWith "CHECKED native-ground" &&
        o.stdout.contains (if cached then "cached" else "fresh") && o.stderr.isEmpty
     else o.exitCode == 1 && o.stderr.startsWith "REJECTED (native-ground)" && o.stdout.isEmpty)

private def change (dir : System.FilePath) (file : String) (replacement : ByteArray) : IO Unit := do
  let path := dir / "bundle" / file
  let old ← IO.FS.readBinFile path
  require s!"distinct {file}" (old != replacement)
  IO.FS.writeBinFile path replacement
  run dir false false file
  run dir true false file
  IO.FS.writeBinFile path old

private def exercise (app : Option String) (s : Sample) (kind : String) (p : Pin) (w : Witness)
    (controls : System.FilePath → IO Unit) : IO Unit := IO.FS.withTempDir fun dir => do
  write (dir / "pin") kind p none
  write (dir / "bundle") kind p (some w)
  let some rows := p.index | throw (IO.userError "missing instruction boundaries")
  let idx := dir / "index"
  IO.FS.writeFile idx (String.join (rows.map fun (a,n) => s!"{a}:{n}\n"))
  run dir false true p.symbol
  run dir true true p.symbol
  if let some bin := app then dlopen bin s p.key (dir / "bundle" / "entry.so") p.route
  let some e := decodeElf p.file p.entry | throw (IO.userError "entry")
  let some pos := e.layout.fileOffset e.entry.value 1 | throw (IO.userError "entry offset")
  let some b := p.file[pos]? | throw (IO.userError "entry byte")
  change dir "entry.so" ⟨p.file.setIfInBounds pos (b ^^^ 1)⟩
  controls dir
  IO.FS.writeFile idx "0:1\n"
  run dir true false "substituted instruction index"

-- Positive OKS1/OKP1 reference replay plus negative refusal of legacy OGS1/OGP1 payloads.
private def reference (_ : Option String) : IO Unit := IO.FS.withTempDir fun dir => do
  let src ← IO.FS.readBinFile "Checks/x64replay/identity.blood"
  let snapshot ← IO.FS.readFile "Checks/x64replay/copy.lock"
  let report ← fixture "copy-bir"
  let lib ← fixture "copy-release-bir"
  let statements ← unzip "copy.oks.gz" "22ca8b7de242df42756f15a7517a7fa2831feaceebf4d6c13615f5855cd3085e"
  let proof ← unzip "copy.okp.gz" "6e2c1e1ec1a5cd41becda352182dca39d8f589ea17483f3b2f9f729cf303ca12"
  let hash := "cc908b8c58b32d85dc6b9189a7054ab9b5c3296daf1de0c149d04ec8fce74c49"
  let l : Lock := ⟨octets snapshot,hash,statements,report,.u32,.u32,⟨0,4294967295⟩,0⟩
  let source : Oath.Source.Selection := ⟨.linux64,⟨[],[octets "example",octets "copy"]⟩,[],
    [("identity.blood",src.data.toList.map UInt8.toNat)]⟩
  let p : Pin := ⟨source,[],"copy",[32],compiler,some l,⟨⟨report,report,[]⟩,⟨lib,lib,[]⟩⟩,
    contract,.structural,#[],none⟩
  let some (elf,_) := LLVM.Fallback.emit p.key | throw (IO.userError "identity emission")
  let p := {p with file := elf}
  let some rows := p.index | throw (IO.userError "missing instruction boundaries")
  write (dir / "pin") "scalar" p none
  write (dir / "bundle") "scalar" p (some (.graph proof))
  IO.FS.writeFile (dir / "index") (String.join (rows.map fun (a,n) => s!"{a}:{n}\n"))
  run dir false true "OKS1/OKP1 reference graph"
  run dir true true "OKS1/OKP1 reference graph"
  change dir "oath.hash" (String.ofList (List.replicate 64 '0')).toUTF8
  change dir "oath.lock" (snapshot.replace "copy" "nope").toUTF8
  change dir "statements.oks" (bytes (statements.set 0 0))
  change dir "reference.bir" (bytes (report.set 0 0))
  change dir "proof.okp" (bytes (proof.set 0 0))
  -- Legacy OGS1/OGP1 negative controls must be refused.
  let legacyStmt ← fixture "copy-ogs"
  let legacyProof ← fixture "copy-ogp"
  let pl := {p with lock := some {l with statements := legacyStmt}}
  write (dir / "pin") "scalar" pl none
  write (dir / "bundle") "scalar" pl (some (.graph legacyProof))
  run dir false false "legacy reference graph refused"
  run dir true false "legacy reference graph refused"

private def reader : Reader := ⟨fun _ _ => none,fun _ _ => ""⟩

private def safety (app : Option String) (name kind : String) (stage : SourceStage) : IO Unit := do
  let retry := name == "neutral"
  let calls := if retry then (List.range 4).map fun i =>
      X64LLVMExec.Case.mk name [X64LLVMExec.sn,i] (.normal Oath.BIR.Generic.FP.f32.nan)
    else X64LLVMExec.cases.filter (·.name == name)
  let s : Sample := ⟨"x64llvm",name,if retry then .structural else .llvm,calls⟩
  let k ← freeze s
  let some sub := LLVM.Fallback.resolve k | throw (IO.userError "missing fixture")
  let source : Oath.Source.Selection :=
    ⟨.linux64,⟨[],[octets "example",octets name]⟩,[],k.sources.filter (·.1 != "package.blood")⟩
  -- Restore the shift's checked opcode and the plan's checked selection
  -- bit. Require the validator to authorize this actual nonempty edit.
  let raw ← fixture s!"{name}-plan"
  let edited := name == "bits"
  let wire := if edited then sub.bir.set 267 13 else sub.bir
  let plan := if edited then raw.set 31 0 else raw
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "original")
  let some f := Oath.BIR.Generic.Safety.recover m | throw (IO.userError "frame")
  let some rs := (f.inventory false).mapM (Oath.BIR.Generic.Safety.request f)
    | throw (IO.userError "requests")
  require "expected checked inventory" (rs.length == (if edited then 1 else 0))
  let pair : GroundGate.Pair := ⟨wire,sub.bir,rs⟩
  let offer ← if app.isSome then compile k else saved s
  let elf ← if retry then do
      let some (slow,_) := LLVM.Fallback.emit k | throw (IO.userError "structural fallback")
      require "real LLVM decline" (!LLVM.Fallback.fast k offer none && slow != offer)
      pure slow
    else pure offer
  let p : Pin := ⟨source,(k.sources.lookup "package.blood").getD [],name,[32,32],compiler,none,
    ⟨pair,pair⟩,contract,s.route,elf,if retry then some offer else none⟩
  let w := Witness.safety ⟨plan,none⟩
  let ok := fun q evidence hint => check stage reader digest p q evidence hint
  require s!"{name}: complete replay" (ok p w none && ok p w p.index &&
    !ok p (.safety ⟨plan.set 0 0,none⟩) p.index && !ok {p with installation := []} w none)
  exercise app s kind p w fun dir => do
    if edited then
      change dir "batch" ByteArray.empty
      change dir "edited.bir" (bytes wire)
      change dir "original.bir" (bytes sub.bir)
      change dir "release.bir" (bytes sub.bir)
      change dir "optimized.bir" (bytes wire)
      change dir "safety.plan" (bytes raw)
      change dir "installation" "ELF".toUTF8
      change dir "toolchain" "BIR v32".toUTF8
    if name == "lesser" then
      let text ← IO.FS.readFile "Checks/x64llvm/scalar.blood"
      let other := (text.replace "x < y" "x <= y").toUTF8
      let alter := fun (n,b) => (n,if n == "scalar.blood" then other.data.toList.map UInt8.toNat else b)
      let q := {p with source := {source with sources := source.sources.map alter}}
      if app.isSome then
        let twin ← compile {k with sources := k.sources.map alter}
        require "LLVM erased strict vs non-strict comparison" (elf == twin)
      require "same entry and ELF, different source and branch"
        (decide (p.source ≠ q.source ∧ p.index = q.index) && !ok q w q.index &&
          !check stage reader digest q q w q.index)
      change dir "source.2" other
      IO.FS.writeFile (dir / "index") "predicate=x<y\n"
      run dir true false "erased predicate from sidecar"

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let app ← if (← IO.getEnv "OATH_X64_LLVM") == some "1" then some <$> probe dir else pure none
  reference app
  safety app "bits" "control" Oath.X64.Replay.control
  safety app "lesser" "scalar" scalar
  safety app "neutral" "numeric" numeric
  let k ← freeze ⟨"x64calls","scale_probe",.structural,[]⟩
  let some sub := LLVM.Fallback.resolve k | throw (IO.userError "scale_probe")
  let src : Oath.Source.Selection := ⟨.linux64,⟨[],[octets "example",octets "scale_probe"]⟩,[],
    k.sources.filter (·.1 != "package.blood")⟩
  require "unrolled SIMD fallback cannot supply a missing source refinement"
    ((LLVM.Fallback.emit k).isSome && [scalar,Oath.X64.Replay.control,numeric].all fun s =>
      !s.check src sub.bir [32,32,32])
  IO.println "Checked fresh and cached native replay, OKS1/OKP1 reference replay, legacy graph refusal, safety edit and structural retry"
  if app.isSome then IO.println "Compared 8 native replay dlopen results and identical ELF for two source tests"

end Checks.X64ReplayExec
