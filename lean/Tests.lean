import Checks.Multisite
import Checks.Scalars
import Checks.SourceScalar
import Checks.SourceControl
import Checks.SourceNumeric
import Checks.SourceAggregate
import Checks.SourceCompose
import Checks.SourceEvaluation
import Checks.Arrays
import Checks.Storage
import Checks.Aggregates
import Checks.CallStack
import Checks.Floats
import Checks.Simd
import Checks.SafetyTests
import Checks.Envelopes
import Checks.WasmLLVMOptimizedTests
import Checks.ScalarExecution
import Checks.WasmInstructions
import Checks.X64TrapCodes
import Checks.X64Instructions
import Checks.WasmFallbackTests
import Checks.X64ReplayExec
import Checks.WasmReplayTests
import Checks.Acceptance
import Checks.AcceptanceGates
import OathKernel.Cert
import OathKernel.Codec
import Oath.BIR.KernelWire

/- Run from lean/ with the pinned Blood and Lean toolchains on PATH.
   The proof-graph directory and bloath executable are optional. -/
open Oath Checks

private def unzipFile (path : System.FilePath) : IO (List UInt8) := do
  let proc ← IO.Process.spawn {cmd := "gzip", args := #["-dc", path.toString], stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require path.toString ((← proc.wait) == 0)
  return data.data.toList

-- Pin the source closure of JobAdapter.checkJob independently of the
-- BIR adapters. Each entry binds a path, NUL, and the 32-byte file hash.
private def checkerSources : IO Unit := do
  let mut entries := ByteArray.empty
  for name in ["Accounting", "Checker", "Computation", "Foundation",
      "GraphCheck/Batch", "GraphCheck/Demand", "GraphCheck/Dictionary", "GraphCheck/Frame",
      "GraphCheck/Graph", "GraphCheck/Readout", "GraphCheck/Scope", "GraphCheck/Support",
      "GraphCheck/Wire", "Induction", "Job", "JobAdapter", "Logic", "Machine", "Masks",
      "Position", "Readout", "Request", "Resources", "Rules", "Soundness", "Substitution",
      "Tree", "Wire"] do
    let path := s!"OathKernel/{name}.lean"
    entries := entries ++ path.toUTF8.push 0 ++ Oath.sha256 (← IO.FS.readBinFile path)
  let expected ← unhex "0e626c39bbf7bf31b1853ce472920b9b88af7a86ec400d7c186c6f04571f983d"
  require "OathKernel checker source baseline" (Oath.sha256 entries == expected)

private def kernelTests (bin : System.FilePath) (dir : System.FilePath) : IO Unit := do
  checkerSources
  require "OathKernel zero-budget refusal"
    (OathKernel.GraphCheck.checkGraph 0 [] []).isNone
  require "OathKernel empty proof graph refusal"
    (OathKernel.GraphCheck.checkGraph 512 [] []).isNone
  require "OathKernel compact zero-budget refusal"
    (OathKernel.Codec.checkCompact .D 0 [] ([], [])).isNone
  require "OathKernel OKC1 truncated refusal"
    (OathKernel.Cert.decode_cert []).isNone
  require "OathKernel OKC1 digest empty matches SHA-256"
    (OathKernel.Cert.digest [] == (Oath.sha256 ByteArray.empty).data.toList)
  let stmt ← unzipFile "Checks/x64replay/copy.oks.gz"
  let okp ← unzipFile "Checks/x64replay/copy.okp.gz"
  let some expected := Oath.BIR.KernelWire.decodeOKS1 stmt
    | throw (IO.userError "OKS1 decode failed")
  require "OKS1 module count" (expected.length == 3)
  require "OKS1 tampered header refused"
    (Oath.BIR.KernelWire.decodeOKS1 (stmt.set 0 0)).isNone
  let some (pin, proof) := (Oath.BIR.KernelWire.openOKP1 okp).bind
      (Oath.BIR.KernelWire.expandStreams OathKernel.GraphCheck.workCap)
    | throw (IO.userError "OKP1 Codec D expand failed")
  require "OKP1 positive graph check and zero residual"
    (match OathKernel.GraphCheck.checkGraph 99721 pin proof with
     | some e => e.residual.isEmpty && e.state.batch.ticks == 99721
     | none => false)
  require "OKP1 exact fuel minus one refused"
    (OathKernel.GraphCheck.checkGraph 99720 pin proof).isNone
  require "OKP1 tampered checksum refused"
    (Oath.BIR.KernelWire.openOKP1 (okp.set (okp.length - 1) ((okp.getLast! ) ^^^ 1))).isNone
  require "OKP1 full replay against pinned OKS1"
    (Oath.BIR.KernelWire.replayOKP1 99721 okp (some expected)).isSome
  require "OKP1 wrong statement pin refused"
    (Oath.BIR.KernelWire.replayOKP1 99721 okp (some expected.dropLast)).isNone
  -- Validly framed OKC1 envelope with matching SHA-256 and pinDigest but forged Codec D stream.
  let desc := "forged".toUTF8.data.toList
  let badPin : OathKernel.Bytes := [29, 0xaa, 0xbb, 0xcc]
  let badProof : OathKernel.Bytes := [0xdd, 0xee, 0xff]
  let forged := OathKernel.Cert.wire
    ⟨desc, OathKernel.Cert.digest badPin, 0, (badPin, badProof)⟩
  require "OKC1 forged framing passes decode_cert only"
    (OathKernel.Cert.decode_cert forged).isSome
  require "OKC1 forged payload refused by checkOKC1"
    (Oath.BIR.KernelWire.checkOKC1 OathKernel.GraphCheck.workCap forged).isNone
  -- CLI checks against oath-replay.
  let okpPath := dir / "copy.okp"
  let forgedPath := dir / "forged.okc"
  IO.FS.writeBinFile okpPath ⟨okp.toArray⟩
  IO.FS.writeBinFile forgedPath ⟨forged.toArray⟩
  let runCli := fun (args : Array String) => IO.Process.output {cmd := bin.toString, args}
  let ok ← runCli #[okpPath.toString, "--fuel", "99721"]
  require s!"CLI OKP1 exact fuel: {ok.exitCode} {ok.stdout} {ok.stderr}"
    (ok.exitCode == 0 && ok.stdout.startsWith "CHECKED OKP1 ")
  let low ← runCli #[okpPath.toString, "--fuel", "99720"]
  require s!"CLI OKP1 fuel-1: {low.exitCode} {low.stderr}"
    (low.exitCode == 1 && low.stderr.startsWith "REJECTED (OKP1)")
  let bad ← runCli #["--okc", forgedPath.toString]
  require s!"CLI forged OKC1: {bad.exitCode} {bad.stderr}"
    (bad.exitCode == 1 && bad.stderr.startsWith "REJECTED (OKC1)")
  let help ← runCli #["--help"]
  require s!"CLI help exit 2: {help.exitCode} {help.stderr}"
    (help.exitCode == 2 && help.stderr.startsWith "Usage: oath-replay ")
  -- OMS1 per-table node cap: 8192 accepted, 8193 refused.
  let mkOms := fun (count : Nat) =>
    let cnt : List UInt8 := [UInt8.ofNat (128 + count % 128), UInt8.ofNat (count / 128)]
    let nodes := (List.replicate count [1, 0]).flatten.map UInt8.ofNat
    [79, 77, 83, 1, 1, 1, 97] ++ cnt ++ nodes ++ [0]
  require "OMS1 8192-node table accepted"
    (Oath.BIR.KernelWire.decodeOMS1 (mkOms 8192)).isSome
  require "OMS1 8193-node table refused"
    (Oath.BIR.KernelWire.decodeOMS1 (mkOms 8193)).isNone
  -- CLI --direct positive and negative controls (verifies REF.bir is actually read).
  let birHex ← IO.FS.readFile "Checks/x64replay/copy-bir.hex"
  let birBytes ← unhex birHex.trimAscii.toString
  let oksPath := dir / "copy.oks"
  let birPath := dir / "copy.bir"
  let badBirPath := dir / "bad.bir"
  IO.FS.writeBinFile oksPath ⟨stmt.toArray⟩
  IO.FS.writeBinFile birPath birBytes
  IO.FS.writeBinFile badBirPath ⟨birBytes.data.setIfInBounds 0 0⟩
  let hash := "cc908b8c58b32d85dc6b9189a7054ab9b5c3296daf1de0c149d04ec8fce74c49"
  let dirArgs := fun (ref : System.FilePath) =>
    #["--direct", oksPath.toString, okpPath.toString, ref.toString, birPath.toString,
      "--expect-oath", hash, "--reference-entry", "oath_input:example.copy", "--entry", "oath_input:example.copy",
      "--platform", "x86_64-unknown-linux-gnu", "--domain", "0:4294967295", "--witness", "0"]
  let dirOk ← runCli (dirArgs birPath)
  require s!"CLI --direct positive: {dirOk.exitCode} {dirOk.stdout} {dirOk.stderr}"
    (dirOk.exitCode == 0 && dirOk.stdout.startsWith "CHECKED BIR oath_input:example.copy ")
  let dirBad ← runCli (dirArgs badBirPath)
  require s!"CLI --direct tampered REF.bir refused: {dirBad.exitCode} {dirBad.stdout} {dirBad.stderr}"
    (dirBad.exitCode == 1 && dirBad.stderr.startsWith "REJECTED (BIR):")
  IO.println "Checked OathKernel positive, exact-fuel, OKS1/OKP1, OMS1 cap, forged-OKC1 and CLI controls"

-- Each native gate has its own main and audits its entire import graph.
-- Keep both environments isolated from the legacy tests in this process.
private def nativeTests (bin : System.FilePath) : IO Unit := do
  for (gate,args) in [("NativeWireTests",#[]),("NativeReplayGate",#["--cli",bin.toString])] do
    let child ← IO.Process.spawn {
      cmd := "lake", stdin := .null,
      args := #["env","lean","-DwarningAsError=true","--run",s!"Checks/{gate}.lean"] ++ args}
    let status ← child.wait
    unless status == 0 do throw (IO.userError s!"Checks.{gate} exited {status}")

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.length > 2 then throw (IO.userError "usage: oath-tests [PROOFS_DIR [BLOATH]]")
  let bin := (← IO.appPath).parent.getD "." / "oath-replay"
  let r : Runner := ⟨dir,args[1]?.map fun cmd => (bin.toString,cmd),← IO.mkRef 0⟩
  kernelTests bin dir
  nativeTests bin
  Envelopes.tests
  Checks.Wasm.Optimized.tests
  ScalarExecution.tests
  Checks.Wasm.Instructions.tests
  X64TrapCodes.tests
  X64Instructions.tests
  Checks.Wasm.Fallback.tests args[1]?
  X64ReplayExec.tests
  Checks.Wasm.Replay.tests args[1]?
  Checks.Acceptance.tests args[1]?
  Checks.AcceptanceGates.tests args[1]? bin
  Multisite.tests
  Scalars.tests
  Checks.Source.ScalarTests.tests
  Checks.Source.ControlTests.tests
  Checks.Source.NumericTests.tests
  Checks.Source.AggregateTests.tests
  Checks.Source.ComposeTests.tests
  Checks.Source.Evaluation.tests
  SafetyPlans.tests r
  Arrays.tests
  Storage.tests
  Aggregates.tests faultBytes
  CallStack.tests faultBytes
  Floats.tests faultBytes
  Simd.tests faultBytes
  if let some path := args.head? then
    Arrays.distribution path
  IO.println "Checked OathKernel, BIR, Source, Wasm, x86-64 and acceptance suites"
