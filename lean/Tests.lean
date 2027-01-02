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

/- Run from lean/ with the pinned Blood and Lean toolchains on PATH.
   The proof-graph directory and bloath executable are optional. -/
open Oath Checks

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

private def kernelTests (bin : System.FilePath) : IO Unit := do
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
  -- Validly framed OKC1 envelope with matching SHA-256 and pinDigest but forged Codec D stream.
  let desc := "forged".toUTF8.data.toList
  let badPin : OathKernel.Bytes := [29, 0xaa, 0xbb, 0xcc]
  let badProof : OathKernel.Bytes := [0xdd, 0xee, 0xff]
  let forged := OathKernel.Cert.wire
    ⟨desc, OathKernel.Cert.digest badPin, 0, (badPin, badProof)⟩
  require "OKC1 forged framing passes decode_cert only"
    (OathKernel.Cert.decode_cert forged).isSome
  require "OKC1 invalid payload refused"
    (OathKernel.Codec.expand .D OathKernel.GraphCheck.workCap (badPin,badProof)).isNone
  let help ← IO.Process.output {cmd := bin.toString,args := #["--help"]}
  require s!"CLI help exit 2: {help.exitCode} {help.stderr}"
    (help.exitCode == 2 && help.stderr.startsWith "Usage: oath-replay ")

-- Re-elaborate both import and axiom audits in isolation, even on cache
-- hits. Compile the repeated byte-level checks over both proof formats.
private def nativeTests (bin : System.FilePath) : IO Unit := do
  for args in [#["env","lean","-DwarningAsError=true","--run","Checks/NativeWireTests.lean"],
               #["env","lean","-DwarningAsError=true","Checks/NativeReplayGate.lean"],
               #["exe","oath-replay-gate","--cli",bin.toString]] do
    let child ← IO.Process.spawn {cmd := "lake", stdin := .null, args}
    let status ← child.wait
    unless status == 0 do throw (IO.userError s!"lake {args} exited {status}")

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.length > 2 then throw (IO.userError "usage: oath-tests [PROOFS_DIR [BLOATH]]")
  let bin := (← IO.appPath).parent.getD "." / "oath-replay"
  let r : Runner := ⟨dir,args[1]?.map fun cmd => (bin.toString,cmd)⟩
  kernelTests bin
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
    Arrays.distribution path args[1]?
  IO.println "Checked OathKernel, BIR, Source, Wasm, x86-64 and acceptance suites"
