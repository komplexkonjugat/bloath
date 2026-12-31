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

/- Run standalone, or give the optional proof-graph directory and Blood
   executable. All proof-graph checks go through OathKernel. -/
open Oath Checks

private def kernelTests : IO Unit := do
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
  IO.println "Checked OathKernel zero-budget, compact and OKC1 framing controls"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  if args.length > 2 then throw (IO.userError "usage: oath-tests [PROOFS_DIR [BLOATH]]")
  let bin := (← IO.appPath).parent.getD "." / "oath-replay"
  let r : Runner := ⟨dir,args[1]?.map fun cmd => (bin.toString,cmd),← IO.mkRef 0⟩
  kernelTests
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
