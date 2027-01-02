import Checks.ImportAudit
import Lean.Elab.Command
import Lean.Util.Path
import OathKernel.BIR.Authorization
import OathKernel.BIR.Refusal
import OathKernel.BIR.VisitRefusal
import Oath.Source
import Oath.Ground
import Oath.Wasm
import Oath.X64
import Oath.BIR.Files
import Oath.BIR.Observations
import Oath.BIR.Preservation
import Oath.BIR.Generic.CallRanking
import Oath.BIR.Generic.CounterExecution
import Oath.BIR.Generic.Depth
import Oath.BIR.Generic.Legacy
import Oath.BIR.Generic.LegacyCalls
import Oath.BIR.Generic.LegacyMemory
import Oath.BIR.Generic.LegacyPair
import Oath.BIR.Generic.LoopRanking
import Oath.BIR.Generic.ObservationRun
import Oath.BIR.Generic.SafetyRefusal
import Oath.BIR.Generic.Summaries

import Oath.X64.Replay.Validate
import Oath.Wasm.Replay.Validate

/- Inspect the entire loaded graph, including unused imports. -/
open Lean in
run_cmd
  let env ← getEnv
  Checks.auditImports env
  if env.contains `Oath.BIR.Generic.Checked then
    throwError "dependent checker interface in operational modules"
  -- A new file or a detached import must not silently escape the check.
  let mut count : Nat := 0
  for dir in ["OathKernel/BIR", "Oath/Source", "Oath/Ground", "Oath/Wasm", "Oath/X64",
              "Oath/BIR/Generic"] do
    for path in ← (System.FilePath.mk dir).walkDir do
      unless path.extension == some "lean" do continue
      let mod ← moduleNameOfFileName path none
      unless (env.getModuleIdx? mod).isSome do
        throwError "operational module missing from import check: {mod}"
      count := count + 1
  -- These results must remain usable from the operational side of the
  -- boundary, including the visit evaluator used by authorization.
  for root in [`Oath.BIR.NativeReference.verified, `OathKernel.BIR.inspect_sound, `OathKernel.BIR.Visits.evaluate_sound,
      `Oath.BIR.Generic.Execution.edited, `Oath.BIR.Generic.Batch.project,
      `Oath.BIR.Generic.Scalar.Contract.Point.total, `Oath.BIR.Generic.Recursion.walk_sound,
      `Oath.BIR.Generic.Recursion.Progress.decreases, `Oath.BIR.Generic.Loops.ranked_execution,
      `Oath.BIR.Generic.Recursion.Direct.mismatch, `Oath.BIR.Generic.Recursion.Direct.fault,
      `Oath.BIR.Generic.Recursion.Direct.diverges,
      `Oath.BIR.Generic.Immutable.leaf_implements, `Oath.BIR.Generic.Immutable.runTrap_sound,
      `Oath.BIR.Generic.Immutable.AttributedTrap.exact_exit, `Oath.BIR.Generic.Counter.contract_trap,
      `Oath.BIR.Generic.OCV.reference_diff, `Oath.BIR.Opt.Release.Bound.preserve,
      `Oath.BIR.Generic.Legacy.binary, `Oath.BIR.Generic.Legacy.report_call,
      `Oath.BIR.Generic.Legacy.load, `Oath.BIR.Generic.Legacy.pair_project,
      `Oath.Source.Compose.refinement, `Oath.Ground.GroundGate.sound,
      `Oath.Wasm.Replay.optimized, `Oath.X64.Replay.optimized] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing operational theorem {root}"
  logInfo m!"Operational imports: {count} modules in the six families, no dependent calculus"
