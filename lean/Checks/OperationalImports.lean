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

/- `lake build Checks.OperationalImports` also works with the dependent
   calculus and its adapters absent. Inspect Lean's entire loaded module
   graph, including unused imports that do not occur in any proof. -/
open Lean in
run_cmd
  let env ← getEnv
  let excluded := [`Oath.Consistency, `Oath.Conversion, `Oath.Elimination, `Oath.Equal,
    `Oath.Graph, `Oath.Infer, `Oath.Module, `Oath.Preservation, `Oath.Primitives,
    `Oath.Reduction, `Oath.Relocation, `Oath.Rewrite, `Oath.Semantics, `Oath.Syntax,
    `Oath.Typing, `Oath.Universe, `Oath.Values, `Oath.Weak, `OathKernel.Dependent,
    `Oath.BIR.Generic.Checked]
  -- These bridges remain in the full audit. None may enter this build,
  -- even indirectly through an otherwise operational utility.
  let bridges := [`Oath.Wasm.Replay.Pin, `Oath.Wasm.Replay.Validate,
    `Oath.X64.Replay.Pin, `Oath.X64.Replay.Validate] ++
    ["Adequacy", "Binding", "Bounded", "CallAdequacy", "CallDenotation", "CallEquiv",
     "CallLibrary", "CallQuotation", "CallReference", "CallRefusal", "Contracts",
     "Counterexamples", "Family", "FirstHit", "ImmutableAdequacy", "ImmutableArguments",
     "ImmutableCounter", "ImmutableDenotation", "ImmutableEquiv", "ImmutableLeaf",
     "ImmutableLibrary", "ImmutableRefusal", "ImmutableSpec", "ImmutableTotal",
     "LoopAdequacy", "LoopRefusal", "LoopRender", "LoopRoots", "LoopValues", "Numerals",
     "Observation", "Quoted", "Refuse", "Render", "Roots", "Sharing", "Specification"].map
       (Name.str `Oath.BIR.Generic)
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) || bridges.contains mod then
      throwError "operational modules transitively import {mod}"
  -- Checked is a structure in Generic.Roots, independent of the file name.
  if env.contains `Oath.BIR.Generic.Checked then
    throwError "dependent checker interface in operational modules"
  -- A new file or a detached import must not silently escape the check.
  let mut count : Nat := 0
  for dir in ["OathKernel/BIR", "Oath/Source", "Oath/Ground", "Oath/Wasm", "Oath/X64",
              "Oath/BIR/Generic"] do
    for path in ← (System.FilePath.mk dir).walkDir do
      unless path.extension == some "lean" do continue
      let mod ← moduleNameOfFileName path none
      if bridges.contains mod then continue
      unless (env.getModuleIdx? mod).isSome do
        throwError "operational module missing from import check: {mod}"
      count := count + 1
  -- These results must remain usable from the operational side of the
  -- boundary, including the visit evaluator used by authorization.
  for root in [`OathKernel.BIR.inspect_sound, `OathKernel.BIR.Visits.evaluate_sound,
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
