import Lean.Elab.Command

namespace Checks
open Lean

/-- Reject stale cached modules and dependencies outside the operational
    and native families, even if they supply no declarations to a proof. -/
def auditImports (env : Environment) : Elab.Command.CommandElabM Unit := do
  for mod in env.header.moduleNames do
    unless (`Oath).isPrefixOf mod || (`OathKernel).isPrefixOf mod do continue
    let path := System.FilePath.mk (mod.toString.replace "." "/" ++ ".lean")
    unless ← path.pathExists do throwError "import without source: {mod}"
    unless [`Oath.BIR, `Oath.Source, `Oath.Ground, `Oath.Wasm, `Oath.X64,
        `OathKernel.GraphCheck, `OathKernel.BIR, `OathKernel.Native,
        `OathKernel.Expressiveness, `OathKernel.Adequacy, `OathKernel.LoopsAdequacy,
        `OathKernel.Replay].any (·.isPrefixOf mod) ||
        [`Oath.Index, `Oath.Sharing, `Oath.SHA256].contains mod ||
        mod.getPrefix == `OathKernel do
      throwError "unexpected transitive import {mod}"

end Checks
