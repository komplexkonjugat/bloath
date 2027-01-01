import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path
import OathKernel.Expressiveness

/- Run from lean/ with `lake env lean --run Checks/ExpressivenessGate.lean`.
   The environment checks also run when building this module. The executable
   independently decodes and checks the consumer pins and detached proofs. -/
namespace Checks.ExpressivenessGate
open OathKernel OathKernel.Expressiveness

section
open Lean

-- Check that the designated application really uses the graph proof.
-- Only follow local dependencies: the frozen kernel cannot refer back
-- to these results. Each declaration enters the worklist at most once.
private def reaches (env : Environment) (localNames : Std.HashSet Name)
    (root target : Name) : Bool := Id.run do
  let mut seen : Std.HashSet Name := {root}
  let mut pending := #[root]
  for _ in [:localNames.size] do
    let some n := pending.back? | break
    pending := pending.pop
    let some ci := env.find? n | return false
    for dep in ci.getUsedConstantsAsSet do
      if dep == target then return true
      if localNames.contains dep && !seen.contains dep then
        pending := pending.push dep
        seen := seen.insert dep
  return false

run_cmd
  let env := (← getEnv).setExporting false
  let family := `OathKernel.Expressiveness
  let excluded := [`Oath.Consistency, `Oath.Conversion, `Oath.Elimination, `Oath.Equal,
    `Oath.Graph, `Oath.Infer, `Oath.Module, `Oath.Preservation, `Oath.Primitives,
    `Oath.Reduction, `Oath.Relocation, `Oath.Rewrite, `Oath.Semantics, `Oath.Syntax,
    `Oath.Typing, `Oath.Universe, `Oath.Values, `Oath.Weak, `OathKernel.Dependent]
  -- Inspect the entire loaded graph, even modules unused in any proof.
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "expressiveness transitively imports {mod}"
  for path in ← (System.FilePath.mk "OathKernel/Expressiveness").walkDir do
    unless path.extension == some "lean" do continue
    let mod ← moduleNameOfFileName path none
    unless (env.getModuleIdx? mod).isSome do
      throwError "module missing from the expressiveness umbrella: {mod}"
  -- Select by name and by defining module, including private helpers
  -- and generated equation theorems. No fixed list of audited roots.
  let mut localNames : Std.HashSet Name := {}
  let mut roots : Nat := 0
  for (n, ci) in env.constants do
    let owned := (env.getModuleIdxFor? n).any fun i =>
      family.isPrefixOf env.header.moduleNames[i.toNat]!
    unless owned || family.isPrefixOf n do continue
    localNames := localNames.insert n
    if ci.isAxiom then throwError "unexpected assumption {n}"
    unless ci.isTheorem do continue
    roots := roots + 1
    for a in ← collectAxioms n do
      unless a == ``propext || a == ``Quot.sound do
        throwError "{n} depends on forbidden assumption {a}"
  for (root, replay) in [
      (``GenericRel.advance, ``GenericRel.replay),
      (``Collections.slice_frame, ``Collections.replay),
      (``Permutation.insertion_count, ``Permutation.replay),
      (``Paths.pair_path, ``Paths.replay),
      (``Continuations.Machine.termination, ``Continuations.replay)] do
    unless (env.find? root).any (·.isTheorem) && (env.find? replay).any (·.isTheorem) &&
        reaches env localNames root replay do
      throwError "{root} must use {replay}"
  logInfo m!"Expressiveness: {roots} theorem closures within \{propext, Quot.sound}, \
    five replay dependencies, no legacy calculus imports"

end

-- Keep both streams well-framed and equally priced. Change a formula
-- reference in the actual rule or request, leaving all headers intact.
private def refused (label : String) (w : Witness) (pin proof : Bytes) : IO Unit := do
  let changed := ((w.pin ++ w.payload).zipWith (· != ·) (pin ++ proof)).count true
  unless w.pin.length == pin.length && w.payload.length == proof.length && changed == 1 do
    throw <| IO.userError s!"{label}: expected exactly one changed byte"
  unless (GraphCheck.preflight w.ticks pin proof).map (·.ticks) == some w.ticks do
    throw <| IO.userError s!"{label}: mutation changed preflight"
  if (GraphCheck.checkGraph w.ticks pin proof).isSome then
    throw <| IO.userError s!"{label}: changed graph accepted"

private def check (label : String) (w : Witness) (rules : List Nat) : IO Unit := do
  let some meter := GraphCheck.preflight GraphCheck.workCap w.pin w.payload
    | throw <| IO.userError s!"{label}: preflight refused"
  unless meter.ticks == w.ticks do
    throw <| IO.userError s!"{label}: unexpected charge {meter.ticks}"
  let some e := GraphCheck.checkGraph meter.ticks w.pin w.payload
    | throw <| IO.userError s!"{label}: replay refused"
  unless e.last.frame.publicRows == w.rows && e.last.proof == w.proofRows &&
      e.residual.isEmpty && e.state.batch.ticks == meter.ticks do
    throw <| IO.userError s!"{label}: wrong rows, residual assumptions or charge"
  if (GraphCheck.checkGraph (meter.ticks - 1) w.pin w.payload).isSome then
    throw <| IO.userError s!"{label}: short budget accepted"
  let changed := w.rows.map fun r => if r.op == 17 then {r with b := 1} else r
  unless (load changed).isSome do
    throw <| IO.userError s!"{label}: changed request is malformed"
  refused s!"{label} request" w (Job.singlePin changed) w.payload
  for op in rules do
    let some i := w.proofRows.findIdx? (·.op == op)
      | throw <| IO.userError s!"{label}: missing rule {op}"
    let proof := w.proofRows.modify i fun r => {r with b := 1}
    refused s!"{label} rule {op}" w w.pin (Job.singleProof proof)
  IO.println s!"{label}: {meter.ticks} ticks, residual = []; refused short budget, \
    changed request and changed rules {rules}"

def run : IO Unit := do
  check "GenericRel" GenericRel.witness [50]
  check "Collections" Collections.witness [38, 68]
  check "Permutation" Permutation.witness [70, 71]
  check "Paths" Paths.witness [55, 69]
  check "Continuations" Continuations.witness [38, 70]

end Checks.ExpressivenessGate

def main : IO Unit := Checks.ExpressivenessGate.run
