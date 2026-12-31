import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- The installed Init implements Nat.strongRecOn via choice. Keep Lean's
   stock axiom reports, and trace every affected proof through actual
   declaration bodies. The independently checked implementation in
   External.lean may matter only below a theorem's proof, never to the
   computation of a statement. Track these two paths separately. -/
namespace Checks.AxiomAudit
open Lean

private abbrev Seen := Std.HashSet (Name × Bool)

private partial def visit (env : Environment) (n : Name) (proof : Bool) :
    StateT Seen (Except String) Unit := do
  if (← get).contains (n,proof) then return
  modify (·.insert (n,proof))
  let some decl := env.find? n | throw s!"missing dependency {n}"
  if n == ``Nat.strongRecOn then
    let some idx := env.getModuleIdxFor? n | throw "expected imported Nat.strongRecOn"
    unless proof && env.header.moduleNames[idx.toNat]! == `Init.WF do
      throw "Nat.strongRecOn outside an imported proof body"
    for dep in decl.type.getUsedConstants do visit env dep false
    return
  if n == ``Classical.choice || n == ``WellFounded.fixF then
    throw s!"unexpected dependency on {n}"
  if decl.isTheorem && !proof then
    for dep in decl.type.getUsedConstants do visit env dep false
  for dep in decl.getUsedConstantsAsSet do
    visit env dep (proof || decl.isTheorem)

def check (roots : Array Name) : Elab.Command.CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut seen : Seen := {}
  for root in roots do
    match (visit env root false).run seen with
    | .error msg => throwError "{root}: {msg}"
    | .ok (_,next) => seen := next
  if !roots.isEmpty && !seen.contains (``Nat.strongRecOn,true) then
    throwError "could not account for the reported use of choice"
  logInfo m!"Stock Init: {roots.size} proofs reach choice only via Nat.strongRecOn; External checks structural recursion"

-- Exercise both rejection paths independently of the selected roots.
run_cmd
  let env := (← getEnv).setExporting false
  for bad in [``Classical.em,``Nat.strongRecOn] do
    if let .ok _ := (visit env bad false).run {} then
      throwError "accepted forbidden dependency {bad}"

end Checks.AxiomAudit
