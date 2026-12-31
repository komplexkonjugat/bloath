import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Walk both statements and proofs in the installed environment, including
   private declarations and opaque bodies. Axiom reports alone do not
   distinguish the sort of an accessibility recursor's motive. -/
namespace Checks.AxiomAudit
open Lean

private def nonPropAcc (e : Expr) : Bool :=
  (e.find? fun
    | .const ``Acc.rec (u :: _) => !u.normalize.isZero
    | _ => false).isSome

private partial def visit (env : Environment) (n : Name) :
    StateT (Std.HashSet Name) (Except String) Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some decl := env.find? n | throw s!"missing dependency {n}"
  if n == ``WellFounded.fixF || (decl.isAxiom && n != ``propext && n != ``Quot.sound) then
    throw s!"unexpected dependency on {n}"
  for dep in decl.getUsedConstantsAsSet do
    if dep == ``Acc.rec && (nonPropAcc decl.type || (decl.value? true).any nonPropAcc) then
      throw s!"{n} uses Acc.rec outside Prop"
    visit env dep

-- Use the very same printed selections as the export. External also
-- requires exact parity with the checked-in inventory and nanoda headers.
def check (file : System.FilePath) : Elab.Command.CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let marker := "#print axioms "
  let roots := ((← IO.FS.readFile file).splitOn "\n").filterMap fun line =>
    if line.startsWith marker then some (line.drop marker.length).toString.trimAscii.toString.toName
    else none
  unless !roots.isEmpty && roots.eraseDups.length == roots.length do
    throwError "expected distinct theorem roots in {file}"
  let mut seen := {}
  for root in roots do
    unless (env.find? root).any (·.isTheorem) do throwError "expected theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext,``Quot.sound].contains ax do
        throwError "{root} depends on forbidden axiom {ax}"
    match (visit env root).run seen with
    | .error msg => throwError "{root}: {msg}"
    | .ok (_,next) => seen := next
  logInfo m!"Stock Lean: {roots.length} roots, {seen.size} declarations; no choice, fixF, sorryAx or non-Prop Acc.rec"

run_cmd
  let env := (← getEnv).setExporting false
  for bad in [``Classical.em,``Nat.strongRecOn,``WellFounded.fixF,``sorryAx] do
    if let .ok _ := (visit env bad).run {} then
      throwError "accepted forbidden dependency {bad}"
  unless nonPropAcc (mkConst ``Acc.rec [.one,.one]) &&
      !nonPropAcc (mkConst ``Acc.rec [.zero,.one]) do
    throwError "failed Acc.rec motive controls"

end Checks.AxiomAudit
