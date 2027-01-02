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

private def limit (env : Environment) : Nat := Id.run do
  let mut count := 0
  for _ in env.constants do count := count + 1
  return count

private def visit (env : Environment) (bound : Nat) (root : Name) :
    StateT (Std.HashSet Name) (Except String) Unit := do
  if (← get).contains root then return
  -- Mark at insertion: each declaration can enter the stack only once.
  modify (·.insert root)
  let mut pending := [root]
  for _ in [:bound] do
    let n :: rest := pending | return
    pending := rest
    let some decl := env.find? n | throw s!"missing dependency {n}"
    if n == ``WellFounded.fixF || (decl.isAxiom && n != ``propext && n != ``Quot.sound) then
      throw s!"unexpected dependency on {n}"
    for dep in decl.getUsedConstantsAsSet do
      if dep == ``Acc.rec && (nonPropAcc decl.type || (decl.value? true).any nonPropAcc) then
        throw s!"{n} uses Acc.rec outside Prop"
      unless (← get).contains dep do
        modify (·.insert dep)
        pending := dep :: pending
  unless pending.isEmpty do throw "dependency count exceeds environment size"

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
  let bound := limit env
  for root in roots do
    unless (env.find? root).any (·.isTheorem) do throwError "expected theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext,``Quot.sound].contains ax do
        throwError "{root} depends on forbidden axiom {ax}"
    match (visit env bound root).run seen with
    | .error msg => throwError "{root}: {msg}"
    | .ok (_,next) => seen := next
  logInfo m!"Stock Lean: {roots.length} roots, {seen.size} declarations; no choice, fixF, sorryAx or non-Prop Acc.rec"

run_cmd
  let env := (← getEnv).setExporting false
  let bound := limit env
  for bad in [``Classical.em,``Nat.strongRecOn,``WellFounded.fixF,``sorryAx] do
    if let .ok _ := (visit env bound bad).run {} then
      throwError "accepted forbidden dependency {bad}"
  unless nonPropAcc (mkConst ``Acc.rec [.one,.one]) &&
      !nonPropAcc (mkConst ``Acc.rec [.zero,.one]) do
    throwError "failed Acc.rec motive controls"

end Checks.AxiomAudit
