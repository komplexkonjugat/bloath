import Oath.GraphFrame

/- The last declarations in linked artifacts carry the producer's subject
   labels. Read those exact strings from the consumer's frame pairs, so a
   different build image can be replayed without accepting stale literals
   from the exported module. No label establishes source correspondence. -/
open Oath

private def emit (file : String) (m : Module) (pair : Bool) : IO Unit := do
  let roles := if pair then ["equiv"] else ["live","entry"]
  for (role,i) in roles.zipIdx do
    let some d := m.reverse[i]? | throw (IO.userError s!"missing {file} {role}")
    IO.println s!"{file}.{role} {d.name}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the replay directory")
  let root : System.FilePath := dir
  for file in ["midpoint","midpoint_u32","remaining","first","countdown","recede"] do
    let s ← Frame.readFile (root / s!"{file}.ocs")
    let p ← Frame.readFile (root / s!"{file}.ocp")
    let .ok (m,_) := Frame.decode s p | throw (IO.userError s!"invalid {file} pair")
    emit file m false
  for file in ["double","repeated","bisect","split","equiv","bisect-split"] do
    let (s,p) ← Frame.graphFiles (root / s!"{file}.ogs") (root / s!"{file}.ogp")
    let .ok g := Frame.decodeGraph s p | throw (IO.userError s!"invalid {file} graph")
    let some last := g.getLast? | throw (IO.userError s!"empty {file} graph")
    emit file last.spec (file == "equiv" || file == "bisect-split")
