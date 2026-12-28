import Checks.Certificates
import Checks.Loops

/- Compare both reconstructed roles with the actual checked tables.
   The test on the fresh link also checks a cached and an explicit Replay
   of the same proof, independently of the distributed scalar examples. -/
namespace Checks.Certificates
open Oath Oath.BIR.Generic Oath.BIR.Generic.Scalar

private def image (dir : System.FilePath) (label : String) : IO (List Nat) := do
  return (← Frame.readFile (dir / s!"{label}.bir") 65536).data.toList.map UInt8.toNat

-- A closed beta expansion leaves the proof well typed. Only a comparison
-- with the consumer's reconstructed statement can reject this change.
private def changeRole (m : Oath.Module) (i : Nat) : IO Oath.Module := do
  let some r := m[i]? | throw (IO.userError "missing contract role")
  let n := r.statement.length
  return m.set i {r with statement := r.statement ++
    [.con .nat,.lam n (n-1),.con .zero,.app (n+1) (n+2)]}

private def fresh (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  let source := #["Checks/guarded.blood","demo.guarded"]
  let cache := #["--cache",(r.dir / "guarded-cache").toString]
  let file := (r.dir / "guarded.ocp").toString
  let first ← IO.Process.output {cmd := blood, args := #["prove"] ++ source ++ cache ++
    #["--emit-bir","--out",file,"--json"]}
  require s!"guarded: {first.stdout} {first.stderr}"
    (first.exitCode == 0 && first.stdout.contains "\"cached\":false")
  let hit ← IO.Process.output {cmd := blood, args := #["prove"] ++ source ++ cache ++
    #["--budget","0","--json"]}
  require s!"guarded cached Replay: {hit.stdout} {hit.stderr}"
    (hit.exitCode == 0 && hit.stdout.contains "\"cached\":true")
  let replay ← IO.Process.output {cmd := blood, args := #["replay"] ++ source ++ #[file]}
  require s!"guarded Replay: {replay.stdout} {replay.stderr}" (replay.exitCode == 0)
  let (m,ps) ← contract r.dir "guarded"
  let b ← image r.dir "guarded"
  require "guarded: linked entry and live" (checkModule 2000000 m ps && guarded.validate b 256 m)
  require "guarded: short circuit" (decide (
    result b guarded.name [0] 256 .contract = some .denied ∧
    result b guarded.name [1] 256 .contract = some (.returned 1)))
  for c in [reordered,impossible,{guarded with witness := [0]},{guarded with witness := [1,0]}] do
    require "guarded: changed consumer" (!c.validate b 256 m)
  for offset in [2,1] do
    let changed ← changeRole m (m.length-offset)
    require "guarded: raw proof still checks, contract role no longer matches"
      (checkModule 2000000 changed ps && !guarded.validate b 256 changed)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  for (label,c) in [("remaining",remaining),("midpoint_u32",midpoint)] do
    let b ← image dir label
    let (m,ps) ← contract dir label
    require s!"{label}: v31 entry and live"
      (checkModule 2000000 m ps && c.validate b 256 m && !c.validate b 0 m)
    require s!"{label}: changed precondition or promise"
      (!({c with pre := {value := .lit true}}).validate b 256 m &&
       !({c with post := .any}).validate b 256 m)
    if label == "midpoint_u32" then
      let reversed := flipBranch b
      require "midpoint: swapped edges" (!c.validate reversed 256 m && decide (
        observed reversed c.name [0,1] 5 .contract = some .denied ∧
        observed reversed c.name [1,0] 8 .contract = some (.gap (some 23))))
  let b ← image dir "double"
  let g ← graph dir "double"
  let bad := guardFault g (← guardFaultTables)
  require "double: signed guard required even with a checked replacement graph"
    (checkGraph Graph.maxFuel g && checkGraph Graph.maxFuel bad &&
      double.validate b 4 (Graph.statements g) && !double.validate b 4 (Graph.statements bad))
  require "double: malformed packed function"
    (b[119]? == some 178 && (V31.decodeModule (b.set 119 177)).isNone &&
      !double.validate (b.set 119 177) 4 (Graph.statements g))
  for (label,x,y) in [("clip",257,256),("parity",260,1),("parity",1,0)] do
    let bytes ← faultBytes s!"words/{label}"
    let name := nameBytes s!"oath_input:demo.{label}"
    require s!"{label}: signed word result" (decide (
      result bytes name [x] 24 .frozen = some (.returned y)))
  fresh r
  IO.println "Checked v31 scalar certificates, ordered clauses and independent entry and live roles"

end Checks.Certificates
