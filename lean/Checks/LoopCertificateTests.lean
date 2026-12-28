import Checks.LoopCertificates
import Checks.Loops
import Lean.Data.Json

/- The flat Blood step table and the nested Lean certificate must quote
   the same entry and admission witness, even on an enclosing resume. -/
namespace Checks.LoopCertificates
open Oath Oath.BIR.Generic

private def image (dir : System.FilePath) (label : String) : IO (List Nat) := do
  return (← Frame.readFile (dir / s!"{label}.bir") 65536).data.toList.map UInt8.toNat

private def omitBack : Loops.Path → Loops.Path
  | .resume k _ => .returned k (.lit 0)
  | .guard k c t => .guard k c (omitBack t)
  | .enter k e t => .enter k e (omitBack t)
  | .branch k c t f => .branch k c (omitBack t) (omitBack f)
  | t => t

private def contractChecks (dir : System.FilePath) : IO Unit := do
  let bytes ← image dir "countdown"
  let (m,ps) ← contract dir "countdown"
  let some a := Loops.recover bytes countdown.name 64 | throw (IO.userError "countdown link")
  let t := Loops.Contract.path countdown a
  require "countdown: checked Exact and Live" (checkModule 2000000 m ps &&
    Loops.Contract.validate countdown bytes 64 m && !Loops.Contract.validate countdown bytes 0 m)
  require "countdown: missing backedge"
    (!Loops.complete a.plan.cuts (omitBack a.path) && !(Loops.Contract.roots countdown (omitBack t)).matches m)
  for n in [0,1,7,255] do
    let visit := Loops.run .contract (Scalar.values [n]) a.path
    require "countdown: exclusion and visit bound" (decide (
      visit n = (if n == 0 then .denied else .fault) ∧
      visit (n+1) = (if n == 0 then .denied else .returned 0)))
  let f ← frameStart bytes 23
  let stuck := bytes.set (f+517) 0
  require "countdown: zero decrement"
    (result stuck countdown.name 1 64 8 .contract == some .fault &&
     !Loops.Contract.validate countdown stuck 64 m)

private def moveParam (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  let source := #["prove","Checks/move.blood","demo.mut_move_param"]
  let dump ← IO.Process.output {cmd := blood, args := source ++ #["--dump-obligations","--json"]}
  require s!"mut_move_param: {dump.stdout} {dump.stderr}" (dump.exitCode == 0)
  let report ← IO.ofExcept (Lean.Json.parse dump.stdout)
  let key ← IO.ofExcept (report.getObjValAs? String "subject")
  require "mut_move_param: subject" (key.length == 64)
  -- The countdown proof also applies when the parameter itself is the live cell.
  let template ← IO.FS.readFile "../examples/countdown.proof"
  let proof := r.dir / "mut_move_param.proof"
  IO.FS.writeFile proof ((template.replace "entry_KEY" s!"entry_{key.take 32}").replace
    "live_KEY" s!"live_{key.drop 32}")
  let out ← IO.Process.output {cmd := blood, args := source ++ #["--proof",proof.toString,
    "--budget","0","--emit-bir","--out",(r.dir / "mut_move_param.ocp").toString]}
  require s!"mut_move_param: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let (m,ps) ← contract r.dir "mut_move_param"
  let b ← image r.dir "mut_move_param"
  require "mut_move_param: checked proof and kernel fixture"
    (checkModule 2000000 m ps && b == (← faultBytes "mut_move_param"))
  require "mut_move_param: accept Move, refuse Inout and ParamInout independently"
    (loopMoveCases b fun wire _ => Loops.Contract.validate mutMoveParam wire 64 m)

private def repeatedChecks (dir : System.FilePath) : IO Unit := do
  let bytes ← image dir "repeated"
  let g ← graph dir "repeated"
  let m := Graph.statements g
  require "repeated: checked Terminates and Live"
    (checkGraph Graph.maxFuel g && Loops.Bounded.validate repeated bytes 32 m)
  let some (e,t) := first bytes 32 | throw (IO.userError "missing repeated entry")
  let test := probe e t (Scalar.Bounded.inputs 1) 2
  let rank := fun s : BIR.Values => 1-(s 1).num
  let inv := fun s : BIR.Values => (s 2).num == 2*(s 1).num
  require "repeated: invariant and strict descent on the selected transfer"
    (!test inv rank && test inv (fun _ => 0) && test (fun s => (s 2).num == 0) rank)
  let f ← frameStart bytes 17
  let stale := bytes.set (f+481) 10
  let bad ← faultGraph g "back"
  let wrong := point repeated.name 1 0
  require "repeated: checked stale translation matches only the changed image"
    (checkGraph Graph.maxFuel bad && result stale repeated.name 1 32 2 .frozen == some (.returned 0) &&
     !Loops.Bounded.validate repeated stale 32 m &&
     !Loops.Bounded.validate wrong bytes 32 (Graph.statements bad) &&
     Loops.Bounded.validate wrong stale 32 (Graph.statements bad))
  require "repeated: missing latch" (!Loops.Bounded.validate repeated (bytes.set (f+493) 6) 32 m)

private def sequence (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  let file := (r.dir / "sequence.ogp").toString
  let pin := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"
  let source := #["Checks/owned/sequence.blood","demo.sequence"]
  let spec := #["--oath","Checks/owned/sequence.oath","--expect-oath",pin]
  let cache := #["--cache",(r.dir / "sequence-cache").toString,"--budget","0","--json"]
  let first ← IO.Process.output {cmd := blood, args := #["prove"] ++ source ++ spec ++ cache ++
    #["--proof","Checks/owned/nest.proof","--emit-bir","--out",file]}
  require s!"sequence: {first.stdout} {first.stderr}"
    (first.exitCode == 0 && first.stdout.contains "\"cached\":false")
  let hit ← IO.Process.output {cmd := blood, args := #["prove"] ++ source ++ spec ++ cache}
  require s!"sequence cached Replay: {hit.stdout} {hit.stderr}"
    (hit.exitCode == 0 && hit.stdout.contains "\"cached\":true")
  let replay ← IO.Process.output {cmd := blood, args := #["replay"] ++ source ++ #[file] ++ spec}
  require s!"sequence explicit Replay: {replay.stdout} {replay.stderr}" (replay.exitCode == 0)
  let bytes ← image r.dir "sequence"
  let g ← graph r.dir "sequence"
  let m := Graph.statements g
  let name := Certificates.nameBytes "oath_input:demo.sequence"
  let some a := Loops.recover bytes name 128 | throw (IO.userError "sequence link")
  require "sequence: each cut forwards the live array"
    (a.plan.cuts.map (·.header) == [11,1,5] && a.plan.cuts.all fun cut =>
      cut.cells.head? == some (1,.bytes 2))
  require "sequence: nested and sequential visits, independent machine execution"
    (checkGraph Graph.maxFuel g && Loops.Bounded.validate (point name 1 1) bytes 128 m &&
      result bytes name 1 128 1 .frozen == some .fault &&
      result bytes name 1 128 2 .frozen == some (.returned 1) &&
      observed bytes name 1 90 .frozen == some (.word 1))

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  contractChecks dir
  moveParam r
  repeatedChecks dir
  sequence r
  IO.println "Checked v31 cuts, transfers, invariant and rank controls, exact roots and cached loop Replay"

end Checks.LoopCertificates
