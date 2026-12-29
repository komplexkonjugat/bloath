import Checks.Loops
import Checks.Counter
import Oath.BIR.Validate
import Checks.LoopCertificates

/- The native tests generate six accepted raw proofs for incorrect
   translations of two linked programs. Here we reconstruct each edit
   independently and compare both roots and the actual observation. -/
namespace Checks.Owned
open Oath Oath.BIR

private def mutations (b : List Nat) : IO Unit := do
  let f ← frameStart b 17
  malformed b f [
    ("initializer element",268,1), ("initializer length",269,3), ("initializer source",270,4),
    ("whole slot destination",277,0), ("bitcast",324,1), ("store root",342,0),
    ("store depth",343,2), ("store projection",344,0), ("store index type",345,5),
    ("store element",346,1), ("store bounds",347,3), ("store source",348,2),
    ("ownership index",412,6), ("ownership mode",414,1), ("load index",422,6),
    ("load element",423,1), ("load mode",424,1)]
  -- Change only the safety mode. Inferred operations must still emit
  -- precisely the same obligation, but failure is a gap, never a trap.
  for (bytes,x,site) in [(b.set (f+312) 31,0,8), (b.set (f+347) 1,4,4),
                          ((b.set (f+414) 1).set (f+424) 1,2,13)] do
    let p ← machine bytes
    require s!"inferred operation {site}" (supported bytes &&
      run p x 0 .frozen 24 == some (.proofGap (some site)))


private def linked (r : Runner) (cellsBIR nestBIR : List Nat) : IO Unit := do
  let some (_,blood) := r.executables | return
  let pin := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/owned/nest.blood","demo.nest",
    "--oath","Checks/owned/nest.oath","--expect-oath",pin,"--proof","Checks/owned/nest.proof",
    "--budget","0","--emit-bir","--out",(r.dir / "nest.ogp").toString]}
  require s!"nested: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "nest"
  raw r "nested" g true
  let bytes := (← Frame.readFile (r.dir / "nest.bir") 65536).data.toList.map UInt8.toNat
  let c := pointClaim "nest" 1 1
  require "nested: v32 entry and live, complete array state"
    (Generic.Loops.Bounded.validate (LoopCertificates.point c.name 1 1) bytes 64 (Graph.statements g) &&
      LoopCertificates.result bytes c.name 1 64 2 .frozen == some (.returned 1))
  let choice : Validate.Selection := ⟨pin,"x86_64-unknown-linux-gnu","oath_input:demo.nest",none,1⟩
  let manifest ← IO.FS.readFile "Checks/owned/nest.oath"
  require "nested: the checked store is covered at 1"
    (Validate.inspect choice manifest g bytes [⟨0,7,3⟩] (some (bytes.set 883 1))).isOk
  require "nested: BIR, execution and live run" (bytes == nestBIR && c.verify bytes g &&
    !c.verify cellsBIR g && !(pointClaim "nest" 1 0).verify bytes g &&
    !({c with witness := 0} : Generic.Scalar.Bounded).verify bytes g)
  let pin := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
  let double := {Certificates.double with name := (pointClaim "cells" 0 0).name, witness := 3}
  for (name,x,text,observed) in [("value",3,"3:6",Failure.mismatch 6 1),
                                 ("trap",2,"2:trap",.trap .bounds (some 13))] do
    let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/owned/cells.blood","demo.cells",
      "--oath","Checks/owned/cells.oath","--expect-oath",pin,"--counterexample",text,
      "--proof",s!"Checks/owned/{name}.proof","--budget","0","--emit-bir","--out",
      (r.dir / s!"{name}.ocv").toString]}
    require s!"{name}: {out.stdout} {out.stderr}" (out.exitCode == 1 && out.stdout.startsWith "REFUTED")
    let (b,g) ← Counter.checkScalar r r.dir name pin double x observed 24
    require s!"{name}: exact owned program" (b == cellsBIR &&
      !double.counter x observed nestBIR g 64)
    if name == "trap" then
      let f ← frameStart b 17
      let gap := (b.set (f+414) 1).set (f+424) 1
      require "an inferred gap cannot confirm a trap" (!double.counter x observed gap g 24)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  let g ← graph dir "repeated"
  let b ← faultBytes "owned/cells"
  mutations b
  let f ← frameStart b 17
  let name := Certificates.nameBytes "oath_input:demo.cells"
  require "v32: distinct indices and read after write"
    (LoopCertificates.result b name 1 32 0 .frozen == some (.returned 0) &&
      LoopCertificates.result b name 3 32 0 .frozen == some (.returned 1))
  require "v32: wrong extent and out-of-bounds store"
    ((Generic.Loops.recover (b.set (f+269) 3) name 32).isNone &&
      LoopCertificates.result b name 4 32 0 .frozen == some .fault &&
      LoopCertificates.observed b name 4 13 .frozen == some (.trap 3 (some 4)))
  for (label,x,wrong,actual) in
      [("rem",0,1,Outcome.trap .divisionByZero (some 8)),
       ("store",4,0,.trap .bounds (some 4)), ("load",2,0,.trap .bounds (some 13)),
       ("index",1,1,.normal 0), ("stale",3,0,.normal 1)] do
    let altered ← faultGraph g s!"owned/{label}"
    require s!"v32: refuse altered {label}"
      (!Generic.Loops.Bounded.validate (LoopCertificates.point name x wrong) b 32 (Graph.statements altered))
    raw r s!"translator: {label}" altered true
    frozenDisagreement label b (pointClaim "cells" x wrong) altered x 21 actual
  let altered ← faultGraph g "owned/nest"
  raw r "translator: nested exit" altered true
  let nestBIR ← faultBytes "owned/nest"
  require "v32: refuse reset on outer continuation"
    (!Generic.Loops.Bounded.validate (LoopCertificates.point (Certificates.nameBytes "oath_input:demo.nest") 1 0)
      nestBIR 64 (Graph.statements altered))
  frozenDisagreement "nested exit" nestBIR (pointClaim "nest" 1 0) altered 1 60 (.normal 1)
  linked r b nestBIR
  IO.println "Checked owned byte transfers, guarded remainder, bounds and six faulty translations"

end Checks.Owned
