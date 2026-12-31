import Checks.WordCases
import Checks.Loops
import Checks.Counter

namespace Checks.WordCases
open Oath Oath.BIR

-- Replace the single arithmetic instruction, keeping its site fixed.
private def operations : IO Unit := do
  for a in [:256] do
    for b in [:256] do
      for (op,v) in [(9,a &&& b),(10,a ||| b),(11,a ^^^ b)] do
        require "byte bit operations" (Scalars.binary false op a b == some (.word v))
      for (op,v) in [(12,(a <<< b) % 256),(13,a >>> b)] do
        for (opcode,failure) in [(op,Scalars.Answer.trap 2 (some 17)),(op+20,.gap (some 17))] do
          require "byte shift" (Scalars.binary false opcode a b (if b < 8 then 2 else 1) ==
            some (if b < 8 then .word v else failure))

private def mutations : IO Unit := do
  let b ← faultBytes "words/clip"
  let f ← frameStart b 6
  malformed b f [("cast kind",115,2),("signed left operand",136,0),("shift width",134,1),
    ("truncation source",145,3),("truncation destination",146,2),("extend in place of truncate",147,1),
    ("bitcast in place of truncate",147,9),("read before definition",148,4),("widen via truncate",158,2)]
  let b ← faultBytes "words/count"
  let f ← frameStart b 5
  for code in [11,14,15,34,255] do
    require "unsupported word opcode" (!supported (b.set (f+128) code))
  require "only the inferred annotation changed" (b.set (f+128) 33 == (← faultBytes "words/inferred"))
  for (code,op,inf) in [(12,Bin.shl,false),(32,.shl,true),(13,.shr,false),(33,.shr,true)] do
    let p ← machine (b.set (f+128) code)
    for n in [0,1,7,8,9,255,256,263,264,2^63-1] do
      let k := n % 256
      let o := if k < 8 then Outcome.normal (if op == .shl then 2^k else 1 / 2^k)
        else if inf then .proofGap (some 1) else .trap .shiftOutOfBounds (some 1)
      require "shift mode and count" (run p n 0 .frozen 6 == some o)
  let b ← faultBytes "double"
  let f ← frameStart b 3
  for code in [9,10,12,13,32,33] do
    require "signed operand" (!supported (b.set (f+107) code))

open Oath.Term in
private def flags (r : Runner) (blood : String) : IO Unit := do
  for file in ["flag","flag_rule"] do
    IO.FS.writeFile (r.dir / s!"{file}.proof") (← IO.FS.readFile s!"Checks/words/{file}.proof")
  IO.FS.writeFile (r.dir / "words.proof") (← IO.FS.readFile "../math/words.proof")
  let pin := "cc44a48152cce702d7da3ddc7319bb6f4afea9ae60ab93fce8f6ae363eac6719"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/flag.blood","demo.flag",
    "--oath","Checks/words/flag.oath","--expect-oath",pin,"--proof",(r.dir / "flag.proof").toString,
    "--budget","0","--emit-bir","--out",(r.dir / "flag.ogp").toString]}
  require s!"flag: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "flag"
  raw r "64-bit folds" g true
  let b := (← Frame.readFile (r.dir / "flag.bir") 65536).data.toList.map UInt8.toNat
  let odd := glob 37 ⋆ (glob 79 ⋆ ♯0 ⋆ numeral 2) ⋆ numeral 1
  let c : Generic.Scalar.Bounded := ⟨(pointClaim "flag" 3 1).name,squareClaim.domain,
    lam N (glob 11 ⋆ N ⋆ odd ⋆ numeral 1 ⋆ Z),3⟩
  require "64-bit flags: entry and live" (c.verify b g &&
    !({c with function := lam N (numeral 1)} : Generic.Scalar.Bounded).verify b g)
  for n in [0,1,2,3,255,256,2^62,2^63-1] do
    require "64-bit flags: neighboring bit" (run (← machine b) n 0 .frozen 16 == some (.normal (n%2)))
private def linked (r : Runner) : IO Unit := do
  let some (_,blood) := r.executables | return
  flags r blood
  let pin := "9dbd8df31c3c8fa9be3ad86f102c88fb0f3c0d31e90eebd1f4b32bc30a6ee107"
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/turn.blood","demo.turn",
    "--oath","Checks/words/turn.oath","--expect-oath",pin,"--proof","Checks/words/turn.proof",
    "--budget","0","--emit-bir","--out",(r.dir / "turn.ogp").toString]}
  require s!"turn: {out.stdout} {out.stderr}" (out.exitCode == 0)
  let g ← graph r.dir "turn"
  raw r "word loop" g true
  let b := (← Frame.readFile (r.dir / "turn.bir") 65536).data.toList.map UInt8.toNat
  let c := pointClaim "turn" 1 1
  require "word loop: entry and live" (c.verify b g && !(pointClaim "turn" 1 0).verify b g &&
    !({c with witness := 0} : Generic.Scalar.Bounded).verify b g && !c.verify (← faultBytes "words/count") g)
  for n in [0,1,2,3,7,8,63,255,256,257,2^63-1] do
    let o := Outcome.normal (decide (n ≠ 0)).toNat
    require "word loop: execution" (run (← machine b) n 0 .frozen 4096 == some o &&
      LoopCertificates.result b c.name n 128 64 .frozen == some (.returned (decide (n ≠ 0)).toNat) &&
      LoopCertificates.result b c.name n 128 0 .frozen == some .fault)
  let pin := "ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3"
  let spec := {Certificates.double with name := checked.claim.name, witness := 3}
  let out ← IO.Process.output {cmd := blood, args := #["prove","Checks/words/count.blood","demo.count",
    "--oath","Checks/words/count.oath","--expect-oath",pin,"--proof","Checks/words/trap.proof",
    "--counterexample","8:trap","--budget","0","--emit-bir","--out",(r.dir / "shift.ocv").toString]}
  require s!"shift: {out.stdout} {out.stderr}" (out.exitCode == 1 && out.stdout.startsWith "REFUTED")
  let obs := Failure.trap .shiftOutOfBounds (some 1)
  let (bytes,g) ← Counter.checkScalar r r.dir "shift" pin spec 8 obs 4
  require "shift: a proof gap cannot prove a trap" (bytes == (← faultBytes "words/count") &&
    !spec.counter 8 obs (← faultBytes "words/inferred") g 4 &&
    !spec.counter 8 (.trap .overflow (some 1)) bytes g 4)

def tests (r : Runner) (dir : System.FilePath) : IO Unit := do
  operations
  mutations
  let base ← graph dir "repeated"
  for c in all do
    let b ← faultBytes s!"words/{c.wire}"
    let g ← faultGraph base s!"words/{c.label}"
    raw r s!"translator: {c.label}" g true
    require s!"{c.label}: exact faulty roots" (c.symbolic b && alteredRoots c.claim b g c.alter c.x 0 c.wrong)
    frozenDisagreement c.label b c.claim g c.x c.steps c.actual
    require s!"{c.label}: exact step count" (run (← machine b) c.x 0 .frozen (c.steps-1)).isNone
  linked r
  IO.println "Checked word widths, all byte pairs, shift modes and eight faulty translations"

end Checks.WordCases
