import Lean.Data.Json

/- From the repository root:
   lean --run proof/tests/WordCosts.lean build/bin/bloath proof
   The standalone oath.math.main executable can also be supplied directly. -/
open Lean

private def run (cli args : List String) (status : UInt32 := 0) : IO Json := do
  let cmd :: rest := cli | throw (IO.userError "expected the proof CLI")
  let r ← IO.Process.output {cmd, args := (rest ++ args ++ ["--dag","--json"]).toArray}
  unless r.exitCode == status do
    throw (IO.userError s!"{args}: exit {r.exitCode}: {r.stderr}{r.stdout.take 600}")
  IO.ofExcept (Json.parse r.stdout)

private def checkCost (phase : String) (item : Json) (nodes fuel : Nat) : IO Unit := do
  let name ← IO.ofExcept (item.getObjValAs? String "name")
  let work := item.getObjValD "work"
  let n ← IO.ofExcept (work.getObjValAs? Nat "nodes")
  let f ← IO.ofExcept (work.getObjValAs? Nat "fuel")
  IO.println s!"{phase} {name}: {n} nodes, {f} fuel"
  unless n < nodes && f < fuel do throw (IO.userError s!"{phase} {name}: exceeded cost limit")

private def bench (cli : List String) (file : String) (count nodes fuel : Nat) : IO Unit := do
  let report ← run cli ["bench",file,"--costs"]
  let b := report.getObjValD "benchmark"
  let direct ← IO.ofExcept (b.getObjValAs? Nat "check_fuel")
  let replay ← IO.ofExcept (b.getObjValAs? Nat "replay_fuel")
  unless report.getObjValD "verdict" == .str "CHECKED" && direct == replay do
    throw (IO.userError s!"{file}: inconsistent check and replay")
  let costs := report.getObjValD "costs"
  let elaboration ← IO.ofExcept (costs.getObjValAs? (Array Json) "elaboration")
  if elaboration.isEmpty then throw (IO.userError "missing elaboration costs")
  for pass in elaboration.push (costs.getObjValD "checking") do
    let phase ← IO.ofExcept (pass.getObjValAs? String "phase")
    let modules ← IO.ofExcept (pass.getObjValAs? (Array Json) "modules")
    let some root := modules.back? | throw (IO.userError "missing root module")
    let decls ← IO.ofExcept (root.getObjValAs? (Array Json) "declarations")
    unless decls.size == count do throw (IO.userError s!"{file}: wrong declaration count")
    checkCost phase root 12500 1000000
    for d in decls do checkCost phase d nodes fuel

private def reject (cli : List String) (file text old new : String) : IO Unit := do
  unless (text.splitOn old).length == 2 do throw (IO.userError s!"expected one occurrence: {old}")
  IO.FS.writeFile file (text.replace old new)
  let report ← run cli ["check",file] 1
  unless (report.getObjValD "diagnostic").getObjValD "code" == .str "arithmetic" do
    throw (IO.userError s!"expected arithmetic refusal: {old} to {new}")

-- Importing normalize must leave symbolic folds and user definitions available
-- to by_bv. A false equation in the word fragment still fails in arithmetic.
private def dispatch := r#"import normalize
import suffix
theorem closed_sat -> bor(16,5,shr(5,1)) == saturate(16,5,1) { by_bv }
theorem closed_refl -> bit_count(5,0,8) == bit_count(5,0,8) { by_bv }
def c -> Nat { 5 }
theorem def_sat -> bor(16,c,shr(c,1)) == saturate(16,c,1) { by_bv }
theorem closed_word -> bor(16,5,shr(5,1)) == 7 { by_bv }
"#

private def intervals := r#"import normalize
theorem mask5 -> Interval(capacity(5),pow2(5),fn(i) => i == i) { by_finite }
theorem power5 -> Interval(pow2(5),33,fn(i) => i == i) { by_finite }
theorem mask6 -> Interval(capacity(6),pow2(6),fn(i) => i == i) { by_finite }
theorem power6 -> Interval(pow2(6),65,fn(i) => i == i) { by_finite }
theorem empty -> Interval(32,capacity(5),fn(i) => Lt(i,0)) { by_finite }
theorem split -> Interval(capacity(5),33,fn(i) => Lt(i,33)) { by_finite }
"#

-- The guarded run uses the suffix lemmas without importing normalize.
private def guarded := r#"import invariants
theorem select_mask(x: Nat) ->
    band(64,x,capacity(64)) == band(64,x,0xFFFF_FFFF_FFFF_FFFF) { by_bv }
theorem guarded_word ->
    Returns(exact(capacity(64)),guard(le(capacity(64),capacity(64)),
        returned(0xFFFF_FFFF_FFFF_FFFF))) { by_bv }
"#

def main (cli : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  for entry in ← System.FilePath.readDir "math" do
    if entry.path.extension == some "proof" then
      IO.FS.writeBinFile (dir / entry.fileName) (← IO.FS.readBinFile entry.path)
  let source := (dir / "word_constants.proof").toString
  let text ← IO.FS.readFile "proof/tests/word_constants.proof"
  IO.FS.writeFile source text
  bench cli source 14 (32*64) (3000*64)
  let proof := (dir / "words.okp").toString
  let spec := (dir / "words.oks").toString
  discard <| run cli ["certify",source,"--out",proof]
  discard <| run cli ["export",source,"--out",spec]
  for subject in [source,spec] do discard <| run cli ["replay",subject,proof]
  -- Change one bit in each result. Reconstruct the changed statement
  -- independently before replaying the original detached proof.
  for (old,new) in [
      ("0x0102_0408_1020_4081 {","0x0002_0408_1020_4081 {"),
      ("0x01FF_FFFF_FFFF_FFFF {","0x01FF_FFFF_FFFF_FFFE {"),
      ("== 9 {","== 8 {"),
      ("== 0xFFFF_FFFF_FFFF_FFFF","== 0xFFFF_FFFF_FFFF_FFFE"),
      ("== 0x8000_0000_0000_0000","== 0x8000_0000_0000_0001"),
      ("== 0x3000_0000_0000_0000","== 0x3000_0000_0000_0001"),
      ("1_844_674_407_370","1_844_674_407_371"),
      ("Le(i,0x7FFF_FFFF_FFFF_FFFF)","Le(i,0x7FFF_FFFF_FFFF_FFFE)")] do
    reject cli source text old new
    discard <| run cli ["replay",source,proof] 1
  let file := (dir / "guards.proof").toString
  IO.FS.writeFile file guarded
  bench cli file 2 800 110000
  reject cli file guarded "le(capacity(64),capacity(64))" "le(capacity(64),capacity(63))"
  reject cli file guarded "returned(0xFFFF_FFFF_FFFF_FFFF)" "returned(0xFFFF_FFFF_FFFF_FFFE)"
  let folds := (dir / "dispatch.proof").toString
  IO.FS.writeFile folds dispatch
  bench cli folds 5 2048 192000
  reject cli folds dispatch "== 7 {" "== 6 {"
  let defs := (dir / "constants.proof").toString
  IO.FS.writeFile defs "import normalize\ndef c -> Nat { 5 }\ntheorem def_refl -> c == c { by_bv }\n"
  bench cli defs 2 2048 192000
  let edges := (dir / "intervals.proof").toString
  IO.FS.writeFile edges intervals
  bench cli edges 6 2048 192000
  reject cli edges intervals "Lt(i,33)" "Lt(i,32)"
