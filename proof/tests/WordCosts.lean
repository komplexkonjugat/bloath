import Lean.Data.Json

/- From the repository root:
   lean --run proof/tests/WordCosts.lean build/bin/bloath proof
   The standalone oath.math.main executable can also be supplied directly. -/
open Lean

private def run (cli args : List String) (status : UInt32 := 0) : IO Json := do
  let cmd :: rest := cli | throw (IO.userError "expected the proof CLI")
  let r ← IO.Process.output {cmd, args := (rest ++ args ++ ["--json"]).toArray}
  unless r.exitCode == status do
    throw (IO.userError s!"{args}: exit {r.exitCode}: {r.stderr}{r.stdout.take 600}")
  IO.ofExcept (Json.parse r.stdout)

private def bench (cli : List String) (file : String) (count : Nat) : IO Unit := do
  let report ← run cli ["bench",file]
  let b := report.getObjValD "benchmark"
  let direct ← IO.ofExcept (b.getObjValAs? Nat "check_fuel")
  let replay ← IO.ofExcept (b.getObjValAs? Nat "replay_fuel")
  let rows ← IO.ofExcept (b.getObjValAs? Nat "check_peak_nodes")
  let replayRows ← IO.ofExcept (b.getObjValAs? Nat "replay_peak_nodes")
  let moduleNodes ← IO.ofExcept (b.getObjValAs? Nat "module_nodes")
  let decls ← IO.ofExcept (report.getObjValAs? Nat "declarations")
  unless report.getObjValD "verdict" == .str "CHECKED" && direct == replay && rows == replayRows do
    throw (IO.userError s!"{file}: inconsistent check and replay")
  let elabFuel ← IO.ofExcept (b.getObjValAs? Nat "elaborate_fuel")
  IO.println s!"{file}: {decls} decls, {moduleNodes} nodes, {elabFuel} elab fuel, {direct} ticks, {rows} rows"
  unless decls >= count && direct > 0 && rows > 0 && moduleNodes < 50000 && direct < 2000000 && rows < 262144 do
    throw (IO.userError s!"{file}: exceeded cost limit")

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
  bench cli source 14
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
  bench cli file 2
  reject cli file guarded "le(capacity(64),capacity(64))" "le(capacity(64),capacity(63))"
  reject cli file guarded "returned(0xFFFF_FFFF_FFFF_FFFF)" "returned(0xFFFF_FFFF_FFFF_FFFE)"
  let folds := (dir / "dispatch.proof").toString
  IO.FS.writeFile folds dispatch
  bench cli folds 5
  reject cli folds dispatch "== 7 {" "== 6 {"
  let defs := (dir / "constants.proof").toString
  IO.FS.writeFile defs "import normalize\ndef c -> Nat { 5 }\ntheorem def_refl -> c == c { by_bv }\n"
  bench cli defs 2
  let edges := (dir / "intervals.proof").toString
  IO.FS.writeFile edges intervals
  bench cli edges 6
  reject cli edges intervals "Lt(i,33)" "Lt(i,32)"
