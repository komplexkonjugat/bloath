import Lean.Data.Json

/- From lean/, with Lean 4.37.1 on PATH:
     LEAN_NUM_THREADS=2 lean --run Checks/AcceptanceComparator.lean > comparator-report.json

   Lake adds Nat.land, Nat.lor and Nat.xor even to a trivial challenge.
   The installed Init implements their well-founded recursion using choice.
   Rebuild Init in the disposable project using Acc.rec and its graph proof.
   The toolchain, checkers, Oath sources and normal build stay unchanged.
   Lake builds and exports both modules from scratch under bubblewrap. -/
open System Lean

private def verifyHash (path : FilePath) (hash : String) : IO Unit := do
  let line ← IO.Process.run {cmd := "sha256sum",args := #[path.toString]}
  unless line.startsWith (hash ++ "  ") do throw (IO.userError s!"unexpected {path}: {line}")

private def prepare (dir src : FilePath) : IO Unit := do
  let inputs := #["Oath","Oath.lean","Challenge.lean","Solution.lean","lake-manifest.json",
    "lean-toolchain","comparator.json",(src / "Init").toString,(src / "Init.lean").toString]
  discard <| IO.Process.run {cmd := "cp",args := (#["-R"] ++ inputs).push dir.toString}
  let wf := dir / "Init/WF.lean"
  verifyHash wf "411940d536227263420d1bd1ed1b98e12c4dcb7ad93b13abab29e19fc08abf16"
  let defn := (← IO.FS.readFile wf).replace "(Classical.choice (FixGraph.nonempty F a)).val"
    "Acc.rec (motive := fun x _ => C x) (fun x _ ih => F x ih) a"
  IO.FS.writeFile wf (defn.replace "(Classical.choice (FixGraph.nonempty F acx)).property"
    "by\n    induction acx with\n    | intro y h ih => exact FixGraph.mk y (fun z hz => fixF F z (h z hz)) ih")
  verifyHash wf "57adcae0fe88313723d6307cc46aa5207a1d99f58c955da9fd454c3af539147a"
  let lakefile ← IO.FS.readFile "lakefile.toml"
  IO.FS.writeFile (dir / "lakefile.toml")
    (String.join ["bootstrap = true\n",lakefile,"\n[[lean_lib]]\nname = \"Init\"\n"])

private def targets (dir : FilePath) : IO Json := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "comparator.json")))
  let names ← IO.ofExcept (config.getObjValAs? (List String) "theorem_names")
  let expected := Json.mkObj [("challenge_module","Challenge"),("solution_module","Solution"),
    ("permitted_axioms",toJson ["propext","Quot.sound"]),("theorem_names",toJson names)]
  unless config == expected && !names.isEmpty && names.eraseDups == names do
    throw (IO.userError "unexpected comparator configuration or duplicate targets")
  for file in ["Challenge.lean","Solution.lean"] do
    let lines := (← IO.FS.readFile (dir / file)).splitOn "\n"
    let selected := lines.filterMap fun line => do
      let "theorem" :: name :: _ := line.splitOn " " | none
      return "Acceptance." ++ name
    unless selected == names do throw (IO.userError s!"{file}: comparator target mismatch")
  return expected.setObjVal! "definition_names" .null

private def receipt (config : Json) (text : String) : Except String Unit := do
  let result ← Json.parse text
  unless (← result.getObjValAs? Bool "sandboxed") &&
      (← result.getObjValAs? String "judgement") == "accepted" do throw "comparator rejected"
  let report ← result.getObjVal? "report"
  unless (← report.getObjVal? "config") == config do throw "reported comparator configuration changed"
  for field in ["compare_statements","check_axioms"] do
    let step ← report.getObjVal? field
    unless (← step.getObjValAs? String "judgement") == "success" do throw s!"{field} failed"
  let kernels ← (← report.getObjVal? "kernel_reports").getObj?
  let required := ["Lean default","Lean paranoid","lean4lean","nanoda","con-leche","con-ron"]
  unless kernels.size == required.length do throw "wrong number of kernels"
  for name in required do
    let some step := kernels.get? name | throw s!"missing kernel {name}"
    unless (← step.getObjValAs? String "judgement") == "success" do throw s!"{name} rejected"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  unless Lean.versionString == "4.37.1" do throw (IO.userError "expected Lean 4.37.1")
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing Lean bin directory")
  let some root := bin.parent | throw (IO.userError "missing Lean sysroot")
  prepare dir (root / "src/lean")
  let config ← targets dir
  let run ← IO.Process.output {
    cmd := (bin / "lake").toString,cwd := some dir,
    args := #["comparator","--paranoid","--json"],
    env := #[("PATH",some s!"{bin}:/usr/bin:/bin"),("LEAN_NUM_THREADS",some "2"),
      ("LEAN_PATH",none),("LEAN_SRC_PATH",none),("COMPARATOR_BWRAP",none)]}
  IO.print run.stdout
  unless run.exitCode == 0 do throw (IO.userError s!"lake comparator exited {run.exitCode}: {run.stderr}")
  IO.ofExcept (receipt config run.stdout)
