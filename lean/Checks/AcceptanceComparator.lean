import Lean.Data.Json
import Lake.Check.Axioms
import Lake.Check.Compare

/- From lean/, with Lean 4.37.1 on PATH:
     LEAN_NUM_THREADS=1 lean --run Checks/AcceptanceComparator.lean > comparator-report.json

   Stock Lake 4.37.1 compares a fixed set of kernel primitives in addition
   to the requested statements. Those extra roots include Nat.land, whose
   termination proof uses choice. Keep the complete sandboxed comparison.
   For five checkers in six configurations, export the selected closures
   from both modules in that same build, compare them again and check
   the two-axiom limit directly on the export sent to the checkers. -/
open System Lean

private def prepare (dir : FilePath) : IO Unit := do
  -- Cold-build from sources alone. Keep the aggregate modules and the
  -- dependent calculus out of the sandbox, even during the migration.
  let inputs := #["Oath","OathKernel","Challenge.lean","Solution.lean","lake-manifest.json",
    "lean-toolchain","comparator.json","lakefile.toml"]
  discard <| IO.Process.run {cmd := "cp",args := (#["-R"] ++ inputs).push dir.toString}
  let dependent := dir / "OathKernel/Dependent"
  if ← dependent.pathExists then IO.FS.removeDirAll dependent
  for mod in ["Consistency","Conversion","Elimination","Equal","Graph","Infer","Module",
      "Preservation","Primitives","Reduction","Relocation","Rewrite","Semantics","Syntax",
      "Typing","Universe","Values","Weak","Wasm/Replay/Pin","Wasm/Replay/Validate",
      "X64/Replay/Pin","X64/Replay/Validate"] do
    let path := dir / "Oath" / (mod ++ ".lean")
    if ← path.pathExists then IO.FS.removeFile path

private def targets (dir : FilePath) : IO Json := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "comparator.json")))
  let names ← IO.ofExcept (config.getObjValAs? (List String) "theorem_names")
  let expected := Json.mkObj [("challenge_module","Challenge"),("solution_module","Solution"),
    ("permitted_axioms",toJson ["propext","Quot.sound"]),("theorem_names",toJson names)]
  unless config == expected && names.length ≥ 32 && names.eraseDups == names do
    throw (IO.userError "unexpected comparator configuration or duplicate targets")
  for file in ["Challenge.lean","Solution.lean"] do
    let lines := (← IO.FS.readFile (dir / file)).splitOn "\n"
    let selected := lines.filterMap fun line => do
      let "theorem" :: name :: _ := line.splitOn " " | none
      return "Acceptance." ++ name
    unless selected == names do throw (IO.userError s!"{file}: comparator target mismatch")
  return expected.setObjVal! "definition_names" .null

private def accepted (text : String) : Except String Json := do
  let result ← Json.parse text
  unless (← result.getObjValAs? Bool "sandboxed") &&
      (← result.getObjValAs? String "judgement") == "accepted" do throw "sandboxed check rejected"
  return result

private def comparison (config result : Json) : Except String Unit := do
  let report ← result.getObjVal? "report"
  unless (← report.getObjVal? "config") == config do throw "reported comparator configuration changed"
  for field in ["build_challenge","build_solution","export_challenge","export_solution",
      "compare_statements","check_axioms"] do
    let step ← report.getObjVal? field
    unless (← step.getObjValAs? String "judgement") == "success" do throw s!"{field} failed"
  let kernel ← (← report.getObjVal? "kernel_reports").getObjVal? "Lean default"
  unless (← kernel.getObjValAs? String "judgement") == "success" do throw "comparator kernel rejected"

private def replay (result : Json) : Except String Unit := do
  let report ← result.getObjVal? "report"
  let check ← report.getObjVal? "check_axioms"
  unless (← check.getObjValAs? String "judgement") == "success" do throw "axiom report failed"
  let kernels ← (← report.getObjVal? "kernel_reports").getObj?
  let required := ["Lean default","Lean paranoid","lean4lean","nanoda","con-leche","con-ron"]
  unless kernels.size == required.length do throw "wrong number of kernels"
  for name in required do
    let some step := kernels.get? name | throw s!"missing kernel {name}"
    unless (← step.getObjValAs? String "judgement") == "success" do throw s!"{name} rejected"

-- Match Lake's read-only exporter sandbox. Never import a project
-- object into this driver; parse only the resulting NDJSON.
private def selected (bin dir : FilePath) (unit : String) (names : Array String) :
    IO LeanExport.ExportedEnv := do
  let some root := bin.parent | throw (IO.userError "missing Lean sysroot")
  let out ← IO.Process.output {
    cmd := "bwrap", stdin := .null, inheritEnv := false,
    env := #[("PATH",some s!"{bin}:/usr/bin:/bin"),("LEAN_NUM_THREADS",some "1")],
    args := #["--ro-bind","/","/","--tmpfs","/home","--tmpfs","/root","--tmpfs","/run/user",
      "--tmpfs","/tmp","--dir","/tmp/home","--dev","/dev","--proc","/proc","--clearenv",
      "--tmpfs","/run","--tmpfs","/var",
      "--ro-bind",root.toString,root.toString,"--ro-bind",dir.toString,dir.toString,
      "--setenv","HOME","/tmp/home","--setenv","PATH",s!"{bin}:/usr/bin:/bin",
      "--setenv","LEAN_NUM_THREADS","1","--setenv","LEAN_ABORT_ON_PANIC","1",
      "--unshare-all","--die-with-parent","--new-session","--chdir",dir.toString,"--",
      (bin / "lake").toString,"env",(bin / "leanexport").toString,unit,"--"] ++ names}
  unless out.exitCode == 0 && out.stderr.isEmpty do
    throw (IO.userError s!"{unit} export: {out.stderr}")
  let path := dir / (unit ++ ".ndjson")
  IO.FS.writeFile path out.stdout
  let env ← IO.FS.withFile path .read fun handle => LeanExport.parseStream (.ofHandle handle)
  let allowed := #[``propext,``Quot.sound]
  IO.ofExcept (Lake.Check.checkAxioms env (names.map String.toName) #[] allowed)
  for (name,decl) in env.constMap do
    if decl.isAxiom && !allowed.contains name then
      throw (IO.userError s!"{unit} export contains forbidden axiom {name}")
  return env

def main : IO Unit := IO.FS.withTempDir fun dir => do
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw (IO.userError "expected the pinned Lean 4.37.1 release")
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing Lean bin directory")
  let dir ← IO.FS.realPath dir
  prepare dir
  let config ← targets dir
  let lake := fun (args : Array String) => do
    let run ← IO.Process.output {
      cmd := (bin / "lake").toString,cwd := some dir, args := args.push "--json",
      env := #[("PATH",some s!"{bin}:/usr/bin:/bin"),("LEAN_NUM_THREADS",some "1"),
        ("LEAN_PATH",none),("LEAN_SRC_PATH",none),("COMPARATOR_BWRAP",none)]}
    unless run.exitCode == 0 do
      throw (IO.userError s!"lake {args} exited {run.exitCode}: {run.stderr} {run.stdout}")
    IO.ofExcept (accepted run.stdout)
  let compared ← lake #["comparator"]
  IO.ofExcept (comparison config compared)
  let names ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let challenge ← selected bin dir "Challenge" names
  let solution ← selected bin dir "Solution" names
  IO.ofExcept (Lake.Check.compareAt challenge solution
    (names.map String.toName ++ #[``propext,``Quot.sound]) #[] #[])
  let checked ← lake #["check","--paranoid","--from-export",(dir / "Solution.ndjson").toString]
  IO.ofExcept (replay checked)
  IO.println (Json.mkObj [("comparator",compared),("replay",checked)]).compress
