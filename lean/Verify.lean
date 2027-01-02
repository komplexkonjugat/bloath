import Std

/- Run from lean/ with the pinned Lean and Blood toolchains. Check the universal
   results, OathKernel proofs, Refusal kernel smoke suite, standalone
   tests and independent nanoda verification when --external is passed. -/

private def run (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .null }
  let status ← child.wait
  unless status == 0 do throw (IO.userError s!"{cmd} {args} exited {status}")

-- Strip Lake's compound suffixes from the right: the module's own
-- filename may contain dots. A bare .trace or .hash also names a module.
private def moduleStem (file : String) : Option String := Id.run do
  let base := ((file.dropSuffix ".hash").dropSuffix ".trace").toString
  for ext in [".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig",
      ".c.o.export", ".c.o.noexport", ".c.o", ".bc.o", ".c", ".bc", ".o",
      ".setup.json", ".irsetup.json"] do
    if let some stem := base.dropSuffix? ext then return some stem.toString
  return if base != file then some base else none

-- A prefix cache hit can leave imports for deleted or renamed modules.
-- Both Lake output trees mirror the source directories.
private def pruneModules (dir src : System.FilePath) (depth : Nat) : IO Unit := do
  let depth + 1 := depth | throw (IO.userError s!"excessive cache depth: {dir}")
  for entry in ← dir.readDir do
    match (← entry.path.symlinkMetadata).type with
    | .dir => pruneModules entry.path (src / entry.fileName) depth
    | .file =>
      let some stem := moduleStem entry.fileName | continue
      let source := src / s!"{stem}.lean"
      let present := (← source.metadata.toBaseIO) matches .ok { type := .file, .. }
      -- Only kernelUnit may supply Refusal for this run.
      if !present || (src == "." && stem == "Refusal") then
        IO.FS.removeFile entry.path
    | _ => throw (IO.userError s!"unexpected cache entry: {entry.path}")

private def pruneLake : IO Unit := do
  let build := (← IO.currentDir) / ".lake/build"
  for dir in [build / "lib/lean", build / "ir"] do
    if ← dir.pathExists then
      unless (← IO.FS.realPath dir) == dir do
        throw (IO.userError s!"refusing to prune through a symlink: {dir}")
      pruneModules dir "." 128

-- Each reduction unit gets a fresh process. Lean's allocator cap is
-- independent of the measured peak resident set (GNU time, in KiB).
private def kernelUnit (name : String) (dir : Option String := none) : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "rss"
    IO.println s!"Kernel replay: {name}"
    run "lake" #["env","/usr/bin/time","-o",path.toString,"-f","%M",
      "lean","-DwarningAsError=true","-s","131072","-j","1","-M","4096",
      "-o",s!".lake/build/lib/lean/{name}.olean",s!"{name}.lean"] #[("OATH_PROOFS",dir)]
    let some peak := (← IO.FS.readFile path).trimAscii.toString.toNat?
      | throw (IO.userError s!"missing peak RSS for {name}")
    unless 0 < peak && peak < 3670016 do
      throw (IO.userError s!"{name}: expected peak RSS below 3.5 GiB, got {peak} KiB")
    IO.println s!"{name}: peak RSS {peak} KiB"

def main (args : List String) : IO Unit := do
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw (IO.userError "use the pinned Lean 4.37.1 release")
  if args == ["--prune-lake"] then return ← pruneLake
  let opts := args.takeWhile (·.startsWith "--")
  let args := args.drop opts.length
  unless opts.all (["--keep-lake","--external","--comparator"].contains ·) && opts == opts.eraseDups &&
      args.length ≤ 2 && !(args.any (·.startsWith "-")) do
    throw (IO.userError "usage: lean --run Verify.lean --prune-lake | [--keep-lake] [--external] [--comparator] [PROOFS_DIR [BLOATH]]")
  if opts.contains "--keep-lake" then pruneLake else run "lake" #["clean"]
  run "lake" #["build","Oath","OathKernel","Checks.AxiomAudit","Oath.BIR.Counting",
    "Oath.BIR.Validate","Checks.Views","Checks.Multisite","Checks.Scalars","Checks.Arrays",
    "Checks.Storage","Checks.Aggregates","Checks.CallStack","Checks.Floats","Checks.Simd",
    "Checks.Certificates","Checks.LoopCertificates","Checks.CallCertificates","Checks.SafetyPlans",
    "Checks.ReleaseCases","Checks.WordCases","Checks.Wasm","Checks.WasmExecution","Checks.WasmStructural",
    "Checks.WasmLinear","Checks.WasmHeap","Checks.WasmFloat","Checks.WasmWrappers",
    "Checks.WasmComplete","Checks.WasmLLVM","Checks.WasmLLVMLoops","Checks.WasmLLVMOptimized",
    "Checks.WasmFallback","Checks.WasmReplay","Checks.X64Elf","Checks.X64Decode",
    "Checks.X64Machine","Checks.X64Vector","Checks.X64ABI","Checks.X64Structural",
    "Checks.X64Storage","Checks.X64Heap","Checks.X64Numeric","Checks.X64Shared",
    "Checks.X64LLVM","Checks.X64Loops","Checks.X64Calls","Checks.X64Fallback","Checks.X64Replay",
    "Checks.NativeWireTests","Checks.ExpressivenessGate","Checks.ScalarAdequacyGate",
    "Checks.LoopsAdequacyGate","oath-replay-gate",
    "oath-expressiveness-gate","oath-scalar-gate","oath-loops-gate",
    "oath-replay","oath-tests","oath-inventory"]
  run "lake" #["env","lean","-DwarningAsError=true","Checks/OperationalImports.lean"]
  run "lake" #["env","lean","-DwarningAsError=true","-M","4096","Audit.lean"]
  kernelUnit "Refusal"
  -- Re-elaborate the compile-time controls even on a Lake cache hit.
  for (gate,exe) in [("ExpressivenessGate","expressiveness"),
      ("ScalarAdequacyGate","scalar"),("LoopsAdequacyGate","loops")] do
    run "lake" #["env","lean","-DwarningAsError=true",s!"Checks/{gate}.lean"]
    run s!".lake/build/bin/oath-{exe}-gate" #[]
  -- oath-tests also runs NativeWireTests and NativeReplayGate against
  -- live Blood vectors and the oath-replay binary built above.
  run ".lake/build/bin/oath-tests" args.toArray
  if opts.contains "--external" then
    run "lean" #["-DwarningAsError=true","--run","External.lean"] #[("OATH_PROOFS",args.head?)]
  if opts.contains "--comparator" then
    run "lean" #["-DwarningAsError=true","--run","Checks/AcceptanceComparator.lean"]
      #[("LEAN_NUM_THREADS",some "1")]
