import Std

/- Run from lean/ with the pinned toolchain. Always check the universal
   results, OathKernel proofs, Refusal kernel smoke suite, standalone
   tests and independent nanoda verification when --external is passed. -/

private def run (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, env, stdin := .null }
  let status ← child.wait
  unless status == 0 do throw (IO.userError s!"{cmd} {args} exited {status}")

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
  let opts := args.takeWhile (·.startsWith "--")
  let args := args.drop opts.length
  unless opts.all (["--keep-lake","--external","--comparator"].contains ·) && opts == opts.eraseDups &&
      args.length ≤ 2 && !(args.any (·.startsWith "-")) do
    throw (IO.userError "usage: lean --run Verify.lean [--keep-lake] [--external] [--comparator] [PROOFS_DIR [BLOATH]]")
  unless Lean.versionString == "4.37.1" &&
      Lean.githash == "6be762c4573d467cf3159beda61a8e74cc269a36" do
    throw (IO.userError "use the pinned Lean 4.37.1 release")
  unless opts.contains "--keep-lake" do run "lake" #["clean"]
  run "lake" #["build","Oath","OathKernel","OathKernel.Dependent.Bridge","Oath.BIR.KernelWire","Oath.BIR.Counting",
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
    "oath-replay","oath-tests","oath-inventory"]
  run "lake" #["env","lean","-DwarningAsError=true","-M","4096","Audit.lean"]
  kernelUnit "Refusal"
  run ".lake/build/bin/oath-tests" args.toArray
  if opts.contains "--external" then
    run "lean" #["-DwarningAsError=true","--run","External.lean"] #[("OATH_PROOFS",args.head?)]
  if opts.contains "--comparator" then
    run "lean" #["-DwarningAsError=true","--run","Checks/AcceptanceComparator.lean"]
