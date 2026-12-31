import Lean.Data.Json

/- Optional independent kernel check after the clean build. Export the
   named theorems with their full dependencies. Do not export the rest
   of the compiler environment, which includes unused axiom declarations. -/
open Lean

private def inventoryBin : System.FilePath := ".lake/build/bin/oath-inventory"

-- A universe suffix is part of the checked header, but two different
-- suffixes still cannot count as two declarations of the same name.
private def distinctRoots (names : Array String) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for header in names do
    let name := (header.splitOn ".{").headD ""
    if name.isEmpty || seen.contains name then return false
    seen := seen.insert name
  return !names.isEmpty

private def roots (file : System.FilePath) : IO (Array String) := do
  let marker := "#print axioms "
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let names := lines.filterMap fun line =>
    if line.startsWith marker then some (line.drop marker.length).toString.trimAscii.toString
    else none
  unless !names.isEmpty && names.all (· != "") && names.eraseDups.length == names.length do
    throw (IO.userError s!"empty or duplicate theorem selection in {file}")
  return names.toArray

-- Parse declaration headers only. A reference in another statement or a
-- longer name sharing its prefix cannot confirm a missing declaration.
private def header (line : String) : Option String := do
  guard (line.startsWith "theorem ")
  -- nanoda can print named binders before the result colon.
  let head :: _ :: _ := (line.drop 8).toString.splitOn " :" | none
  let head := (head.splitOn " (").headD ""
  let name ← match head.splitOn ".{" with
    | [n] => some n
    | [n,us] => do
      guard (us.endsWith "}")
      let params := ((us.dropEnd 1).toString.replace "," " ").splitOn " " |>.filter (· != "")
      guard (!params.isEmpty && params.eraseDups == params &&
        params.all fun u => u.toList.all (fun c => c.isAlphanum || c == '_'))
      some (n ++ ".{" ++ String.intercalate "," params ++ "}")
    | _ => none
  guard (!name.isEmpty && !name.contains ' ')
  return name

private def confirmed (names : Array String) (out : String) : Bool :=
  let lines := (out.splitOn "\n").filter (·.startsWith "theorem ")
  let parsed := lines.filterMap header
  distinctRoots names && distinctRoots parsed.toArray &&
  lines.length == names.size && parsed.length == names.size &&
    parsed.eraseDups.length == names.size && names.all parsed.contains

private def confirmationControls : Bool :=
  !confirmed #["T","T"] "theorem T : True\ntheorem U : True" &&
  !confirmed #["T","U"] "theorem T : True\ntheorem T : True" &&
  !confirmed #["T","U"] "theorem T : True\ntheorem T.{u} : True" &&
  !confirmed #["T","U"] "theorem T : True" &&
  !confirmed #["T"] "theorem T : True\ntheorem U : True" &&
  !confirmed #["T.{u,v}"] "theorem T.{v,u} : True"

-- Compile a pinned Init unit in an empty directory. Both hashes include
-- the entire source, including the signatures. Leave the installation and
-- Lake objects intact. nanoda checks the new bodies and all their users.
private def compileInit (bin dir : System.FilePath) (unit before after : String)
    (rewrite : String → String) : IO Unit := do
  let some root := bin.parent | throw (IO.userError "missing Lean sysroot")
  let source := root / "src/lean" / (unit ++ ".lean")
  let target := dir / (unit ++ ".lean")
  let verify := fun (file : System.FilePath) (hash : String) => do
    let line ← IO.Process.run {cmd := "sha256sum", args := #[file.toString]}
    unless line.startsWith (hash ++ "  ") do throw (IO.userError s!"unexpected {file}: {line}")
  verify source before
  IO.FS.createDirAll (target.parent.getD dir)
  IO.FS.writeFile target (rewrite (← IO.FS.readFile source))
  verify target after
  discard <| IO.Process.run {
    cmd := (bin / "lean").toString, cwd := some dir, env := #[("LEAN_PATH",none)],
    args := #["-j","1","-DwarningAsError=true","-o",unit ++ ".olean",unit ++ ".lean"]}

private def structuralInit (bin dir : System.FilePath) (artifacts : Bool) : IO Unit := do
  -- In Lean 4.37.1 even list indexing and testBit reach Nat.strongRecOn
  -- via the proof of Nat.div_le_self. Derive strong induction by ordinary
  -- recursion on a strict upper bound instead of WellFounded.fixF.
  compileInit bin dir "Init/WF"
    "411940d536227263420d1bd1ed1b98e12c4dcb7ad93b13abab29e19fc08abf16"
    "8925ade9a97b154bdc194e58666e3093b26b127742626a6b70093ca9936bdf64"
    (·.replace "Nat.lt_wfRel.wf.fix ind n" "Nat.rec (motive := fun k => ∀ i, i < k → motive i)
    (fun i h => (Nat.not_lt_zero i h).elim)
    (fun _ ih i hi => ind i (fun j hj => ih j (by exact Nat.lt_of_lt_of_le hj (Nat.le_of_lt_add_one hi))))
    (n+1) n (Nat.lt_succ_self n)")
  if artifacts then
    -- The optional nextStep proof also uses List.take_add. Its stock
    -- proof uses classical reasoning; induction suffices.
    compileInit bin dir "Init/Data/List/Nat/TakeDrop"
      "ebd45aab35c691689ea24b41bc45bd4e962c1a74d76def318db85b46840702b0"
      "35d99f599cce5f47636e4ff3b0ac6718c8dc94e3f04bd797ab60f0b45d0ec5a0"
      fun s =>
        let before := (s.splitOn "  suffices take (i + j)").headD ""
        let after := (s.splitOn "\ntheorem take_one").getLast?.getD ""
        before ++ "  induction i generalizing l with
  | zero => rw [Nat.zero_add, take_zero, drop_zero, nil_append]
  | succ i ih =>
    rw [Nat.succ_add]
    cases l with
    | nil => simp only [take_nil, drop_nil, nil_append]
    | cons a l => exact congrArg (a :: ·) ih

theorem take_one" ++ after
  -- A search path owns the whole Init prefix. Link only untouched units.
  let some root := bin.parent | throw (IO.userError "missing Lean sysroot")
  let lib := root / "lib/lean"
  let link := fun (subdir : String) (keep : String → Bool) => do
    let links := (← (lib / subdir).readDir).filter fun f => keep f.fileName
    discard <| IO.Process.run {
      cmd := "ln",
      args := #["-s"] ++ links.map (·.path.toString) ++ #[(dir / subdir).toString]}
  link "" (·.startsWith "Init.")
  link "Init" (fun n => !n.startsWith "WF." && (!artifacts || n != "Data"))
  if artifacts then
    link "Init/Data" (· != "List")
    link "Init/Data/List" (· != "Nat")
    link "Init/Data/List/Nat" (fun n => !n.startsWith "TakeDrop.")

private def check (modules names : Array String) (mode := "constructive") : IO Unit := IO.FS.withTempDir fun dir => do
  unless confirmationControls do throw (IO.userError "theorem confirmation controls failed")
  unless distinctRoots names do throw (IO.userError s!"{mode}: duplicate or empty combined roots")
  unless names.contains "Oath.X64.Replay.composed_sound" && names.contains "Refusal.x64_replay_compose" do
    throw (IO.userError "missing composed replay or refusal proof")
  let bin := (← IO.appPath).parent.getD "."
  let path := dir / "proofs.ndjson"
  let config := dir / "nanoda.json"
  structuralInit bin dir (mode == "full")
  let search := System.SearchPath.toString [dir,".lake/build/lib/lean"]
  let data ← IO.Process.output {
    cmd := (bin / "leanexport").toString, args := modules ++ #["--"] ++ names,
    env := #[("LEAN_ABORT_ON_PANIC",some "1"),("LEAN_PATH",some search)] }
  unless data.exitCode == 0 && data.stderr.isEmpty && data.stdout.contains "\"thm\":" do
    throw (IO.userError s!"failed to export Lean proofs: {data.stderr}")
  IO.FS.writeFile path data.stdout
  -- nanoda verifies the dependency closure, including all imported proof
  -- bodies. Request every root explicitly: missing declarations are fatal.
  let settings := fun (exportPath : System.FilePath) (targets : Array String) => Json.mkObj [
    ("export_file_path",toJson exportPath.toString),
    ("permitted_axioms",toJson ["propext","Quot.sound"]),
    ("unpermitted_axiom_hard_error",true),
    ("num_threads",1), ("stack_size_bytes",268435456),
    ("nat_extension",true), ("string_extension",true),
    ("pp_declars",toJson targets), ("pp_to_stdout",true), ("print_success_message",true)]
  IO.FS.writeFile config (settings path names).compress
  let inventory ← IO.Process.output {cmd := inventoryBin.toString, args :=
    #[mode,config.toString,path.toString,bin.toString]}
  unless inventory.exitCode == 0 do
    throw (IO.userError s!"{mode} theorem inventory: {inventory.stderr}")
  let headers := inventory.stdout.splitOn "\n" |>.filter (· != "") |>.toArray
  unless distinctRoots headers && headers.map (fun h => (h.splitOn ".{").headD "") == names do
    throw (IO.userError s!"{mode}: exported headers differ from selected roots")
  let invoke := fun () =>
    IO.Process.output {cmd := (bin / "nanoda_bin").toString, args := #[config.toString]}
  let result ← invoke ()
  unless result.exitCode == 0 && result.stdout.contains "declarations with no errors" do
    throw (IO.userError s!"nanoda rejected export ({result.exitCode}): {result.stderr}")
  unless headers.size == names.size && confirmed headers result.stdout do
    throw (IO.userError s!"{mode}: missing, extra or duplicate theorem confirmation")
  -- Negative control: the same policy must reject the installed recursor.
  let stock ← IO.Process.output {
    cmd := (bin / "leanexport").toString,
    args := #["Init","--","Nat.strongRecOn"], env := #[("LEAN_PATH",none),("LEAN_ABORT_ON_PANIC",some "1")]}
  unless stock.exitCode == 0 && stock.stderr.isEmpty do
    throw (IO.userError s!"failed to export stock Nat.strongRecOn: {stock.stderr}")
  let negative := dir / "stock.ndjson"
  IO.FS.writeFile negative stock.stdout
  IO.FS.writeFile config (settings negative #["Nat.strongRecOn"]).compress
  let denied ← invoke ()
  unless denied.exitCode != 0 && denied.stderr.contains "unpermitted axiom \"Classical.choice\"" do
    throw (IO.userError s!"unexpected result of nanoda axiom control: {denied.stderr}")
  let rebuilt := if mode == "full" then "Nat.strongRecOn, List.take_add" else "Nat.strongRecOn"
  IO.println s!"nanoda: {names.size} theorems and their dependencies (structural {rebuilt})"
  for line in result.stdout.splitOn "\n" do
    if line.startsWith "Checked " || line.startsWith "axiom " then IO.println line

private def checkWasmReplay (generic : Array String) : IO Unit := do
  unless generic.contains "Oath.Wasm.Replay.composed_sound" && generic.contains "Refusal.wasm_replay_compose" do
    throw (IO.userError "missing Wasm composed replay or refusal proof")
  unless ["visited","simulate","Fits.slot","slots","numeric_slots","aggregate_slots",
          "arguments","permitted","covered","relocate","square","authorized","validated",
          "arguments_eq","valid","strengthen","direct","loop","optimized","functions","finalOut",
          "leaf","lowered","binding","delivered","target","end_to_end","replayed"].all
            (fun n => generic.contains s!"Oath.Wasm.Replay.{n}") &&
       ["substituted","evidence","hidden"].all (fun n => generic.contains s!"Checks.Wasm.Replay.{n}") &&
       ["source","lock","original","release","batch","shift","unlinked","plan","graph","file",
        "sidecar","cache"].all (fun n => generic.contains s!"Refusal.wasm_replay_{n}") do
    throw (IO.userError "incomplete Wasm consumer replay or substitution controls")

private def checkInventory : IO Unit := do
  unless ← inventoryBin.pathExists do
    throw (IO.userError "missing oath-inventory; run `lake build oath-inventory`")
  -- The constructive inventory mode ignores legacy aggregate-only rows.
  -- No regular root may be hidden there, even if removed from the selection.
  for line in (← IO.FS.readFile "theorems.tsv").trimAscii.toString.splitOn "\n" do
    unless line.startsWith "C\t" || line.startsWith "F\t" do
      throw (IO.userError "expected only constructive and optional artifact roots")

def main (args : List String) : IO Unit := do
  checkInventory
  unless confirmed #["T","P.{u_1,u_2}"] "theorem T : True\ntheorem P.{u_1 u_2} :\n  True" &&
      header "theorem P.{u_1, u_2} (x : Nat) :" == some "P.{u_1,u_2}" &&
      !confirmed #["T.{u}"] "theorem T : True" &&
      !confirmed #["T"] "theorem T :\ntheorem T.{u} :" &&
      !confirmed #["T"] "theorem Tail : T" do
    throw (IO.userError "theorem header controls failed")
  let names ← roots "Audit.lean"
  unless names.size >= 293 &&
      ["Oath.action_replace","Oath.action_up","Oath.Red.betaMany","Oath.Ty.appMany",
       "Oath.checkModule_sound","Oath.consistency","Oath.module_consistency",
       "Oath.extension_consistency","Oath.checkModule_prefixes","Oath.Red.opaqueSlot",
       "Oath.Segments.chain","Oath.Term.reloc_sub","Oath.Embedding.opaque","Oath.table_reloc",
       "Oath.table_bound","Oath.Ty.relocate","Oath.Derives.relocate","Oath.Graph.imported_iff",
       "Oath.Graph.imported_at","Oath.Graph.statement_at","Oath.Graph.root_reaches",
       "Oath.Graph.slot_injective","Oath.LocalTables.counts","Oath.Segments.chainRelocated",
       "Oath.Segments.chainGraph","Oath.Segments.afterBlock","Oath.checkGraph_sound",
       "Oath.checkGraph_zero","Oath.checkGraph_prefixes","Oath.checkGraph_binding","Oath.checkGraph_opaque",
        "Oath.Examples.checked","Oath.Examples.derivation","Oath.Examples.opaque_stuck",
        "Oath.Examples.unused_cycle","Oath.Examples.wrong_index","Oath.Examples.ignored_branch",
        "Oath.Examples.diamond_order","Oath.Examples.diamond_checked",
        "Oath.Examples.diamond_derivable","Oath.Examples.diamond_sibling",
       "Oath.Examples.diamond_dependency","Oath.Examples.diamond_reordered",
       "Oath.Segments.table_stack","Oath.Segments.extend_bindings","Oath.Segments.chainBindings",
       "Oath.Segments.theoremStep","Oath.Segments.afterPart","Oath.Segments.finishParts",
       "Oath.Segments.Chunk.declareStep","Oath.Segments.splitStep","Oath.Model.sound","Oath.BIR.denied_iff",
       "Oath.BIR.Generic.Execution.closed","Oath.BIR.Generic.Execution.deterministic",
       "Oath.BIR.Generic.Execution.terminates","Oath.BIR.Generic.Immutable.observe_sound",
       "Oath.BIR.Generic.Scalar.Contract.refuse_denied","Oath.BIR.Generic.Scalar.walk_sound",
       "Oath.BIR.Generic.Scalar.binary_observation","Oath.BIR.Generic.Scalar.walk_fault",
       "Oath.BIR.Generic.Scalar.reconstructed",
       "Oath.BIR.Generic.Scalar.reconstruct_sound","Oath.BIR.checked_root",
       "Oath.BIR.checked_def","Oath.BIR.canonical_number","Oath.BIR.canonical_bit",
       "Oath.BIR.canonical_pair","Oath.BIR.path_number","Oath.BIR.path_bit",
       "Oath.BIR.Generic.Scalar.render_denotes","Oath.BIR.Generic.Scalar.correct",
       "Oath.BIR.Generic.Scalar.Contract.sound","Oath.BIR.Generic.Scalar.Bounded.sound",
       "Oath.BIR.Library.product","Oath.BIR.Library.quotient","Oath.BIR.Library.remainder",
       "Oath.BIR.Library.total","Oath.BIR.Library.correct","Oath.BIR.Library.admitted",
       "Oath.BIR.Library.onDomain","Oath.BIR.Library.mean",
       "Oath.BIR.Generic.Loops.reconstruct_sound","Oath.BIR.Generic.Loops.tuple_reads","Oath.BIR.Loop.pins_of_checked",
       "Oath.BIR.Loop.witness","Oath.BIR.Loop.Pins.finite","Oath.BIR.Loop.Pins.terminates",
       "Oath.BIR.Loop.Pins.exactRun","Oath.BIR.Loop.Pins.live","Oath.BIR.Loop.Pins.equalRuns",
        "Oath.BIR.Generic.Loops.family_denotes","Oath.BIR.Generic.Loops.Contract.adequate",
        "Oath.BIR.Library.guarded_rem","Oath.BIR.Library.number","Oath.BIR.Library.put_denotes",
         "Oath.BIR.Generic.Loops.Bytes.denotes","Oath.BIR.load_store_same","Oath.BIR.load_store_other",
         "Oath.BIR.Words.sub_fold","Oath.BIR.Words.power_denotes","Oath.BIR.Words.narrow_denotes",
         "Oath.BIR.Words.fold_denotes","Oath.BIR.Words.bit","Oath.BIR.Words.mask_test",
         "Oath.BIR.Words.store_bit","Oath.BIR.Generic.Scalar.Num.denotes",
         "Oath.BIR.Generic.Loops.indexGuard_iff","Oath.BIR.Generic.index_max",
         "Oath.BIR.Generic.Loops.apply_sound","Oath.BIR.Generic.Loops.Resumes.iterate_sound",
         "Oath.BIR.Generic.Loops.walk_sound","Oath.BIR.Generic.Loops.render_denotes",
         "Oath.BIR.Generic.Loops.quote_sound","Oath.BIR.Generic.Loops.Bounded.adequate",
         "Oath.BIR.Generic.Recursion.Side.quote_sound","Oath.BIR.Generic.Recursion.Side.mathematical_sound",
         "Oath.BIR.Generic.Recursion.Side.selected_signature","Oath.BIR.checked_claim",
         "Oath.BIR.checked_interface","Oath.BIR.checked_contract","Oath.BIR.checked_bounded",
          "Oath.BIR.checked_loop_contract","Oath.BIR.checked_loop_bounded",
          "Oath.BIR.checked_recursive_contract","Oath.BIR.checked_recursive_bounded",
           "Oath.BIR.checked_recursive_equiv","Oath.BIR.checked_recursive_reference",
           "Oath.BIR.checked_source","Oath.BIR.checked_specification","Oath.BIR.Pin.verified",
           "Oath.BIR.Pin.entry_bound","Oath.BIR.Pin.wrong_digest",
        "Oath.BIR.Generic.Scalar.Bounded.refuse_observation","Oath.BIR.Generic.Recursion.Comparison.sound",
        "Oath.BIR.Generic.Scalar.Bounded.checked","Oath.BIR.Generic.Scalar.Bounded.refuted",
         "Oath.BIR.bodyAt_eq","Oath.BIR.checked_immutable","Oath.BIR.checked_immutable_pair",
         "Oath.BIR.checked_immutable_total","Oath.BIR.checked_immutable_counter",
          "Oath.BIR.Counting.pairs_iff","Oath.BIR.Counting.primeSucc_iff","Oath.BIR.Counting.recurrence",
          "Oath.BIR.Counting.count_denotes","Oath.BIR.Counting.factor_test","Oath.BIR.Counting.bounded_spec",
          "Oath.BIR.Counting.substitution","Oath.BIR.Counting.point_refusal","Oath.BIR.Counting.small_counts"].all
            names.contains do
    throw (IO.userError "incomplete formal theorem selection")
  unless ["Public.covered","Public.table_uses","Public.has_role","Public.checked_equations",
          "Public.statement","Public.Realizes.transport","Public.Scalar.unique","Public.scalar_read",
          "Public.scalar","Public.scalarEdit","Public.recursive","Public.recursivePair","Public.recursiveEdit",
          "Public.recursiveReferenceEdit","Public.View.unique","Public.view_read","Public.enrich_pinned",
          "Public.synthesize","Public.view","Public.viewPair","Public.viewEdit","Public.totalEdit",
          "Generic.V31.decode_linked","Generic.Immutable.decoded","Generic.fetch_rewrite",
          "Generic.guard_passed","Generic.project_read","Generic.project_exact",
          "Generic.Batch.edit","Generic.Batch.viewEdit","Generic.Batch.Edit.nonidentity",
          "Generic.Execution.safe","Generic.step_iff","Generic.Execution.transport",
          "Generic.Batch.recovered","Generic.Batch.validated","Generic.Batch.sound",
          "Generic.Batch.Edit.preserve","Generic.Batch.Edit.denial",
          "Generic.Batch.Preserves.excludes_gap","Generic.Batch.uncovered",
          "Opt.Release.exact_candidate","Opt.Release.exact_link","Opt.Release.relative_execution",
          "Opt.Release.Bound.preserve","Opt.Release.Bound.denial",
          "Generic.Recursion.Prefix.outside","Generic.Recursion.Side.denies","Generic.Recursion.Side.rejected",
          "Generic.Recursion.scalar_entry","Generic.Recursion.loop_entry","Generic.Recursion.call_entry",
          "Generic.Recursion.Direct.interval_truth","Generic.Recursion.Direct.sound",
          "Generic.Recursion.Direct.refuse","Generic.Recursion.Direct.mismatch","Generic.Recursion.Direct.fault",
          "Generic.Recursion.Direct.diverges","Generic.Recursion.Direct.refuted",
          "Validate.directEdit","Validate.covers","Validate.requested"].all
            (fun n => names.contains s!"Oath.BIR.{n}") do
    throw (IO.userError "incomplete readout, translation validation or release correspondence proofs")
  let refusals ← roots "Refusal.lean"
  unless ["refuse_entry","observation","mismatch","mismatchView","guard_refused","branch_refused",
          "mul_refused","back_refused","rise_refused","field_refused","read_refused","call_refused",
          "point_mismatch","rem_refused","store_refused","load_refused","index_refused",
           "stale_refused","nest_refused","support_refused","edit_refused","projection_refused","cell_gap",
            "visits_run","late_run","late_gap","export_uncovered","scalar_uncovered","entry_traps","release_refused",
           "word_refusal","width_refused","mask_refused","arithmetic_refused","checked_refused",
           "inferred_refused","andOr_refused","neighbor_refused","proved_refused",
           "direct_refused","partial_refused","infinite_refused","interval_refused","total_refused",
           "budget"].all (fun n => refusals.contains s!"Refusal.{n}") do
    throw (IO.userError "incomplete universal refusal or kernel smoke suite")
  let base := #["Oath","Oath.Examples","Refusal","Oath.BIR.Counting","Checks.Multisite","Checks.Scalars",
    "Checks.Arrays","Checks.Storage","Checks.Aggregates","Checks.CallStack","Checks.Floats","Checks.Simd",
    "Checks.Certificates","Checks.LoopCertificates","Checks.CallCertificates","Checks.SafetyPlans",
    "Checks.Wasm",
    "Checks.WasmExecution",
    "Checks.WasmStructural",
    "Checks.WasmLinear",
    "Checks.WasmHeap",
    "Checks.WasmFloat",
    "Checks.WasmWrappers",
    "Checks.WasmComplete",
    "Checks.WasmLLVM",
    "Checks.WasmLLVMLoops",
    "Checks.WasmLLVMOptimized",
    "Checks.WasmFallback",
    "Checks.WasmReplay",
    "Checks.X64Elf",
    "Checks.X64Decode",
    "Checks.X64Machine",
    "Checks.X64Vector",
    "Checks.X64ABI",
    "Checks.X64Structural",
    "Checks.X64Storage",
    "Checks.X64Heap",
    "Checks.X64Numeric",
    "Checks.X64Shared",
    "Checks.X64LLVM",
    "Checks.X64Loops",
    "Checks.X64Calls",
    "Checks.X64Fallback",
    "Checks.X64Replay",
    "Oath.BIR.Validate","Checks.ReleaseCases"]
  let built ← IO.Process.output {cmd := "lake", args := #["--rehash","--no-build","build","oath-inventory"] ++
    (base.filter (· != "Refusal"))}
  unless built.exitCode == 0 do
    throw (IO.userError s!"stale Lean build: {built.stdout} {built.stderr}")
  let names := names ++ refusals
  let release := (["web_extent","linux_extent","Export.single","matched","verified","checked",
    "wrong_digest","paired_checked","relative_wide","compose","Rejects.transport","Rejects.ordinary",
    "batch_sound","exact_candidate","exact_link","relative_execution","Bound.preserve","Bound.denial",
    "Bound.scalar","Bound.direct","Bound.views"].map
      fun n => s!"Oath.BIR.Opt.Release.{n}") ++
      ["Oath.BIR.Validate.bound_checked","Oath.BIR.Validate.covers","Oath.BIR.Validate.requested"]
  let generic := names.filter fun n => n.startsWith "Oath.BIR.Generic." ||
    n.startsWith "Oath.Ground." || n.startsWith "Refusal.ground_" ||
    n.startsWith "Oath.Wasm." || n.startsWith "Checks.Wasm." || n.startsWith "Refusal.wasm_" ||
    n.startsWith "Oath.X64." || n.startsWith "Checks.X64Elf." || n.startsWith "Refusal.x64_" ||
    n.startsWith "Checks.X64Decode." ||
    n.startsWith "Checks.X64Machine." ||
    n.startsWith "Checks.X64Vector." ||
    n.startsWith "Oath.Source." || n.startsWith "Refusal.source_" ||
    n.startsWith "Checks.X64ABI." ||
    n.startsWith "Checks.X64Structural." ||
    n.startsWith "Checks.X64Storage." ||
    n.startsWith "Checks.X64Heap." ||
    n.startsWith "Checks.X64Numeric." ||
    n.startsWith "Checks.X64Shared." ||
    n.startsWith "Checks.X64LLVM." ||
    n.startsWith "Checks.X64Loops." ||
    n.startsWith "Checks.X64Calls." ||
    n.startsWith "Checks.X64Fallback." ||
    n.startsWith "Checks.X64Replay." ||
    release.contains n ||
    n.startsWith "Checks.Multisite." || n.startsWith "Checks.Scalars." || n.startsWith "Checks.Arrays." ||
    n.startsWith "Checks.Storage." || n.startsWith "Checks.Aggregates." || n.startsWith "Checks.CallStack." ||
    n.startsWith "Checks.Floats." || n.startsWith "Checks.Simd." || n.startsWith "Checks.Certificates." ||
    n.startsWith "Checks.LoopCertificates." || n.startsWith "Checks.CallCertificates." ||
    n.startsWith "Checks.SafetyPlans." ||
    ["Oath.BIR.Counting.bounded_spec","Oath.BIR.Counting.factor_test","Oath.BIR.Counting.count_denotes"].contains n ||
    n.startsWith "Refusal.batch_" || n.startsWith "Refusal.generic_"
  unless ["intact_iff","narrow_exact","run_sound","trap_excludes_return","requires_site","confirmed",
          "excludes","reference_diff","scalar_sound","view_sound","scalar_refutes","view_refutes"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.OCV.{n}") &&
      ["binding","point","observation","attribution","entry","outside","view_domain","literal"].all
            (fun n => generic.contains s!"Refusal.generic_ocv_{n}") do
    throw (IO.userError "incomplete counterexample execution or refusal proofs")
  unless release.all generic.contains &&
      ["links","covered","wide","refused","pool","extent","denied"].all
        (fun n => generic.contains s!"Refusal.batch_release_{n}") do
    throw (IO.userError "incomplete constructive release correspondence or controls")
  unless generic.contains "Refusal.generic_switch_keys" &&
      ["bits_range","digit_succ","bits_digit","Integer.positive","Integer.encode_range",
          "Integer.encode_nat","Integer.encode_value","Integer.halves","Integer.fits_iff",
          "Integer.value_fits","Integer.encode_small","Integer.encode_negative","Integer.value_encode",
          "Integer.representable","Integer.extend_signed","Integer.extend_unsigned","Integer.truncate",
          "Integer.bitcast","calculate_range","plain_range","checked_exact","arithmetic_exact",
          "Integer.value_mod","wrapping_arithmetic","divrem_zero","divrem_min","divrem_exact",
          "shift_excess","shift_exact","shift_wrap","logical_right","arithmetic_right",
          "bitwise","complement_sum","complement","Integer.order","comparisons",
          "tick_iff","write_frame","operand_iff","unary_steps","binary_step","unary_invalid",
          "binary_invalid","arithmetic_iff","arithmetic_success","arithmetic_failure","index_max",
          "entry_denied","caller_blame","own_blame","execute_rewrite","V31.arithmetic_tags",
          "V31.binary_tags","V31.negation_tags","V31.cast_tags","Legacy.profile","Legacy.fits",
          "Legacy.checked_nat","Legacy.binary","Legacy.cast","Legacy.denial"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["reached","linked_reached","overflow","words","invalid","caller","wrong_blame"].all
            (fun n => generic.contains s!"Checks.Scalars.{n}") &&
      ["midpoint","words"].all (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete constructive scalar execution or linked controls")
  unless ["fill_step","fill_invalid","owned_view","slice_view","owned_mismatch","slice_mismatch",
          "slice_lookup","length_step","checked_index","load_iff","load_step","store_step",
          "store_frame","read_after_write","access_invalid","immutable_store","shape_invalid",
          "index_invalid","source_invalid","element_invalid","V31.immutable_refused","V31.borrowed_write",
          "V31.instruction_action","V31.switchKey_iff","V31.switchCases_unique",
          "V31.slice_binding","V31.inout_store","V31.inout_open",
          "V31.Layout.inout_shape","V31.fill_decode",
          "V31.length_decode","V31.load_decode","V31.store_decode","V31.Layout.wordView_sound","Legacy.index_step",
          "Legacy.fill","Legacy.load","Legacy.store"].all (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["drive_reached","linked_reached","rows","slot_writes","malformed","refusals"].all
        (fun n => generic.contains s!"Checks.Arrays.{n}") &&
      ["arrays","views","view_refusal"].all (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete array, immutable view or memory correspondence proofs")
  unless ["bufNew_frame","buffer_live","buffer_mismatch","bufLen_step","bufField_frame","bufGet_step",
          "bufFilled_step","bufPush_step","bufTruncate_step","bufPop_frame","bufPop_empty",
          "V31.bufFilled_decode","V31.resize_decode","V31.resize_refused",
          "bufRead_after_write","buffer_bounds","buffer_max","buffer_invalid","buffer_index_invalid",
          "buffer_value_invalid","take_frame","vacant_slot","pureStore_frame","replace_length",
          "V31.Layout.bufferElem_exact","V31.bufNew_decode","V31.bufLen_decode","V31.buffer_decode",
          "V31.Layout.inout_word","V31.inout_buffer_word","V31.inout_object_open",
          "V31.buffer_max_refused","V31.wrapper_store","Memory.region_iff","Memory.exclusive",
          "Memory.loan_frame","loan_view","loan_buffer","loan_store","loan_bufSet","inactive_ticket",
          "loan_refused","Memory.close_child","Memory.unwind_enter","Memory.scope_write",
          "Memory.restore","Memory.unwind_frame","Reply.bad_permissions","Reply.invoke_scope","return_scope"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["invalid","rows","parameter_rows","object_guard","independent","scopes"].all
        (fun n => generic.contains s!"Checks.Storage.{n}") &&
      ["vec","storage_refusal","sink_drop","loans","borrow"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete buffer, ownership or scoped storage proofs")
  unless ["Form.unpack_pack","item_set","item_other","gather_field","read_after_make","extract_step",
          "Datum.read_after_write","Datum.sibling","update_frame","sibling_buffer","missing_field",
          "enum_recovery","active_payload","payload_refused","tag_refused","V31.EnumSwitch.field_exists",
          "V31.Layout.path_iff","V31.field_decode","V31.field_load","V31.field_store","V31.makeFields_decode",
          "V31.tuple_decode","V31.record_decode","V31.extract_decode","V31.enum_decode","V31.tag_decode",
          "V31.payload_decode","V31.variant_load","Legacy.pair_make","Legacy.pair_project",
          "Initializer.children_iff","Initializer.words_iff","Initializer.node_iff","Initializer.builds_iff",
          "Initializer.eval_iff","array_words","baked_frame","V31.Pool.unplain","V31.Pool.leaves",
          "V31.Pool.products","V31.Pool.record_fields","V31.constant_refused","V31.baked_decode",
          "V31.baked_open","V31.baked_unsupported","text_iff","text_byte","strConst_frame","strEq_frame",
          "strByte_step","strByte_bounds","strByte_invalid","strByte_wide","strByte_max",
          "V31.strByte_decode","V31.strByte_max_refused","V31.string_decode"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["field_rows","baked_rows","string_rows","byte_reached"].all
        (fun n => generic.contains s!"Checks.Aggregates.{n}") &&
      ["fields","variants","baked","text","data_refusal"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete aggregate, enum, baked constant or string proofs")
  unless ["arguments_frame","call_step","call_entry","resume_frame","return_step","top_return",
          "top_requires","requires_after_call","interrupt_step","open_call","V31.matched_iff",
          "V31.binding_typed","V31.Matched.slots","V31.call_typed","V31.linked_call",
          "V31.call_unresolved","V31.external_call","leave_depth","Reply.aligned","guard_depth",
          "checked_depth","execute_depth","Balanced.next","step_depth","reachable_depth",
          "Reachable.append","V31.fetch_summary","V31.body_fetch","V31.internal_step",
          "V31.Concrete.reachable","V31.summary_return","V31.Concrete.project","V31.concrete_return",
          "V31.result_typed","V31.closed_return","Legacy.frame_write","Legacy.report_call",
          "Legacy.report_resume","Legacy.report_return","Legacy.report_entry","Legacy.report_requires",
          "Legacy.report_trap"].all (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["recursive_return","wrong_resume","stack_controls","replies","open_replies","helper_return"].all
        (fun n => generic.contains s!"Checks.CallStack.{n}") &&
      ["helper","nested","blame","call_refusal"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete linked call, continuation, summary or blame proofs")
  unless ["FP.halfway","FP.below_half","FP.above_half","FP.ofWidth_iff","FP.mag_lt","FP.sign_lt",
          "FP.infinity_lt","FP.nan_lt","FP.negate_lt","FP.pack_lt","FP.round_lt","FP.root_lt",
          "FP.binary_lt","FP.comparison_lt","FP.math_lt","FP.toInt_lt","FP.convert_lt","FP.sign_mag",
          "FP.negate_twice","FP.Op.eval_width","FP.Op.step","FP.Op.refused","FP.move_iff",
          "FP.binary_iff","FP.math_iff","FP.bitcast_roundtrip","V31.float_literal","V31.float_unary",
          "V31.float_binary","V31.float_convert","V31.view_load_decode","V31.Layout.floatView_sound",
          "V31.view_length_decode","V31.float_indexed","V31.floatWrite_sound","V31.unmodeled_row",
          "Batch.request_refuses_next"].all (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["arithmetic","comparisons","math_results","cast_results","transport_bits","memory","malformed",
        "open_guard","converted_index"].all (fun n => generic.contains s!"Checks.Floats.{n}") &&
      ["floats","float_refusal"].all (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete scalar float, bitcast, element access or refusal proofs")
  unless ["Simd.read_iff","Simd.readMask_iff","Simd.mask_roundtrip","Simd.binary_at","Simd.select_at",
          "Simd.binary_words","Simd.select_words","Simd.reduce_order","Simd.move_iff","Simd.splat_iff",
          "Simd.binary_iff","Simd.select_iff","Simd.reduce_iff","Simd.eval_typed","Simd.step",
          "Simd.refused","Simd.refuses_next","V31.FloatOp.sound","V31.simd_transport","V31.Lanes.adequate"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["arithmetic","mask_select","reduction_order","transport_bits","malformed","open_guard"].all
            (fun n => generic.contains s!"Checks.Simd.{n}") &&
      ["simd","simd_refusal"].all (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete register SIMD, mask, reduction or refusal proofs")
  unless ["Execution.prepend","Execution.next","Execution.suffix","Execution.terminates","Execution.finish",
          "Execution.unique","Execution.deterministic","Execution.closed","Execution.no_request",
          "Execution.first_fault","Execution.selected","Checked.roots","Checked.mean","Roots.unique"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["Pred.invert_eval","Clause.short_circuit","Clause.guard_eval","divide_eval","binary_pass","apply_sound","step_sound",
       "walk_sound","initial_valid","reconstruct_sound","compact_denotes","half","capacity","fits",
       "division","divmod","power","narrow","zip","Num.denotes","Pred.denotes","branch_denotes",
       "sub_render","render_denotes","admitted","correct","onDomain","Promise.sound","witness_represents",
       "instantiate","linked","Total.refuse","Total.closed","Contract.Point.total","Contract.sound",
       "Contract.adequate","Bounded.sound","Bounded.adequate","malformed","different_roots","reject_root",
       "Contract.refuse_root","Contract.at_link","Contract.refuse_denied","Contract.refuse_undefined",
       "Contract.refuse_promise","Contract.refuse_fault","Contract.refuse_request","Bounded.refuse_root",
       "Bounded.refuse"].all (fun n => generic.contains s!"Oath.BIR.Generic.Scalar.{n}") &&
      ["double_spec","order","reordered_refused","altered_refused","observed_stop","wrong_branch","runs"].all
        (fun n => generic.contains s!"Checks.Certificates.{n}") &&
      ["certificate","move_certificate","inout_refusal","clause_refusal","branch_refusal",
       "frame_refusal","role_refusal"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete v33 execution certificates, contract adequacy or refusal proofs")
  unless ["Cond.invert_eval","Word.rhs_eval","Item.lift_valid","Item.lift_datum","indexGuard_iff",
          "Word.sub_code","Bytes.sub_code","Cond.sub_code","Word.denotes","Bytes.denotes","Cond.denotes",
           "Agrees.goto","Agrees.write","Agrees.drop","initial_agrees","gather_schema","capture_read",
           "array_read","inputWords_read","inputWords_eval","words_read","words_length","Element.loaded_word",
           "Agrees.flagArgs","Agrees.data","FirstHit.sub_code","FirstHit.read","FirstHit.sound",
          "gather_read","Agrees.snapshot","Agrees.num","Agrees.bit","Agrees.bytes","emit_sound","scalar_sound",
          "apply_sound","step_sound","check_pass","linked","Resumes.iterate_sound","walk_sound","reconstruct_sound",
          "Item.sub_code","sub_tuple","tuple_reads","sub_render","sub_family","iterate_denotes","render_denotes",
          "family_denotes","pins_of_checked","witness","finite","terminates","exactRun","live","guarded_eval",
          "Contract.goal_sub","Contract.sound","Contract.adequate","Bounded.sound","Bounded.adequate",
          "Progress.bound","Progress.finite","Progress.decreases","Progress.preserves","ranked_execution",
          "nondecreasing","altered_invariant","complete_of_reconstruct","missing_backedge","stale_slot",
          "missing_live","wrong_extent","outside","Contract.refuse_root","Contract.at_link","Contract.refuse_infinite",
          "Bounded.refuse_root","Bounded.at_link","Bounded.refuse","Bounded.refuse_infinite"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.Loops.{n}") &&
      ["repeated_spec","point_spec","runs","first_adequate","refuse_hit","refuse_point","probe_refuses"].all
        (fun n => generic.contains s!"Checks.LoopCertificates.{n}") &&
      ["bounded_spec","factor_test","count_denotes"].all (fun n => generic.contains s!"Oath.BIR.Counting.{n}") &&
      ["loop_certificate","backedge_refusal","stale_refusal","extent_refusal","store_refusal",
       "rank_refusal","invariant_refusal","scan_certificate","scan_refusal"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete v33 loop, ranking, owned array or refusal proofs")
  unless ["Loops.equalRuns","Loops.quote_sound","Family.goal_sub","Family.contract_sound","Family.sub_args",
          "Family.Sound.finish","Family.bounded_sound","Execution.safe","Execution.edited"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["read","Live.write","Valid.write","realize_write","Valid.drop","realize_drop","lifted_num",
       "lifted_pred","lifted_item","Live.lift","Valid.lift","realize_lift","bind_result","bind_sound",
       "num_read","Valid.num","bit_read","scalar_sound","apply_sound","step_sound","linked","initial_valid",
       "formal_valid","actual_sound","pushed","resumed","output_sound","check_pass","walk_sound",
       "recur_sound","entry_sound","reconstruct_sound","close_sound","pins_of_checked","sub_render",
       "Body.sub_stepTerm","Body.sub_entryTerm","Body.sub_withDepth","Body.sub_family","apply_next",
       "Body.apply_entry","Body.apply_step","Body.apply_family","render_denotes","recur_denotes",
       "Body.denotes","quote_sound","Contract.adequate","checked_extensions","Bounded.sound",
       "Bounded.adequate","Comparison.sound","Comparison.adequate","Side.linked","Side.constant_sound",
       "Side.quote_sound","Side.sound","Endpoint.scalar_eval","Endpoint.loop_eval","Prefix.branch_refuses",
       "Prefix.denial_sound","Prefix.above","Prefix.outside","Prefix.scalar","Prefix.loop","Prefix.calls",
       "Side.denies","Direct.sound","Direct.adequate","demanded","Progress.bound",
       "Progress.decreases","nondecreasing","unchanged","sibling","wrong_caller","Contract.refuse_root",
       "Contract.at_link","Contract.refuse_infinite","Contract.refuse_fault","Contract.refuse_depth",
       "Bounded.refuse_root","Bounded.at_link","Bounded.refuse","Bounded.refuse_infinite"].all
        (fun n => generic.contains s!"Oath.BIR.Generic.Recursion.{n}") &&
      ["observed_stop","runs","recede_point","stationary_refused","rise_spec","field_spec","refuse"].all
        (fun n => generic.contains s!"Checks.CallCertificates.{n}") &&
      ["recursive_certificate","recursive_move","recursive_rank","recursive_blame","recursive_target",
       "call_order","call_rows","bool_helpers","argument_refusal",
       "recursive_sibling","recursive_faults","linked_helper","restricted"].all
        (fun n => generic.contains s!"Refusal.generic_{n}") do
    throw (IO.userError "incomplete v33 recursive execution, substitution or call refusal proofs")
  unless generic.contains "Oath.BIR.Generic.Execution.transport" &&
      ["decoded","narrow_iff","Borrowed.stable","Borrowed.write","initial_sound","lift_word","lift_cond",
       "bind_sound","snapshot_sound","uniform_of_recover","read_word","call_args","load_word","access_sound",
       "check_pass","walk_sound","visits_sound","recover_sound","pins_of_checked","quote_has","quote_closed",
       "Pins.sequence","Pins.length","Pins.elements","Pins.read","Pins.trunc","Pins.readTest","Pins.callTest",
       "Pins.legal","Pins.specialize","sub_render","Effect.denotes","render_denotes","Body.sub_family",
       "Body.apply_family","Body.denotes","leaf_denotes","leaf_implements","Callee.selected","Callee.covered",
       "Callee.sound","linked","family_denotes","Spec.specialize","Spec.post_sound","Spec.safe_denotes",
       "Spec.sound","Spec.roots_sound","Spec.adequate","Spec.refuse","Spec.swap_sound","Spec.substitution",
       "observe_sound","Spec.counter_sound","Spec.refutes","Total.specialize","Total.adequate","Total.refuse",
       "AttributedTrap.exact_exit","runTrap_sound","Spec.trap_refutes",
       "dispatch_relative","relocate","Callee.relocate","Spec.Adequate.relocate","Total.Adequate.relocate",
       "batch_change","Change.preserve","Borrowed.swapped","wrong_extent","wrong_width","wrong_callee",
       "read_operands","stale_read","above_maximum","Callee.refuse_leaf","Spec.at_link","Spec.refuse_root",
       "Spec.refuse_signature","Total.refuse_root","Spec.refuse_caller"].all
        (fun n => generic.contains s!"Oath.BIR.Generic.Immutable.{n}") &&
      ["trace","refusal","runs","certificate","swap","extent","wire","total","faults","attribution","outside"].all
        (fun n => generic.contains s!"Refusal.generic_immutable_{n}") do
    throw (IO.userError "incomplete v33 immutable execution, substitution, totality or refusal proofs")
  unless ["Entry.Pin.bound","Entry.Pin.changed","Entry.Pin.wrong_signature","Entry.Pin.wrong_witness",
          "Entry.Pin.wrong_mutability","Entry.convention","Entry.wrong_convention","Entry.wrong_slot",
          "Recursion.Side.contract_sound","Recursion.Side.mathematical_sound","Recursion.Side.mathematical_pins",
          "Counter.observed","Counter.disagrees","Counter.linked","Counter.contract_trap","Counter.point_sound",
          "Counter.mathematical_failure","Counter.reference_failure","Specification.adequate",
          "Specification.bound","Specification.sound","Specification.changed_reference",
          "Specification.wrong_constructor","Specification.wrong_admission","Specification.wrong_domain",
          "Specification.wrong_digest","Specification.wrong_bodies","Specification.wrong_roots",
          "Specification.wrong_equality"].all (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
       ["selection","reference","domain","pin","admission","conventions","image","roles"].all
         (fun n => generic.contains s!"Refusal.generic_spec_{n}") do
    throw (IO.userError "incomplete v33 specification binding, entry pin or refusal proofs")
  unless ["Write.framed","Write.transport_sound","Write.alias_sound","Write.sound",
          "Satisfies.established","covers_state_sound","refine_sound","cover_edge_sound",
          "cast_sound","div_safe","neg_safe","predict_sound","mask_le","wrapping_sound",
          "binary_sound","comparison_sound","assign_sound","arithmetic_sound","transfer_sound",
          "initialized","metadata","checked_blocks","Prefix.scanned","Invariant.head","start",
          "exit_sound","preserves","inductive_plan","at_target","sound","equivalent","recovered",
          "validate_sound","Write.invalidates","missing_predecessor","missing_branch",
          "wrong_layout","missing_target","unsafe_visit","invalid_transfer"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.Safety.{n}") &&
         ["accepted","visits","all_visits"].all (fun n => generic.contains s!"Checks.SafetyPlans.{n}") &&
         ["predecessor","difference","width","signedness","guard","transfer"].all
            (fun n => generic.contains s!"Refusal.generic_safety_{n}") do
    throw (IO.userError "incomplete scalar safety induction, loop or refusal proofs")
  unless ["scalarTransfer_sound","Write.install_sound","Write.object_sound","Typed.initial","Typed.move",
          "Satisfies.operand","Satisfies.coversObject","Satisfies.edgeFacts","Satisfies.link",
          "length_sound","replace_sound","move_sound","forget_sound","release_sound","Satisfies.overwrite",
          "heap_cells","Satisfies.heap","loan_size","Satisfies.sequence","Satisfies.buffer","Satisfies.inside",
          "load_sound","store_sound","access_step","access_sound","filled_sound","pop_sound","resize_sound",
          "memoryAssign_sound","memoryTransfer_sound","selected_access","guards","memory_sound",
          "unsafe_index","outside","wrong_storage","stale_loan","wrong_extent","wrong_width","missing_index",
          "empty_pop","Abstract.Detached.no_gap","Abstract.Detached.no_cut","Write.detach","replaced",
          "forgotten","consumed","push_detaches","pop_detaches","truncate_detaches","stale_index",
          "insufficient_gap","detached_access"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.Safety.{n}") &&
         ["live_index","resize_rows"].all (fun n => generic.contains s!"Checks.SafetyPlans.{n}") &&
         ["stale","gap","alias","extent","boundary","resize_rows"].all
            (fun n => generic.contains s!"Refusal.generic_safety_{n}") do
    throw (IO.userError "incomplete memory safety induction, framing or refusal proofs")
  unless ["Simd.fromArray_iff","V31.Lanes.fromArray","V31.Lanes.array_shape","V31.Lanes.wrong_copy",
          "V31.variant_copy","Produced.bounds","Produced.nonzero","Produced.exact","Produced.quiet",
          "Produced.alternative","FP.Op.same","FP.Op.transport","FP.Op.choice_width","Paired.length_eq",
          "Simd.Choice.exact","Simd.Choice.reduce","Simd.Choice.typed","Wide.ordinary","Wide.failed",
          "Wide.float_iff","Wide.simd_iff","Wide.copy","Wide.select","Wide.reduction","Wide.singleton",
          "Wide.external","WideReachable.append","Reachable.wide"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
         ["Satisfies.plain","Holds.install","Holds.put","Holds.setWord","Holds.effect","Holds.readWords",
          "paired_item","paired_set","written","quiet_mem","quiet_divisor","isNaN_sound","nan_binary",
          "passed","floatEffect_sound","floatStep_sound","nan_fold","nan_lanes","tabulate","Output.sound",
          "Holds.vector","simdResult_sound","simdStep_sound","Holds.field","replaceField_sound",
          "readField_sound","array_words","Holds.tagSource","tagStep_sound","products_sound","callArgs_sound",
          "callEntry","calleeEffect_sound","During.bind","During.entry","WideTick","nonGuard","helper_sound",
          "callStep_sound","Holds.released","guarded_sound","ordinary_sound","effect_sound","selected_transfer",
          "advanceFacts_sound","external_refused","coversData_sound","Holds.active","Prefix.definition",
          "enter_head","goto_head","switch_destination","root_visit","helper_guard","wide_guards",
          "unsafe_wide_visit","zero_divisor","reduction_refused","missing_selection","cleanup_detaches",
          "inactive_arm","narrow_call","unverified_call","narrow_nan","narrow_scalar"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.Safety.{n}") &&
         ["array_rows","float_buffers"].all (fun n => generic.contains s!"Checks.SafetyPlans.{n}") &&
         ["array_rows","payload","transport","inactive","effects"].all
            (fun n => generic.contains s!"Refusal.generic_safety_{n}") do
    throw (IO.userError "incomplete wide safety induction, call, aggregate or refusal proofs")
  unless ["InductiveProof.keeps","Batch.canonical"].all (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
         ["selected_max","selected_entry","FrameCode.input","FrameCode.listed","stopped","incoming",
          "root_proof","certify","joined","Complete.guards","Complete.callers","Complete.root","bound",
          "Bound.subject","wrong_consumer","existing_selection","Bound.checked","Bound.guards",
          "flow_authorized","replay_authorized"].all (fun n => generic.contains s!"Oath.BIR.Generic.Safety.{n}") &&
         ["wide_visits","empty_input","third_visit","successive","inventory","callback_refused"].all
            (fun n => generic.contains s!"Checks.SafetyPlans.{n}") &&
         ["third","successive","omission","maximum","consumer","reentry"].all
            (fun n => generic.contains s!"Refusal.generic_safety_{n}") do
    throw (IO.userError "incomplete safety authorization, inventory or consumer binding proofs")
  unless ["V31.inventory","V31.inventory32","V31.decode_linked","Loans.bracket","Memory.frame","opaque_step","blame_rewrite",
          "V31.floatCast_range","V31.floatCast_checked","V31.floatCast_frame",
          "V31.floatBits_adequate","V31.floatRead_sound",
          "V31.Layout.recordBuffer_sound","V31.recordLength_sound",
          "borrow_frame","V31.borrowedRead_adequate",
          "assign_iff","assign_step","assign_frame","pure_register","pure_slot",
          "bufGet_iff","bufSet_iff","bufSet_frame","Batch.Exact.buffer",
          "strLen_frame","strByte_iff","strByte_frame","Batch.Exact.oneBound","Batch.Exact.strByte",
          "drop_frame","call_frame","V31.call_layer","V31.call_refused","V31.verified_layer",
          "V31.Body.Verified.guard_step","V31.guard_frame","V31.Body.Verified.frame_step",
          "V31.Framed.next","V31.Body.Verified.prefix_frame","V31.verified_return",
          "V31.EnumSwitch.covered","V31.EnumSwitch.validated","V31.EnumSwitch.binding",
          "V31.EnumSwitch.Checked.keeps","V31.EnumSwitch.Checked.sound","V31.EnumSwitch.sound",
          "V31.EnumSwitch.copied_arity","V31.EnumSwitch.copied_sound",
          "compose","commute","at_visit","reachable_iff","infinite_iff","simultaneous",
          "no_new_gap","Batch.validated","Batch.Exact.changed","Batch.permute","Batch.sound",
          "Batch.canonical_sound","Batch.Covers.union","Batch.project","Batch.flow","Batch.total",
          "EquivalentWide.restrict","EquivalentWide.targets","EquivalentWide.denied",
          "EquivalentWide.replies","outlet_rewrite","simultaneousWide"].all
            (fun n => generic.contains s!"Oath.BIR.Generic.{n}") &&
      ["unsafe_among_safe","opaque_index","proof_gap","late_visit","open_gap","hidden_cell",
       "vec_decode","vec_refusal","record_decode","stale_buffer","data_decode","data_frames",
       "borrow_decode","borrow_refusal","window_refusal",
       "floatCast_decode","floatCast_refusal","float_decode","float_refusal",
       "floatBits_decode","floatBits_refusal","subopcodes32","lanes_decode","lanes_refusal",
       "enum_decode","enum_refusal","inactive_payload",
       "copied_decode","copied_refusal",
       "string_decode","drop_decode","stale_drop","stale_string",
       "call_decode","call_denied","unknown_return"].all
            (fun n => generic.contains s!"Checks.Multisite.{n}") &&
      ["envelopes","slot_ownership","stale_wire","valid","hidden","wrong_site","spans","mirror",
       "link","shared","project"].all
        (fun n => generic.contains s!"Refusal.batch_{n}") do
    throw (IO.userError "incomplete generic BIR or simultaneous elimination proofs")
  unless ["join","first","track","progress","reflect","twoRanks","Steps.path","Steps.last",
          "Steps.edge","Steps.extend","forever","block","transfer","noStall","branches","endpoints",
          "vacuity","Replies.progressAt","Replies.allBranches","Replies.external","Replies.signs",
          "Replies.agree","Replies.lost","Replies.controls","Replies.lostAtCut","compose","composeAll",
          "mismatched","Refines.trans","stages","lostDomain","silence","prefixes","chainForever",
          "hints","erasedSign","LoopExample.tick","LoopExample.header","LoopExample.written",
          "LoopExample.choices","LoopExample.jump","LoopExample.repeated","LoopExample.returned",
          "LoopExample.tested","LoopExample.advance","LoopExample.simulate","LoopExample.infinite",
          "LoopExample.exits","LoopExample.spins"].all (fun n => generic.contains s!"Oath.Ground.{n}") &&
      ["stutter","prefix","payload","child"].all (fun n => generic.contains s!"Refusal.ground_{n}") do
    throw (IO.userError "incomplete ranked simulation, continuation or rotation proofs")
  unless ["profiles","joined","binding","batches","sound","structural","frontend","delivery","published",
          "HiddenLowering.erased","HiddenLowering.distinct","HiddenSidecar.uniform"].all
            (fun n => generic.contains s!"Oath.Ground.GroundGate.{n}") &&
      ["profiles","substitution","missing","role","cross","hidden_lowering","hidden_sidecar"].all
            (fun n => generic.contains s!"Refusal.ground_{n}") do
    throw (IO.userError "incomplete grounding obligations or translation binding controls")
  unless ["dispatch","blocked","fallback","noCarry","retried","failed","publication","coverage"].all
            (fun n => generic.contains s!"Oath.Ground.GroundFallback.{n}") &&
      ["exactInput","duplicate","required","installed","delivered"].all
            (fun n => generic.contains s!"Oath.Ground.Ledger.{n}") &&
      ["order","failure","substitution","duplicate","eof"].all
            (fun n => generic.contains s!"Refusal.ground_fallback_{n}") do
    throw (IO.userError "incomplete ordered fallback reconciliation or publication proofs")
  unless ["fixed_exact","frame_exact","u32_bound","signed_bound","lookup_bound","relaxed",
          "body_exact","sections_exact","parse_exact","exact_bytes","checked","paired","body_scope",
          "index_closure","function_index","calls","locals","lookup_mem","definition_scope","member",
          "entry_closure","bound_entry","shifted"].all (fun n => generic.contains s!"Oath.Wasm.{n}") &&
      ["cold","framed","floats","boundaries"].all (fun n => generic.contains s!"Checks.Wasm.{n}") &&
      ["section","leb","shifted","call","indices","relaxed"].all
        (fun n => generic.contains s!"Refusal.wasm_{n}") do
    throw (IO.userError "incomplete Wasm framing, index closure or refusal proofs")
  unless ["Bytes.extract_window","Bytes.slice_sound","Bytes.word_sound","Bytes.u8_sound",
          "Bytes.u16_sound","Bytes.u32_sound","Bytes.u64_sound","Bytes.terminator_sound",
          "Bytes.cstring_sound","pairs_sound","Segment.fileOffset_sound","Layout.fileOffset_sound",
          "Layout.loads_sound","Layout.read_sound","mapM_origin","Layout.spans_sound",
          "Layout.symbols_sound",
          "Layout.relocations_sound","Boundary.branch_target","selectExport_sound","decodeElf_sound",
          "Decoded.entry_bound","Decoded.branch_bound"].all
            (fun n => generic.contains s!"Oath.X64.{n}") &&
      ["reads","bounds","controls","relr"].all (fun n => generic.contains s!"Checks.X64Elf.{n}") &&
      ["header","segments","exports","relocations","branch"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete constructive ELF64 decoder or refusal controls")
  unless ["lex_deterministic","lex_exact","token_split","token_bounds","token_slice","complete_iff",
          "selected","resolve_unique","Demand.replay","layout_unique","layout_checked","layout_bounds",
          "element_bounds","nearest","writable","consumed","drops_exact","join_live","resolved",
          "confirmed","key_sources","typing_unique","reads_exact","siblings","closure_iff",
          "exact_instances","type_order","body_checked","cleanup_exact","permissions",
          "parseTokens_deterministic","parse_deterministic","parse_exact","parseExpr_exact",
          "trailing_refused","midpoint","naive","shift","grouped_shift","left_associative",
          "is_precedence","view_precedence","variant_blocks"].all
            (fun n => generic.contains s!"Oath.Source.{n}") &&
      ["grouping","contract","token","escape","unclosed","trailing","syntax",
        "binding","width","predicate","ownership","helpers","cycles","offsets","drops","authority",
        "match_loan","binary_loan","match_payload","let_payload","mask","private_fields",
        "match_slice","match_copy","match_fields","identity_cast","reduce_add","simd_shape",
        "prefix","defer","statement","default","heads","braces","self_pattern"].all
        (fun n => generic.contains s!"Refusal.source_{n}") do
    throw (IO.userError "incomplete constructive Blood source reader or refusal controls")
  unless ["Value.bound","permutation","first_error","short_circuit","admission","arithmetic_agrees",
          "Pure.agrees","Op.small","remembers","nonzero_sound","justified_sound","Op.ordinary",
          "Op.step","state_write","state_read","state_word","tick","terminal","branch_step",
          "accept_sound","walk_sound","stopped","reaches","every_stop","start","forward",
          "layout_entry","checked"].all (fun n => generic.contains s!"Oath.Source.Scalar.{n}") &&
      ["order","operator","cast","lazy","contracts","wire"].all
        (fun n => generic.contains s!"Refusal.source_scalar_{n}") do
    throw (IO.userError "incomplete constructive scalar source simulation or refusal controls")
  unless ["attribution","preserved","keep_sound","rewind_sound","count_sound","smaller_sound",
          "room","decrease","inferred_safe","operation","Fits.write","Fits.jump","Fits.resume",
          "Fits.transfer","bind_sound","entry_checked","Bound.reenter","restored","Fits.word","tick",
          "Progress.before","jump_sound","call_sound","return_sound","trap_sound","known_branch","branch_sound",
          "calc_sound","accept_sound","walk_sound","progress","Segment.path","Segment.total",
          "match_edge","forward","termination","Segment.tail","cover","every_stop","divergent_runs",
          "divergence","start","refinement","checked"].all
            (fun n => generic.contains s!"Oath.Source.Control.{n}") &&
      ["arguments","continuation","ensures","targets","back_edge","wire","condition","joins"].all
        (fun n => generic.contains s!"Refusal.source_control_{n}") do
    throw (IO.userError "incomplete constructive source control simulation or refusal controls")
  unless ["Ty.bounded","Ty.scalar_iff","start","Fits.write","Fits.resume","Fits.atReg",
          "Fits.operand","Fits.array","Real.agrees","Real.choice","Real.typed","Lane.choice",
          "Lane.typed","Lane.agrees","int_step","Sim.every_stop","Sim.before","Sim.choose",
          "ordinary","terminal","Move.step","real_step","lane_step","checked_step","branch_step",
          "accept_sound","walk_sound","no_elision","Tree.canonical_sound","refinement","layout_entry",
          "checked"].all (fun n => generic.contains s!"Oath.Source.Numeric.{n}") &&
      ["wire","mask","order","cast","neutral","payload"].all
        (fun n => generic.contains s!"Refusal.source_numeric_{n}") do
    throw (IO.userError "incomplete constructive floating-point and SIMD source simulation or refusal controls")
  unless ["spine_eval","apply_eval","checked_step","guarded","bits_word","operand_read",
          "array_length","array_read","array_write","size_vec","vec_read","vec_write",
          "text_read","byte_read","Reads.cons","Reads.nil","Reads.regs","scalar_step",
          "length_step","access_step","update_step","operation","Holds.add","applied",
          "below_sound","less_sound","bounded_sound","remember_sound","room_sound","Holds.carry","justified_sound",
          "Fits.write","Fits.jump","Fits.remove","Fits.reads","Fits.transfer","bind_sound",
          "Bound.reenter","After.before","perform_sound","jump_sound","number_word","branch_sound",
          "dispatch_cases","switch_sound","return_sound","accept_sound","walk_sound",
          "match_edge","forward","termination","cover","every_stop","start","refinement",
          "offsets","checked"].all (fun n => generic.contains s!"Oath.Source.Aggregate.{n}") &&
      ["fields","tag","address","bounds","cleanup","order","wire"].all
        (fun n => generic.contains s!"Refusal.source_aggregate_{n}") do
    throw (IO.userError "incomplete constructive aggregate source simulation or refusal controls")
  unless ["Bounds.Sound.push","Bounds.known_sound","Bounds.interval_sound","Bounds.operands",
          "Bounds.compare_sound","Bounds.tight_sound","Bounds.assume_sound","Bounds.ordered_sound",
          "Bounds.estimate_sound","Bounds.sum_range","Bounds.record_sound","Bounds.midpoint_sound",
          "Bounds.inferred_sound","Bounds.justified_sound","exclusive","Memory.reaches","Memory.total",
          "Memory.cover","Memory.reverse","Memory.divergence","Memory.aggregate","Indexed.maintains_sound",
          "Indexed.transfer","Indexed.forced_sound","Indexed.Bound.reenter","Indexed.After.before",
          "Indexed.jump_sound","Indexed.perform_sound","Indexed.branch_sound","Indexed.exit_sound",
          "Indexed.return_sound","Indexed.accept_sound","Indexed.walk_sound","Indexed.simulation",
          "Indexed.start","hidden","accepted","checked","functions_entry","promote","scalar_agrees",
          "numeric_agrees","control_agrees","memory_agrees","aggregate_divergence","refinement","sound",
          "step_iff","paths","termination","transfer","compose","release_sound","key_sound","Coverage.fold",
          "Coverage.leaf","Coverage.closure","Coverage.number","Coverage.heap","Coverage.mixed",
          "Coverage.complete","coverage","release_coverage"].all
            (fun n => generic.contains s!"Oath.Source.Compose.{n}") &&
      ["sidecar","substitution","wire","order","cleanup","latch","back_edge","neutral"].all
        (fun n => generic.contains s!"Refusal.source_compose_{n}") do
    throw (IO.userError "incomplete constructive source composition or refusal controls")
  unless ["operands_typed","underflow","mismatch","effect_preserves","chosen_lane","scalar_choice",
          "ResultLane.produced","ResultLane.free","ResultLane.canonical",
          "reply_choice","Numeric.sign_transport","Memory.read_bound","Memory.load_bound",
          "Memory.replace_bound","Memory.replace_inside","Memory.replace_outside","Memory.store_byte",
          "Memory.copy_bounds","Memory.init_bounds","Memory.growth","validated_body","invoke_typed",
          "start_typed","poison_blocks","abort_poison","Cursor.emit_preserves","Cursor.select_bits",
          "Cursor.write_fault","Cursor.load_fault","Plan.canonical_next","Plan.resume_typed","Plan.Resume.covered",
          "Plan.alternatives","issued","preservation","invalid_stack","returned_types","step_sound",
          "produce_iff","growth_iff","permits_iff","answer_step","drive_path","poisoned_terminal",
          "trap_final","path_typed","run_path","execution","code_range","trap_record"].all
          (fun n => generic.contains s!"Oath.Wasm.{n}") &&
      ["recursive_loop","indirect_start","little_endian","grow_paths","quiet_replies","cold_abi"].all
        (fun n => generic.contains s!"Checks.Wasm.Execution.{n}") &&
      ["stack","bounds","choices","payloads","record","reuse"].all (fun n => generic.contains s!"Refusal.wasm_{n}") do
    throw (IO.userError "incomplete Wasm execution, memory, reply or trap proofs")
  unless ["roundtrip","emitted","binding","compiled","tick_exact","segment_live","target_final",
          "Boundaries.progress","Boundaries.exact_result","expr_value","loop_entry","dispatch_pc",
          "restart_loop","Layout.separate","Layout.before_pc","Readable.write","Readable.pc",
          "installed","handler_exact","linked","activate","call_step","call_transfer","return_step",
          "jump_step","guard_step","statement_step","advance","launch","Eval.extend","Eval.binary_value",
          "Eval.add_overflow","Eval.sub_overflow","Eval.neg_overflow","Eval.mul_overflow","Eval.divrem",
          "arithmetic_value","bound_inputs","switch_select","guard_effect","direct_effect","lowered",
          "Safe.defined","source_local","refinement","total_safe","nonstuttering","preserve",
          "execution_total","returned","trapped"].all (fun n => generic.contains s!"Oath.Wasm.Structural.{n}") &&
      ["recursive_result","overflow_result"].all (fun n => generic.contains s!"Checks.Wasm.Structural.{n}") &&
      ["branch_destination","scalar_code","recursive_call","dispatch_pc"].all
        (fun n => generic.contains s!"Refusal.wasm_{n}") do
    throw (IO.userError "incomplete structural Wasm correspondence or refusal controls")
  unless ["extent","mapped_index","allocation","frame_separation","fits","separate","addr_gap",
          "stored","Patch.load","Cells.move","Cells.set","Flow.allocate","Flow.release","Flow.index",
          "Live.object","Live.suspended","Flow.expr","descriptor_result","gate_valid","preflight",
          "bounds_effect","load_effect","store_effect","length_effect","fill_effect","array_effect",
          "copy_effect","make_effect","extract_effect","update_effect","tag_effect","row_effect",
          "panic_record","trap_exact","emitted","binding","compiled","Room.callee","Suspended.preserve",
          "Arguments.live","activate","call_transfer","return_step","Final.caller","command_step",
          "advance","transfer","instantiate","launch","refinement","preserve","execution","returned",
          "trapped","correspondence"].all (fun n => generic.contains s!"Oath.Wasm.Structural.Linear.{n}") &&
      ["extent_cases","cells_result"].all (fun n => generic.contains s!"Checks.Wasm.Linear.{n}") &&
      ["frame_overlap","view_width","descriptor","load_offset","store_offset","memory_stride","load_width"].all
        (fun n => generic.contains s!"Refusal.wasm_{n}") do
    throw (IO.userError "incomplete structural Wasm memory correspondence or refusal controls")
  unless ["banks_contract","Region.disjoint","reallocated","missing","relocate_ok","run_path",
          "exhausted_terminal","imported","adapter","service_step","Live.heap","Live.extend",
          "static_bytes","Known.load","Known.store","fill_bytes","Content.move","Content.store",
          "new_effect","filled_effect","truncate_effect","push_effect","drop_effect","passed","failed",
          "get_effect","string_effect","set_effect","pop_effect","guard_effect","move_effect",
          "constant_effect","row_effect","emitted","binding","compiled","command_step","advance",
          "instantiate","invoke","launch","unique_owner","moved","dropped","Chain.path","Funded.granted",
          "Final.protected","preserve","refinement","execution","exact_result","correspondence"].all
          (fun n => generic.contains s!"Oath.Wasm.Structural.Heap.{n}") &&
      generic.contains "Checks.Wasm.Heap.sample_result" &&
      ["invalidated","services","overlap","denied","get","set","pop","byte","load","store","call"].all
        (fun n => generic.contains s!"Refusal.wasm_heap_{n}") do
    throw (IO.userError "incomplete structural Wasm heap correspondence or refusal controls")
  unless ["Covers.bind","Runs.bind","produce","arithmetic1","arithmetic2","arithmetic","compare","neg",
          "Outputs.arithmetic","freshNaN_exact","publish_exact","Outputs.store","folded",
          "abs","math","conversion","select_bits","from_int","saturate","clamp_value","to_int",
          "batch","binary_lanes","select_lanes","sum_cons","fold_run","reduction","Live.assign",
          "Live.gather","lanes_ok","operation_ok","fp_ok","arithmetic_vector","simd_ok","pass_ok",
          "row_step","arm_ok","branch_ok","simulate","emitted","binding","compiled","launch",
          "refinement","reflect","exact_result","correspondence"].all
          (fun n => generic.contains s!"Oath.Wasm.Structural.Float.{n}") &&
      ["reject_relaxed","payload"].all (fun n => generic.contains s!"Checks.Wasm.Float.{n}") &&
      ["signal","elisions","opcode","copy","cast","neg","abs","select","order","lane","mask","relaxed"].all
        (fun n => generic.contains s!"Refusal.wasm_float_{n}") do
    throw (IO.userError "incomplete structural Wasm float and SIMD correspondence or refusal controls")
  unless ["Sealed.exact","save_arg","panic_record","shared","test_result","Located.accepted",
          "Packed.domain","Packed.arguments","gate_pass","gate_fail","guards_result","latched",
          "emitted","binding","compiled","assembled","preserved","indices","closure","checked",
          "private_link","public_link","Chain.preserve","Chain.entry","routeTo","prepare","activate",
          "Failed.caller","fault_transfer","resume","finish","call","command","advance","transfer",
          "instantiate","invoke","launch","reentry","invalid","execution","returned","trapped",
          "denied","exclusion","Aligned.isolated","correspondence"].all
          (fun n => generic.contains s!"Oath.Wasm.Structural.Wrappers.{n}") &&
      generic.contains "Checks.Wasm.Wrappers.exact_denial" &&
      ["bypass","code","origin","function","export","write","handler","poison"].all
        (fun n => generic.contains s!"Refusal.wasm_wrapper_{n}") do
    throw (IO.userError "incomplete Wasm wrapper, trap record, linkage or isolation proofs")
  unless ["uleb_field","sleb_field","write32","writeI32","writeI64","vector_fields","name_field",
          "op_field","scan_field","expression_field","body_field","unsigned_suffix","sibling_field",
          "siblings_field","serialization","inferred","File.layout","File.validation","validator_complete",
          "Services.command","Services.advance","Services.preserve","Registers.Pair.typed",
          "Registers.Pair.dispatches","Registers.Pair.issues","Registers.Pair.step","Registers.Pair.all",
          "Registers.Pair.path","Registers.transport","completeness","emitted","exact_binding","preserved",
          "poisoned","Supported.create","Supported.load","Gate.entry","Gate.reentry","Gate.launch",
          "cfg_gate","cfg_closed","cfg_execution","cfg_denied","trace_gate","protected_entry",
          "Linked.launch","heap_execution","register_execution","register_exact","Arm.build",
          "Function.build","vector","Allocation.build","Numeric.build","TracePlan.build","no_elision",
          "selected","Selection.bound","Bound.leaf","binding","compiled","StackAt.inference",
          "File.Layout.bounds","File.Layout.typing","Derivation.support","FragmentOf.read","automatic",
          "execution","exclusion","correspondence","guaranteed","refuse_change"].all
            (fun n => generic.contains s!"Oath.Wasm.Structural.Complete.{n}") &&
      generic.contains "Checks.Wasm.Complete.quieting" &&
      ["arithmetic","branch","memory","view","byte","service","scalar","simd","elision","wrapper",
       "record","reserved","latch","export","sibling"].all
         (fun n => generic.contains s!"Refusal.wasm_complete_{n}") do
    throw (IO.userError "incomplete unified structural Wasm proofs or mutation controls")
  unless ["bits_ext","xor_join","mask","sign_set","sign_flip","Op.bound","E.bound","E.stable",
          "E.fold_eval","E.reassoc_eval","E.and_eval","E.make_eval","E.abs_eval","E.neg_eval",
          "TrueAt.extend","Neutral.allowed","Neutral.reject","Neutral.required","B.write_eval",
          "B.tick","W.uniform","W.stable","pop","positive_half","N.correct","Edge.split_plan",
          "F.initial_eval","Trace.lift","sealed_exact","GroundProgress.agree","GroundProgress.total",
          "Edge.ready_eval","Root.issue_step","Root.produced","fits","represent","view_limit",
          "ABI.bound","ABI.start","ABI.invoked","registers_actual","Corresponds.agree",
          "Corresponds.progress","preserved","isolated","batch_exact","unedited","Job.sound",
          "Job.bound","Job.execution","Job.no_hint","Job.refuse"].all
            (fun n => generic.contains s!"Oath.Wasm.LLVM.{n}") &&
      generic.contains "Checks.Wasm.LLVM.signaling" &&
      ["arithmetic","condition","destination","arms","code","record","reserved","elisions",
       "width","sidecar","erasedSign"].all (fun n => generic.contains s!"Refusal.wasm_llvm_{n}") do
    throw (IO.userError "incomplete LLVM scalar Wasm correspondence or refusal controls")
  unless ["tick_wide","wide_path","Simulation.execution","Simulation.progress","Simulation.divergence",
          "unit_latch","reject_skip","split_sum","midpoint","S.wrote","T.typed","T.weight",
          "Ports.beginSrc","Ports.beginDst","rebound","verified","executeCase","Book.validated",
          "Setup.certify","Slice.access","viewGuard_valid","indexAddress","Rotation.stepLaws",
          "Rotation.sound","Search.middle","Search.sound","filled","truncate_store","update",
          "index_bound","quotient","narrow_or","column","recordSteps","retireSteps","Owned.pack_valid",
          "Owned.write_valid","Owned.latch_valid","Owned.cycle","Owned.refusal","Owned.start",
          "Owned.sound","slice","launch","rotate","search","owned","boundExport","loaded_invoke",
          "Job.sound","Job.bound","Job.no_hint","Job.refuse","Job.simulation","Job.execution",
          "Job.progress","Job.divergence","caller","poisoned"].all
            (fun n => generic.contains s!"Oath.Wasm.LLVM.Loops.{n}") &&
       ["stride","latch","footprint","midpoint","select","packed","clobber","sidecar","erasedSign"].all
            (fun n => generic.contains s!"Refusal.wasm_loops_{n}") do
    throw (IO.userError "incomplete LLVM Wasm loop correspondence or refusal controls")
  unless ["On.cut","shifted","minus","xor_byte","xor_zero","xor_comm",
          "StackIR.beginCall","StackIR.wrote","StackIR.write_eval","Window.patch",
          "Live.fits","Live.room","Live.inserted","Live.publicStore","Live.transfer",
          "Context.popAt","Context.writeAt","Context.bulkAt","Context.zeros","Context.clearAt",
          "Route.path","Route.total","Exit.ret",
          "Scalar.emit","Scalar.calculation","Scalar.memory","Scalar.leave","Scalar.branch",
          "Scalar.condition","Scalar.controlMemory","Scalar.unchanged",
          "Q.small","Q.fit","Q.combine","Q.pair_eval","Q.packed","Q.head","Q.tail","Q.four",
          "Q.lane","Q.build","Q.digit_lane","Q.band","Q.choose_eval","arith_ok","arith_eval",
          "blend_bit","blend_eval","bitselect","cmp_bit","cmp_mask","Q.mixed",
          "D.small","D.fit","D.packed","D.two","D.lane","D.build","D.arith_eval","D.cmp_eval",
          "D.digit_lane","D.band","D.choose_eval","D.mixed","D.extend","masks_eval",
          "Calc.correct","add_swap","swap",
          "subtraction","carry","split","File.write_eval","File.bit","File.select","File.choose",
          "File.choosePair","File.tick","File.beginCall","Q.assignOne","Q.reassemble",
          "Q.extend","Calc.uniform","unchanged","reversed","terminal","caller","terminates",
          "Job.loopSimulation","Job.loopExecution","Job.loopProgress",
          "Job.bound","Job.refuse","Job.validated","Job.execution","Job.progress"].all
            (fun n => generic.contains s!"Oath.Wasm.LLVM.Optimized.{n}") &&
       ["bulk","frames","shape","operands","grouping","lanes","pairs","sidecar","clobber"].all
            (fun n => generic.contains s!"Refusal.wasm_optimized_{n}") do
    throw (IO.userError "incomplete optimized Wasm call, bulk memory or SIMD proofs and controls")
  unless ["splice","ready","callers","typed","Moves.bind","emits","calculates","move",
          "dead","boundary","transfer","run"].all
            (fun n => generic.contains s!"Oath.Wasm.Structural.Complete.Region.{n}") &&
       ["unchanged","compute","plain","single","simulate","Visits.join","tick","view","compare",
        "load","plusOne","checkedAdd","increment","lowered","has_move","keep_inputs","data_move",
        "data_write","copy_flow","constant","Fixed.keep","live_insert","gain_live","Invariant.live",
        "loaded_live","restore","Part.startOK","jump","condition","relocate","fetch","shuffle",
        "iterate","exit","step","loop","execute","built","decoded","binding","loadFile","launch",
        "correspondence"].all (fun n => generic.contains s!"Oath.Wasm.Structural.Complete.Fold.{n}") &&
       ["resolved","Bound.preserved","binding","automatic","chosen","available","support","coverage",
        "scalar","loops","extended","Baseline.paths","services","paths","fast_sound","structural_sound",
        "publication","published"].all (fun n => generic.contains s!"Oath.Wasm.LLVM.Fallback.{n}") &&
       ["changed","regenerated"].all (fun n => generic.contains s!"Checks.Wasm.Fallback.{n}") &&
       ["failure","staging","receipt","ledger"].all
            (fun n => generic.contains s!"Refusal.wasm_fallback_{n}") do
    throw (IO.userError "incomplete Wasm fallback, slice fold or publication controls")
  checkWasmReplay generic
  unless ["Codec.number_exact","Codec.number_emit","Bits.pack_split","Inst.prefixes",
          "readInst_exact","readInst_encode","decode_encode","decode_exact","decode_suffix",
          "decode_append","decodeAt_bound","decodeAt_window","Inst.end_pc","Stream.walk_sound",
          "Stream.Partition.bytes","Stream.Partition.member","Stream.Partition.disjoint",
          "stream_sound","stream_target","agree_sound","decodeEntry_sound"].all
            (fun n => generic.contains s!"Oath.X64.{n}") &&
      ["constructed","registers","targets","slices"].all
        (fun n => generic.contains s!"Checks.X64Decode.{n}") &&
      ["opcode","truncation","prefix","overlap","interior"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete x86-64 instruction or stream proofs")
  unless ["Regs.set_same","Regs.write_other","Regs.write64","Regs.write32","Regs.splice_parts",
          "Regs.write_low","Regs.write_high","Regs.callee_saved","Flags.keep_carry","Flags.both_refines",
          "Flags.condition_stable","Flags.no_overflow_read","ByteMap.permitted","ByteMap.load_allowed",
          "ByteMap.denied","ByteMap.store_byte","ByteMap.store_frame","ByteMap.store_code",
          "ByteMap.no_fetch","ByteMap.window_exec","ByteMap.fetch_exec","ByteMap.split_exec",
          "ByteMap.window_prefix","ByteMap.fetch_iff","ByteMap.store_exec","State.missing_flag",
          "State.returned_saved","State.clobber","State.divide_zero","shift_zero","shift_multi",
          "Stream.Partition.fetch","step_iff","deterministic","fault_stops","step_sound","run_sound"].all
            (fun n => generic.contains s!"Oath.X64.{n}") &&
      ["alias_writes","flag_chain","little_endian","take_overflow"].all
        (fun n => generic.contains s!"Checks.X64Machine.{n}") &&
      ["undefined","permissions","fetch","exceptions","clobber"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete x86-64 integer machine or refusal proofs")
  unless ["Ymm.vex_upper","Ymm.legacy_upper","Ymm.low_write","Ymm.scalar_parts",
          "ByteMap.chunks_code","MXCSR.controls","Machine.put_same","Machine.put_other",
          "Neutral.reject","Neutral.no_elision","Neutral.required","GroundVector.second",
          "GroundVector.orderMatters","GroundVector.zero_order","GroundVector.nan_order",
          "SSE.indefinite","SSE.cvtt_invalid","Lane.bitcast","Lane.floatNeg","Lane.abs",
          "Lane.select_exact","Lane.select_mask","Lane.singleton","Production.permits_iff",
          "Production.usual_allowed","Production.quiet","Production.unchanged","Production.scalar_iff",
          "Production.scalar_commit","Plan.usual_next","Plan.answer_iff","Machine.step_iff",
          "Machine.step_sound","Machine.must_iff","Machine.produce_iff","Machine.bad_mxcsr",
          "Machine.integer","Machine.sd_code","Machine.fetched","Machine.drive_path"].all
            (fun n => generic.contains s!"Oath.X64.{n}") &&
      ["scalar_merge","quiet_replies","scalar_order"].all
        (fun n => generic.contains s!"Checks.X64Vector.{n}") &&
      ["swapped","indefinite","neutral","mxcsr","mask"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete x86-64 floating-point or vector proofs")
  unless ["Area.excluded","Area.access_iff","Slice.bounds","Slice.non_overlap","Slice.element",
          "Probe.remainder","Probe.descending","Probe.outside","Probe.touched","Probe.loop_total",
          "Probe.total","Probe.sound","Probe.unchanged","Probe.caller","Probe.immutable","Probe.slice",
          "SysV.member","SysV.call_alignment","SysV.return_alignment","SysV.frame_return",
          "SysV.callee_saved","SysV.read_sp","ByteMap.load_above","Frame.push_above",
          "Frame.push_below","Frame.restore","Frame.prologue_sound","Frame.locals_writable",
          "Frame.frame_unchanged","Frame.slice_unchanged","Frame.preservation","TLS.reset_idle",
          "Trap.ordinal_iff","Trap.bound","TLS.reset_active","TLS.normal_iff","TLS.trap_iff","TLS.sentinel","TLS.wrong_code",
          "TLS.blocked","Wrapper.entry_sound","Wrapper.report_sound","Wrapper.clean_exit",
          "Wrapper.caught_exit","Wrapper.trap_stack","Continuation.setjmp_sound",
          "Continuation.returns_twice","Continuation.resumed_saved","Continuation.longjmp_sound",
          "Continuation.normal_reset","Continuation.caught_reset"].all
            (fun n => generic.contains s!"Oath.X64.{n}") &&
      ["argument_classes","slice_limits","channel_reset"].all
        (fun n => generic.contains s!"Checks.X64ABI.{n}") &&
      ["saved","sentinel","trap_code","unwind","probe"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete System V AMD64 frame or trap channel proofs")
  unless ["assembled","destination","fetch","encodes","Text.Encodes.slice","linked","room",
          "alignment","emitted","row_image","bound","tick","terminal","instruction","compliant",
          "live_word","continuation","at_site","opened","prepared","popped","pushed","current_line",
          "finished","Exit.value","Exit.trap","transition","invariant","Image.Safe.here",
          "Image.Safe.after","distance_stable","rank_drop","enabled","simulate","progress",
          "stopped","reflect","total","checked","refinement","certified","blocks","control",
          "forward_step","forward","infinite"].all
            (fun n => generic.contains s!"Oath.X64.Structural.{n}") &&
      ["relative","return_channel","cycle"].all
        (fun n => generic.contains s!"Checks.X64Structural.{n}") &&
      ["offset","wrong_code","call_removed","bad_frame"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete structural x86-64 emission or correspondence proofs")
  unless ["projection","parameter","contained","linked","addressing","effective","element_fits",
          "eliminated","proved_row","emitted","bound_code","row_image","prologues","full_length",
          "input_view","read_view","separated","probed","probe_view","prepared","live_view",
          "live_owned","owned_access","view_access","live_word","live_product","location",
          "continuation","at_site","dispatch_ok","guard_error","transition","invariant","Safe.after",
          "rank_drop","control","progress","stopped","reflect","total","forward_step","forward",
          "infinite","checked","refinement","certified"].all
            (fun n => generic.contains s!"Oath.X64.Structural.Storage.{n}") &&
      ["long_view","element_layout"].all (fun n => generic.contains s!"Checks.X64Storage.{n}") &&
      ["regions","guard_page","descriptor","low_word","stride","width","displacement","proof_gap"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete x86-64 frame, array, view or aggregate proofs")
  unless ["disjoint","released","copied","invalidated","unchanged","effects","invoked","abi",
          "reference_contract","linked","proved_row","emitted","bound_code","row_image",
          "constant_byte","prepared","live_text","live_buffer","access","location","unique","at_site",
          "step","correspondence","transition","finished","invariant","Safe.after","enabled",
          "rank_drop","control","stopped","responds","progress","reflect","total","forward_step",
          "forward","infinite","checked","refinement","certified"].all
            (fun n => generic.contains s!"Oath.X64.Structural.Heap.{n}") &&
      ["allocated","descriptors"].all (fun n => generic.contains s!"Checks.X64Heap.{n}") &&
      ["after_drop","retired","missing","unavailable","static_chain","collision","heap_bounds",
       "empty_pop","heap_store","service_call"].all (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete x86-64 heap, cleanup or runtime service proofs")
  unless ["special_exact","special_roundtrip","read_special","unary_choices","ordinary","issued",
          "controls","partitioned","Partition.bytes","Partition.standard","Partition.fetch","decoded",
          "encodes","Binary.Encodes.slice","assembled","arithmetic_kept","neutral_required",
          "threshold_exact","saturation","unsigned_split","strict_select","select_words","packed_reply",
          "scalarized","reduction_order","addition","fold_produced","fold_choice","reduced","linked",
          "emitted","bound_code","row_image","allowed_iff","paired_iff","choices_iff","clamp_exact",
          "lanes_ok","committed","location","live_vector","at_site","prepared","fetched","finished",
          "updated","transition","invariant","Safe.after","stopped","enabled","control","replies",
          "lift_path","forward","progress","reflect","infinite","complete","digits","unique","checked",
          "single","covers","universal","refinement","certified","all_replies","returned","float_result"].all
            (fun n => generic.contains s!"Oath.X64.Structural.Numeric.{n}") &&
      ["replies","forms"].all (fun n => generic.contains s!"Checks.X64Numeric.{n}") &&
      ["elided","quiet_copy","reversed","reassociated","saturation","float_opcode","simd_opcode"].all
        (fun n => generic.contains s!"Refusal.x64_{n}") do
    throw (IO.userError "incomplete structural x86-64 floating-point and SIMD proofs")
  unless ["pad_length","fixed_sizes","capacity","extract","slice_list","indexed","scanning",
          "seek_eq","cursor","spans","entries","read_header","read_segments","read_sections",
          "read_layout","read_tags","read_symbols","read_rela","read_relocations","walks",
          "read_spans","roundtrip","immutable","legal_bytes","formed","placed","reparse","linked",
          "limits_sound","close_edges","isolation","assemble_total","compile_total","read_size",
          "read_unique","stream_unique","compiled","accepts_output","validation_iff","exact_domain",
          "changed","byte_change","rows","proved","requires_row","arithmetic","literal_address",
          "siblings","step","stepped","entered","busy","getter_sound","ran","body","reflect",
          "denial","trap_free","invoked","abi","guarded","fetch","checked","corresponds",
          "complete","wire"].all (fun n => generic.contains s!"Oath.X64.Structural.DSO.{n}") &&
      ["fields","first","replace","entry_and_getter"].all
        (fun n => generic.contains s!"Checks.X64Shared.{n}") &&
      ["code","type","writable","shift","zero","bypass","reserved","elision","active"].all
        (fun n => generic.contains s!"Refusal.x64_dso_{n}") do
    throw (IO.userError "incomplete x86-64 shared object, wrapper or completeness proofs")
  unless ["choice","all_replies","limited","Expr.bounded","Expr.lower","Expr.folded",
          "Expr.binary_eval","Expr.overflow_eval","Expr.flipped","split_eval","branch_pick","explored",
          "Source.small","Source.bin_ok","Source.arith_ok","Source.float_ok","Source.written",
          "Source.tick","Source.advance","Source.guard_step","Source.row_ok","Source.runs",
          "selected","admitted","seeded","split_low","low_mask","high_mask","mask_eval",
          "Target.bound","Target.siblings","Target.overwritten","Target.File.splice",
          "Target.File.bits_eq","Target.scaled_value","Target.fetched","Target.decoded",
          "Target.observed","Target.sentinel","Target.branch_runs","Target.is_return",
          "Target.return_only","Target.installed","signed_word","wrapped","signed_loss",
          "unsigned_loss","loss_result","sum_flags","difference_flags","product_flags","alu",
          "bitwise","scalar_replies","scalar_bits","elision_domain","GroundProgress.fresh",
          "GroundProgress.reflects","GroundProgress.progress","GroundProgress.total",
          "GroundProgress.returns","GroundProgress.agree","checked","no_authority","same_tree",
          "disagreement","sound","validated","Replay.fetched","Replay.stepped","Replay.ran",
          "Replay.getter","Replay.captured","Replay.traced","Replay.project","Replay.invoked",
          "Replay.corresponds","Replay.sentinel"].all
            (fun n => generic.contains s!"Oath.X64.LLVM.{n}") &&
      ["changed","elided"].all (fun n => generic.contains s!"Checks.X64LLVM.{n}") &&
      ["arithmetic","flags","partial","reset","sentinel","jump","elision","hint","erased"].all
        (fun n => generic.contains s!"Refusal.x64_llvm_{n}") do
    throw (IO.userError "incomplete LLVM scalar x86-64 correspondence or refusal proofs")
  unless ["valid_result","Target.edge_of_member"].all
            (fun n => generic.contains s!"Oath.X64.LLVM.{n}") &&
      ["keep_rw","same_load","apart_load","gather_digits","write_bytes","Memory.lookup","Memory.store",
       "full","ptr_lt","ptr_add","ptr_zero","narrow","Rel.atPC","Rel.withFlags","Rel.reg","Rel.sp",
       "Rel.pointer","slot_addr","Rel.load","Rel.read","Rel.set","patch","Rel.put","Rel.save",
       "Rel.write","Rel.adjust","Rel.push","Rel.pop","unknown","args_ok","Rel.src","Rel.loc","Rel.num",
       "Rel.rhs","sum_ok","Rel.sum","signed_mod","adjust_value","Rel.adjustBy","product_ok","wrap_low",
       "product_low","Rel.product","Rel.multiply","zero_ok","cmp_zero","cmp_ok","test_same",
       "Rel.compare","select_branch","Logic.eq","logic_lt","same_read","Rel.logical","Shift.eq",
       "Shift.run","Shift.upper","Rel.shifted","Rel.copy","Rel.component","addr_low","Rel.lea",
       "Rel.addSub","Rel.cmov","vecIndex","read_vec","vec_low","low_word","Rel.readFP","Rel.lane",
       "Rel.storeLane","Rel.transport","Rel.moveScalar","arithmetic_value","Rel.fp","scheduled",
       "integer","Rel.single","Rel.pair","Rel.triple","Rel.compute","Memory.slots","Memory.unwind",
       "keep_saved","preserve_twice","preserved","resumed","recover","replaceAX","answer","capture",
       "direct_service","relative","indirect","callee","Rel.frame","Rel.call","Memory.depth",
       "Layout.align","Rel.saved","Rel.returned","Rel.result","Rel.ret","Rel.branch","Rel.ordinary",
       "Rel.route","Rel.transfer","Rel.execute","issue","Installed.tape","Installed.memory",
       "assign","Installed.initial","Fetched.unique","initial","At.positive","At.run","Frontier.next",
       "Enabled.must","Frontier.stop","Frontier.remaining","Frontier.total","track","refinement"].all
            (fun n => generic.contains s!"Oath.X64.LLVM.Arch.{n}") &&
      generic.contains "Checks.X64LLVM.trapGetter" &&
      ["dirty_bool","boolean","zero_getter"].all (fun n => generic.contains s!"Refusal.x64_llvm_{n}") do
    throw (IO.userError "incomplete LLVM architectural refinement or ABI refusal proofs")
  unless ["midpoint","equalityLatch","column","norm_eval","selected","segment_ok","paint_ok",
          "writeByte","sliceAddress","singleBit","shift8","fill_ok","request_ok","execute_ok",
          "issue_ok","Next.enabled","Next.only","travel_ok","file_ok","accepts_ok","Linked.framed",
          "Linked.exit","Verified.next","Verified.probes","Verified.terminates","Verified.diverges",
          "Verified.authorized",
          "elimination","signature_ok","Domain.valid","entry_ok","certified","checked","no_authority",
          "refinement","sound","validated","edited_ok"].all
            (fun n => generic.contains s!"Oath.X64.LLVM.Loops.{n}") &&
      ["outside","regenerated"].all (fun n => generic.contains s!"Checks.X64Loops.{n}") &&
      ["stride","latch","overshoot","flags","subtractions","split","footprint","sidecar","erased"].all
        (fun n => generic.contains s!"Refusal.x64_loop_{n}") do
    throw (IO.userError "incomplete LLVM x86-64 loop correspondence or refusal proofs")
  unless ["Log.read","Log.fold","scalar_ok","extreme","vector_step","bound","caller_blame","row_ok",
          "eval_ok","original","image_ok","Loaded.window_eq","Loaded.constant_eq","Valid.put",
          "Valid.emit","packed","first","prefix_load","addresses","threshold_order","clamp",
          "flags_above","flags_below","moved","kept","push_ok","pop_ok","unwind_ok","nested_ok",
          "request_ok","tail_ok","fetched_ok","advance_ok","agrees_ok","checked","no_authority",
          "Frontier.next","Frontier.total","track","refinement","sound","validated","driven",
          "invoked","corresponds"].all (fun n => generic.contains s!"Oath.X64.LLVM.Calls.{n}") &&
      ["regenerated","mismatch"].all (fun n => generic.contains s!"Checks.X64Calls.{n}") &&
      ["registers","stack","second","controls","reductions","caller","mutation"].all
        (fun n => generic.contains s!"Refusal.x64_calls_{n}") do
    throw (IO.userError "incomplete LLVM x86-64 calls, floating-point or SIMD proofs")
  unless ["resolved","Bound.preserved","automatic","coverage","prefixes","fast_sound",
          "structural_sound","publication","published"].all
            (fun n => generic.contains s!"Oath.X64.LLVM.Fallback.{n}") &&
      ["changed","regenerated"].all (fun n => generic.contains s!"Checks.X64Fallback.{n}") &&
      ["failed","dirty","byte","sidecar"].all
            (fun n => generic.contains s!"Refusal.x64_fallback_{n}") do
    throw (IO.userError "incomplete x86-64 fallback refinement or staging controls")
  unless ["arguments","permitted","relocate","square","progress","through_release","Invocation.produces",
          "drain","covers","scalar_entry","loop_entry","optimized","shared","authorized","validated",
          "binding","substituted","bad_index","native","delivered","end_to_end","replayed"].all
            (fun n => generic.contains s!"Oath.X64.Replay.{n}") &&
      ["hidden","cached"].all (fun n => generic.contains s!"Checks.X64Replay.{n}") &&
      ["hidden","pin","batch","byte","witness"].all
            (fun n => generic.contains s!"Refusal.x64_replay_{n}") do
    throw (IO.userError "incomplete native consumer replay or binding controls")
  check base names
  match args with
  | [] => pure ()
  | ["--full-artifacts"] =>
    let pairs ← roots "KernelReplay.lean"
    unless pairs.size >= 32 && ["paths_derivable","flags_derivable","halves_derivable","unsigned_derivable",
             "execution_derivable","bridge_derivable","midpoint_derivable",
             "midpoint_u32_derivable","remaining_checked","remaining_derivable",
             "iteration_derivable","scan_derivable","unsigned_graph_run",
            "unsigned_graph_derivable","unsigned_graph_refused","double_graph_run",
            "double_graph_checked","double_graph_derivable"].all pairs.contains do
      throw (IO.userError "incomplete artifact theorem selection")
    let scalar ← roots "ScalarReplay.lean"
    unless ["remaining_validated","midpoint_validated","double_validated",
            "remaining_adequate","midpoint_adequate","double_adequate",
            "remaining_semantics","midpoint_semantics","double_semantics",
            "guard_fault_checked","guard_fault_refused","branch_fault_refused"].all scalar.contains do
      throw (IO.userError "incomplete scalar theorem selection")
    let runs ← roots "LoopReplay.lean"
    let loops ← roots "LoopSemantics.lean"
    let controls ← roots "FaultReplay.lean"
    unless ["countdown_checked","repeated_graph_run","repeated_graph_checked",
            "equiv_graph_run","equiv_graph_checked"].all runs.contains &&
           ["countdown_validated","repeated_validated","equiv_validated",
            "countdown_adequate","repeated_adequate","equiv_adequate",
            "countdown_semantics","repeated_semantics","equiv_semantics"].all loops.contains &&
           ["mul_fault_checked","mul_fault_refused","back_fault_checked","back_fault_refused"].all
             controls.contains do
      throw (IO.userError "incomplete loop or fault theorem selection")
    let recursion := #["CallContract","CallReplay","PairReplay","CallSemantics","CallFaults"]
    let results := (← recursion.mapM fun name => roots s!"{name}.lean").flatten
    unless ["recede_checked","bisect_graph_checked","split_graph_checked","recursive_equiv_checked",
            "recede_validated","bisect_validated","split_validated","recursive_equiv_validated",
            "recede_semantics","bisect_semantics","split_semantics","recursive_equiv_semantics",
            "rise_fault_checked","rise_fault_refused","field_fault_checked","field_fault_refused"].all
              results.contains do
      throw (IO.userError "incomplete recursive theorem selection")
    let views ← roots "ViewReplay.lean"
    unless views.contains "views_graph_checked" do
      throw (IO.userError "missing immutable library replay")
    let words ← roots "WordReplay.lean"
    unless ["width","mask","arithmetic","checked","inferred","andOr","neighbor","proved"].all
        (fun n => words.contains s!"WordReplay.{n}_linked") do
      throw (IO.userError "missing linked word refusal")
    check (base ++ #["KernelReplay","ScalarReplay","LoopReplay","LoopSemantics",
             "FaultReplay","ViewReplay","WordReplay"] ++ recursion)
      (names ++ pairs ++ scalar ++ runs ++ loops ++ controls ++ results ++ views ++ words) "full"
  | _ => throw (IO.userError "usage: lean --run External.lean [--full-artifacts]")
