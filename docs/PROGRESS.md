# Blood Oath 0.7.6: verification report

The [worked example](OPTIMIZATION.md) starts with a reviewed trial
division function in `oath.lock`. Its replacement uses a packed sieve.
The proof covers all 10,000,001 permitted inputs. A project build removes
both bounds checks on reads and the overflow check on the count. The
entry guard still rejects larger inputs. See the [emitted code](BENCHMARKS.md#proof-directed-optimization).

Blood Oath targets [Blood 0.0.28](https://github.com/anomalyco/blood/tree/v0.0.28),
revision `c3b7430d145ebedb7248e0b92a86780d14c8c211`. The compiled Blood
intermediate representation is [BIR v33](https://github.com/anomalyco/blood/blob/v0.0.28/compiler/bir/bir.blood#L1-L4).
The verification model remains `oath-bir-v4`.

**On upgrade, regenerate linked Certificates, Counterexamples and caches.**
Linked results bind the compiler image and standard library. A Blood
reference's oath hash includes the compiled BIR. If it changes, review
the reference again before updating the pin.

## What changed since 0.7.0

### 0.7.6: Blood 0.0.28 support

Set `toolchain: "0.0.28"` in `workspace.blood` or the standalone
`package.blood`. [Proof commands](../oath/compiler_tests.blood) require
an exact match, even with a cached Certificate and `--budget 0`.
The [49-line compiler patch](../integration/blood-0.0.28.patch) is
byte-identical to the one in 0.7.5. It exposes the driver entry point
and recognizes `@oath`.

Blood [keeps the same formats](https://github.com/anomalyco/blood/blob/v0.0.28/releases/pending/v0.0.28.upgrade.md#L26):
BIR v33, compiler cache format 47, `FORM_VERSION` 5 and `SLOT_FORM_VERSION` 5.
The Proof Kernel, supported operations and checking limits are unchanged.

### 0.7.5: Blood 0.0.27 support

Blood's [upgrade notes](https://github.com/anomalyco/blood/blob/v0.0.27/releases/pending/v0.0.27.upgrade.md#L43-L48)
describe the compiler cache change from 43 to 47. `FORM_VERSION` and
`SLOT_FORM_VERSION` remain at 5. BIR v33 removes `CellDrop` from slot ownership
without changing the instruction tags. The [independent reader](../lean/Oath/BIR/Generic/Decode.lean)
checks both slot declarations and frame plans. The [controls](../lean/Checks/Multisite.lean)
reject the removed tag and a pair of v32 envelopes. The Proof Kernel,
checking limits and supported operations are unchanged.

With link-time optimization (LTO), Blood now [inspects attached functions](https://github.com/anomalyco/blood/blob/v0.0.27/compiler/emit/direct/leaves/plan.blood#L637-L647)
when checking exports and emits only the owning definitions. Native
builds with `--lto off` can still emit copies for inlining. WebAssembly
release builds require LTO.

### 0.7.4: Blood 0.0.26 support

The [BIR readers](BRIDGE.md) check the new function role. Only ordinary
functions are supported. The [project builder](../oath/build_emit.blood)
now accounts for Blood sharing branch weights across functions in the
same LLVM module. The Proof Kernel and checking limits are unchanged.

For WebAssembly, Blood can replace the sieve's array length test with
a jump. Both sides of the comparison are the same integer literal.
Before accepting the [pruned unit](../oath/opt_prune.blood), Blood Oath
checks every incoming edge to the empty bounds trap, reconstructs the
complete unit and its digest, and checks the edits again at the new
byte offsets. The entry guard still depends on the caller's input.

### 0.7.3: Local safety and diagnostics

We tested [60 previously unseen functions and member declarations](BENCHMARKS.md#ecosystem-hardening-073)
from 32 repositories in six batches. Three more functions received local
safety proofs. The reports also identify which checks still need proofs
when a function remains `UNKNOWN`.

- **[Exhaustive enum matches](../oath/safety_match.blood).** A function
  can start by matching its single read-only parameter, either a borrowed
  enum or a fieldless `@derive(Copy)` enum. The checker verifies a distinct
  arm for each tag and rules out other paths into an arm or the fallback
  trap. Only the first instruction of a borrowed arm can use the tag to
  read a field of the active variant. The trap stays in the executable.
- **[Floating point](../oath/safety_float_tests.blood).** Integer-to-float
  conversions, widening from `f32` to `f64`, division and same-width
  bitcasts between floats and unsigned integers preserve unrelated bounds.
  The same holds for `sqrt`, `abs`, `floor`, `ceil` and `trunc`.
  Register-only floating-point SIMD covers `splat`, arithmetic, comparisons,
  `select` and `reduce_add`. The checker assumes no particular floating-point
  result. When copying an element from an `[f32]` or `[f64]` slice, it can
  prove the index bound using that slice's current length.
- **[Vectors](../oath/safety_borrow.blood).** Reading a nested `Vec` length
  such as `track.weights.len()` preserves other bounds without establishing
  a bound on a different vector. Blood Oath can independently prove an
  index already inferred by Blood for a borrow from `Vec<str>` or
  `Vec<Row>`, where `Row` is an ordinary record containing only scalar,
  Boolean or string fields. The proof makes no edit and supplies no facts
  about the element's contents.
- **[Open operations](SUPPORT.md#inspect-local-checks).** `safety.open_sites`
  gives each occurrence its own instruction coordinates and, when available,
  file, line, column and expression. `remaining` identifies the full span
  of a SIMD load or store, lane and shift bounds, indexed arguments passed
  by place, and the range of a slice. String slices require UTF-8 character
  boundaries. A string view of bytes requires valid UTF-8. `stock_only`
  lists bounds inferred by Blood that still lack an independent proof.

Try the [offline example](OFFLINE.md#inspect-a-borrowed-read-and-a-string-slice)
to compare a proved vector index with a string slice that stays open.

### 0.7.2: Compiler update

Blood Oath 0.7.2 updated the embedded compiler to Blood 0.0.25.

### 0.7.1: Project builds and safety checks

- **[Workspaces and directories](SUPPORT.md#discover-functions-with-oath).**
  Select a member directory to use its parent workspace and locks.
  A unique `Type.method` resolves before oath lookup. `build` accepts a
  package directory and infers a shared library for a package with FFI
  symbols and no entry. [`--compare NEW_DIR`](OPTIMIZATION.md#compare-the-whole-build)
  publishes baseline and optimized binaries together for native or WebAssembly targets.
- **Private functions and markers.** `@oath` can select a private function
  without changing its visibility. A marker on a generic function, an
  unsupported member or another declaration now gets an explicit refusal.
  Mark a concrete top-level wrapper to select a generic instantiation.
- **[Guard-free safety proofs](SUPPORT.md#inspect-local-checks).** A function
  without guards can receive `PROVED` when the checker accounts for every
  instruction and terminator. This includes exclusive `mut` scalar and
  ordinary record parameters. A guard-free proof guarantees neither
  termination nor a particular return value and authorizes no edits.
- **Words and slices.** Local safety handles wrapping shifts, `BoolNot`
  and `BitNot`. A checked shift still needs a bound. Comparisons with
  `SliceLen` [refine bounds on each branch](../oath/safety_lengths.blood).
  For example, after `if xs.len() != 8 { return 0 }`, the checker can
  justify reads at indices 0 through 7 on the continuing path.
- **Constants and data.** The checker resolves supported `LoadConstDef`
  values and preserves unrelated bounds across pure struct, enum, tuple,
  string and floating-point operations. It derives no numeric bounds
  from floating-point arithmetic.
- **Buffers and strings.** The checker tracks the current length for
  `Vec<T>` reads and writes and for `StrByte` reads. Replacing the
  value invalidates old bounds. A proved edit changes just the bounds
  byte at that site. A read already inferred by Blood counts as zero edits.
- **[Direct calls](../oath/safety_calls.blood) and cleanup.** A `Call`
  summary preserves caller bounds only after an independent safety proof
  for the read-only callee on all its typed inputs. Recursive and indirect
  calls remain open. A trap-free `DropSlot` on a whole local or temporary
  discards facts about that slot.

The [generic BIR model](../lean/Oath/BIR/Generic/) now includes constructive
proofs of which values these operations preserve, how verified calls
return to the caller, and exactly which byte a bounds edit changes.
The [ecosystem measurements](BENCHMARKS.md#ecosystem-hardening-and-optimization-071)
show where the checker still leaves operations open.

The separate `--opt-site` command still checks one proposed edit.
Its exit code describes the proof. [CI requiring a changed executable](OPTIMIZATION.md#require-an-optimized-build-in-ci)
must also check the optimization report and file digest.

## Proved

These are guarantees about the linked programs in the supported BIR
model. A proof of agreement with another program inherits the behavior
of the chosen reference. A mathematical oath can specify the result
independently of either implementation.

| Program | Guarantee or confirmed violation |
|---|---|
| [`prime_count_efficient`](../release-examples/prime/prime_count_efficient.blood) | Both programs terminate normally and return the same `i64` for every `u32` from 0 through 10,000,000. [`prime_count_reference`](../release-examples/prime_count_reference.blood) tests divisors through the square root. Both the original and the edited export reject every larger word at entry. |
| [`trial` and `packed`](PRIMES.md#pin-trial-division) | The signed examples agree on the same interval. [Separate mathematical proofs](PRIMES.md#check-the-full-domain-substitution) establish the inclusive prime count and the ordered substitution. |
| [Wrong mask](OPTIMIZATION.md#faulty-bitmask) | `REFUTED` at 9. The write marks the already counted 3 and misses 9. Expected **4**, observed **5**. Every access in this run stays in bounds. |
| [Byte sieve](PRIMES.md#the-wrong-stride) | Counts primes through 1,000,000 under a separate, restricted oath. The wrong stride skips 6: expected **3**, observed **4**. |
| [Exported binary search](SLICES.md#prove-safety-for-every-represented-length) | Normal termination for every represented slice and key. Changing the check on `xs[mid]` preserves the returned value, even on unordered inputs and for lengths above `u32.MAX`. |
| [Lower and upper bounds](SLICES.md#separate-safety-from-sortedness) | For lengths through `u32.MAX`, the result is in `0..xs.len`. On sorted inputs it counts the elements `< key` or `≤ key`. [Replacing the midpoint helper](SLICES.md#substitute-a-helper) preserves each result on the whole safety domain. |
| [Tile border](OATHS.md#direct-blood-reference-oaths) | `(n+2)² − n²` and `4*(n+1)` agree on `0..1,000,000`. The mathematical oath and Blood reference justify the same subtraction edit. |

The [tile example](../release-examples/border/) was written after the
verifier. Both proofs use ordinary imports and attachments. Neither
required a new verifier rule or a program-specific Lean interpretation.
A wrong border calculation gave `REFUTED` at 5: expected 24, observed 11.
See the [paired measurements](BENCHMARKS.md) for Standalone Check and
Source Replay.

### What accepts a proof

The consumer selects the source, contract or pinned oath and reconstructs
the obligations. Tactics, proof files and caches can supply proof terms.
Every positive path runs a fresh [Proof Kernel](../kernel/core/) check
from the [fixed signature](../kernel/core/signature.blood), with no initial
globals or user axioms. A proof of total correctness also requires an
admission witness: Blood's evaluator must confirm a normal return on a
permitted input. A local safety proof covers only the named checks.

| Route | What the consumer checks |
|---|---|
| [Inline contract](BRIDGE.md) | Link the function, match the ordered clauses to the compiled branches, compare the complete reconstructed statements and check every definition and proof. |
| [oath manifest](OATHS.md#review-the-oath) | Check the approved hash, definitions, implementation and admission. For [read-only inputs](SLICES.md), distinguish unconditional safety from the condition for an exact result. Reconstruct the actual linked helper when reusing its proof. |
| [Substitution with oath manifests](OATHS.md#check-a-substitution) | Check both roots and the equality theorem in one ordered graph under the same oath hash. Confirm both admissions. |
| [Blood reference](../oath/reference_replay.blood) | Match the word types and the written interval to the entry branches. Require a finite normal run on each side with a common return value for every permitted input. Evaluate both at admission. |
| [Local safety](../oath/safety.blood) | Reconstruct the entry bounds, transfers, incoming edges including loop backedges, and the condition at each selected instruction. Check the arithmetic proof terms and require all caller obligations to be discharged before editing. |
| [Standalone Check](PROOFS.md) | Check the mathematical statements and certificate in an ordered module or graph. Source Replay additionally establishes the binding to the linked program. |

To confirm a counterexample, `blood.eval` must reproduce the violation.
A [direct counterexample](../oath/reference_replay.blood) also requires a
proof of normal termination of the reference on **its entire interval**.
The reference supplies the expected result at the proposed input.
A trapping or nonterminating reference, a pin mismatch, an empty domain,
a hole or a proof that assumes a narrower domain gives `UNKNOWN`.

### From proof to executable

1. **Select the original.** The [project builder](../oath/build_check.blood)
   follows linked calls from marked and pinned entries in the selected
   target. Stock Blood checks the original code, including ownership and
   existing proof annotations. A pin outside the build stops publication.
2. **Justify each change.** A totality proof must cover every represented
   call or establish the matching entry denial. The builder rechecks the
   proof and admission. Alternatively it checks a local safety proof on
   the [linked frame](../oath/safety_link.blood), matching its control
   flow and operands to the unit used for emission. An unmarked, unpinned
   helper can retain open checks. Its local proof cannot rely on restrictions
   from one caller or replace a required entry proof. `--assume` and
   [per-visit conditions](../oath/safety_windows.blood) are diagnostic only.
3. **Validate the batch.** Recover every coordinate, guard, origin and
   byte span from the original. Check the complete decoded candidate and
   every unrelated byte. Both fields describing an indexed load must
   change together. For a pinned WebAssembly export, also match the host
   and target programs before and after the edit, using each image's offsets.
   If Blood folds a literal array length test, reconstruct both pruned
   images and require the same edits to produce the second from the first.
4. **Emit and publish.** The [emitter](../oath/build_emit.blood) checks
   that stock proof inference stops at an authorized new annotation.
   It replaces the matching LLVM definition and every emitted copy.
   The build links privately and [rechecks the inputs](../oath/build_inputs.blood)
   before replacing the output.

Dropping `requires` from the sieve preserves the proof on the pinned
interval. It leaves larger inputs uncovered. In the [single-site comparison](OPTIMIZATION.md#compare-one-edit-at-a-time),
O1 still succeeds and O2 stops at `coverage` on both targets. The
length-limited lower-bound proof likewise cannot authorize the unrestricted
search export.

<a id="proved-in-lean"></a>

## Formal rules proved sound

Lean 4 checks the [independent soundness proofs](../lean/README.md).
`nanoda` rechecks the exported theorems and their dependencies.

- **[Calculus and checkers](../lean/README.md#what-is-proved).** The
  formalization proves confluence, typed preservation, consistency
  under checked extensions, sound acceptance by `checkModule` and
  `checkGraph`, and [relocation of imported declarations](../lean/README.md#checked-imports-and-relocation).
- **[Execution](../lean/README.md#scalar-bir-adequacy).** Given a checked
  proof, independent validation of the serialized BIR and the required
  interpretation, the theorems derive finite executions in the formal
  machine. They cover loops, direct recursion, [words](../lean/README.md#fixed-width-operations),
  [owned byte arrays](../lean/README.md#owned-arrays-and-prime-counting),
  [read-only views and calls](../lean/README.md#immutable-views-and-calls).
- **[Reading the specification](../lean/README.md#from-a-checked-graph-to-an-optimized-program).**
  For supported mathematical oaths, the checker follows the selected
  definitions through their types and bodies. Every dependency used
  to determine a public result must be transparent. For a Blood
  reference it reconstructs the two executions directly. Independent
  termination witnesses allow the algorithms to take different numbers
  of steps. A validated disagreement excludes every accepted agreement
  proof for those programs and that oath.
- **[Preservation](../lean/README.md#single-site-preservation).** The
  decoders retain instruction locations and recover the same programs
  as the original decoders. Normal termination of the original rules
  out a failing guard on every reachable visit, including after a loop
  back edge or a return to a caller. The edited run reaches the same
  states and result. [Release correspondence](../lean/Oath/BIR/Release.lean)
  binds both versions to the selected library links.
- **[Entry denial](../lean/Oath/BIR/ReferenceEntry.lean).** For `u8`,
  `u16`, `u32` and `u64`, [Reference.Request.bound](../lean/Oath/BIR/Reference.lean)
  combines in-domain preservation with the behavior on every excluded
  word. Both versions reach the same `RequiresViolation` at the same
  origin before visiting the edit. [Slice.Total.bound](../lean/Oath/BIR/ViewTotal.lean)
  covers the read-only export on every represented call.
- **[Simultaneous edits](../lean/Oath/BIR/Generic/Batch.lean).** The v33
  reader handles 128 operation tags and six terminators. The [machine](../lean/Oath/BIR/Generic/Machine.lean)
  tracks scoped memory and loans. Unmodeled instructions make open
  requests with arbitrary replies. `Batch.sound` requires a valid batch
  and the guard preconditions on **every reachable visit in the original**.
  Under these hypotheses, [simultaneous preservation](../lean/Oath/BIR/Generic/Elimination.lean)
  gives the same reachable states, steps, blame and infinite executions.
  It requires no termination hypothesis. Connecting the Blood analysis
  to those semantic preconditions remains a trusted step.
- **[Local safety](../lean/Oath/BIR/Generic/Enum.lean).** The enum proofs
  establish that a valid input tag selects the matching arm and that a
  permitted payload read uses the active variant. The [operation proofs](../lean/Oath/BIR/Generic/Operations.lean)
  show that the modeled floating-point and SIMD calculations and nested
  length reads change only the destination register. For a copied float
  or a borrowed vector element, they relate the index check to the
  current length. [Decoder controls](../lean/Checks/Multisite.lean) reject
  mismatched ownership, layouts, operand widths and SIMD masks.
  Lane tags 20 and 21 and binary tags 37 through 39
  remain opaque requests with no editable fields. The reader rejects
  lane tag 22 and binary tag 40, including in lane binary operations.

### Refusal controls

The [22 translation controls](BRIDGE.md#translator-faults) include
standalone-accepted mathematics for incorrect translations. Five further
refusal theorems cover a disagreement, a trapping reference, a divergent
reference, a wrong interval or denial branch, and an unsafe read.
The [Blood tests](../oath/opt_wire_tests.blood), [installed CLI tests](../integration/optimization_tests.blood),
[independent Lean tests](../lean/Checks/Optimization.lean) and
[kernel examples](../lean/Refusal.lean) exercise five optimization
failure families:

| Fault | What rules it out |
|---|---|
| Wrong site, operand, control flow, origin, target or ABI | Reconstruct the instruction from the original link and match the complete program and release unit. |
| Uncovered callers, changed guard or fallback | Check the entry domain and both release links. The [remainder example](../lean/Checks/direct/remainder/export.blood) proves `7 % n` on `1..9`; zero still reaches division by zero in the export. |
| Unrequested edit, one projection only or malformed framing | Reconstruct all required byte spans and require exact equality everywhere else. |
| Replacing a trap with a proof gap | `cells(4)` traps at origin 4. Changing the store to assume its bound would produce `ProofGap` at the same origin. |
| Relying on successful early iterations | `nest(3)` completes two stores at the same instruction. On the third visit it traps at origin 20. The edit would create a proof gap there. |

The last two edits pass the literal edit check. Neither has the required
normal execution. A proof gap means that a compiler assumption failed;
it cannot serve as a concrete trap counterexample.

<a id="per-artifact-certification"></a>

### Proofs for individual programs

The universal proofs apply to any inputs meeting their premises.
The routine workflow checks the particular certificates, counterexamples
and BIR files by compiled execution. `--full-artifacts --external` adds
[Lean kernel reductions](../lean/README.md#real-proofs-by-lean-kernel-reduction)
and external checks for 13 modules, the `unsigned` graph, six scalar
linked graphs and the three segments of the immutable library. These
include eight concrete scalar execution proofs, two comparisons, six
scalar fault controls and eight literal word decoder equations.

The prime and slice programs receive compiled validation in both modes.
The byte midpoint and first-true scan have checked derivations without
independent BIR execution theorems. See [reduction coverage](../lean/README.md#certification-coverage).

## Tested

### Local 0.7.6 release verification

We used Blood 0.0.28, LLVM 21.1.8 and Lean 4.37.1 on Linux x86-64.
Each build started with a separate clean checkout and an empty Blood
workspace cache. Verdict reuse was disabled. We [timed Standalone Check and Source Replay](BENCHMARKS.md)
on five programs in the extracted archive.

| Check | Result |
|---|---|
| Local archive | Both clean builds produced byte-identical archives: 149,023,096 bytes and 465 files each. The [three checksum lists](#reproduction) passed, and the extracted proofs matched the installed copies. |
| [Blood workflow](../integration/verify.blood) | Zero lint findings across all six Blood Oath packages. All **111 VM** and **427 native** tests passed, including the installed command tests, with no cached, skipped, refused or omitted tests. All 56 proof benchmark and 56 Replay samples passed the work and size checks. |
| [Standalone Check](../lean/Verify.lean) | The independent Lean reference checker accepted 24 modules and 35 graphs, refused each at zero fuel and rejected requests above the limits. The Blood and Lean CLIs agreed on **1,975 pairs**, including mutations with recomputed checksums. |
| [Independent BIR checks](BRIDGE.md#independent-scalar-validation) | 38 files, 27 distinct envelopes. These include seven reference/candidate pairs and seven refuted cases. |
| [Lean audit](../lean/Audit.lean) | 12,177 declarations. Nine small checker reductions share an allowance of 4,608 ticks. The [refusal suite](../lean/Refusal.lean) uses 512 of 512 steps and 7,764 of 8,192 literal bytes including the mixed instruction stream. |

We checked the [default and full exports](../lean/External.lean) from the
same clean Lean build. All four `nanoda` checks passed. The constructive
proofs use only `propext` and `Quot.sound` as axioms. The aggregate also
uses `Classical.choice`.

| Export | Constructive proofs | Aggregate |
|---|---:|---:|
| Default | 119 roots / 3,137 declarations | 460 roots / 10,816 declarations |
| `--full-artifacts` | 119 roots / 3,137 declarations | 547 roots / 12,024 declarations |

All 20 [kernel replay units](../lean/README.md#real-proofs-by-lean-kernel-reduction)
stayed below the 3,670,016 KiB resident memory limit. `Refusal` peaked
at 1,387,576 KiB. Of the 19 additional units in `--full-artifacts`,
`CallContract` had the highest peak at 3,448,472 KiB.

### Installed commands

- Stock Blood and the embedded driver each ran all 27 tests from Blood's
  unmodified `pkg/core` in separate temporary projects.
- The [CLI test](../integration/cli_tests.blood#L130) checks that `prove`
  selects only the marked function beside a struct and a trait called
  `oath`. Both `check` and `prove` report `UNKNOWN` for `@oath` on the struct.
- The [lock workflow](../integration/workflow_tests.blood) pins `x + x`
  on `0..100`, changes it to `2 * x` and checks fresh, cached and
  zero-budget runs. Changing it to `x + 1` gives `REFUTED` at zero.
  Stale Certificates, damaged locks, a different signature and an
  attempted change of reference are refused. A failed build leaves the
  previous executable intact.
- A loop under `i < xs.len` gets an independent proof of the access
  already inferred by Blood. The weakened `i <= xs.len` leaves the
  check open. Two input bounds for a byte addition yield `CONDITIONAL`;
  incompatible bounds give `UNKNOWN`.
- [Read-only inspection](SUPPORT.md#inspect-local-checks) of
  [`check.blood`](../kernel/core/check.blood) exposes six conditional
  checks in three blocks of `Kernel.load`. `Kernel.synth` has eight open
  goals: seven in `remaining`, including a `LoadPlace`, and one `BufGet`
  bound in `stock_only`.
  These observations establish no correctness result for the verifier itself.
- The [borrowed vector test](../integration/project_tests.blood) builds and
  runs a project with two independently proved indices and zero edits.
  Changing `return item.n` to `return item.n + 1` leaves the index proof
  intact. The addition needs an overflow proof, so the build refuses to
  replace the executable.

### Executable checks

- **Pinned sieve.** The native and WebAssembly project builds remove
  the two load checks and one addition check. `prime.so` and `prime.wasm`
  both returned 4 for 9 and 664,579 for 10,000,000. Both trapped at
  10,000,001 with trap code 5. After a trap, [discard the WebAssembly instance](https://github.com/anomalyco/blood/blob/v0.0.28/docs/guide/ffi.md#L63)
  and start a fresh one for subsequent calls.
- **Binary search.** The `search.wasm` build removed the load check and
  the addition check. On `[1, 4, 4, 9]`, the export returned positions
  0, 1, 3 and 4 for keys 0, 4, 7 and 10. Both WebAssembly examples passed
  `wasm-validate` 1.0.36.
- **Mixed code.** The [installed test](../integration/workflow_tests.blood)
  captures the LLVM passed to Clang. A marked loop loses three checks and
  an unmarked helper two calls below a marked entry loses one. The
  unrelated `mix.run` keeps the [stock trap counts](BENCHMARKS.md#proof-directed-optimization)
  and still traps at index 64. Marking `mix.run` makes its incomplete
  proof mandatory. The build returns `UNKNOWN` and preserves the binary.
- **Copies in other shards.** The [project tests](../integration/project_tests.blood)
  capture the LLVM IR sent to Clang. Native `--lto off` checks both
  search helpers and their inlining copies. Native and WebAssembly
  `--lto thin` check both owners and require zero emitted copies.
  Separate guarded remainders exercise numbered and inline branch weights.
- **Matched builds.** The [project tests](../integration/project_tests.blood)
  compare `build --compare` with independent stock and optimized builds on
  Linux x86-64 and WebAssembly. The [single-site tests](../integration/optimization_tests.blood)
  also exercise `prove --opt-site` and its separate optimization report.

## Still trusted

1. **The specification.** Review the contract, Blood reference or
   mathematical definitions, the input domain and their interpretation.
   A hash identifies the reviewed inputs. It cannot establish intent.
2. **The Blood implementation.** The [Proof Kernel](../kernel/core/)
   contains 704 lines of code in seven production files, excluding blanks
   and full-line comments. Its [package](../kernel/package.blood) has no
   dependencies or capabilities. The verifier also relies on decoding,
   source lowering and linking, clause matching, BIR translation,
   `blood.eval` and the implementation of the optimization checks,
   including translation of local bounds to arithmetic obligations.
   The differential tests leave implementation equivalence unproved.
3. **Independent checks.** The BIR theorems use an independent decoder and
   the formal v33 semantics. They rely on the interpretation of that
   machine, identification of the inputs, reification, export and the
   checking kernels. Compiled checks also rely on Lean's compiler and runtime.
4. **Executables.** Wasm branch pruning, definition placement, LLVM and
   WebAssembly code generation, linking, the runtime and hardware lie
   outside the proofs. Callers must supply valid representations and
   sufficient memory and stack. See the [design boundary](../DESIGN.md#trust-boundaries).

## Reproduction

Start from a clean checkout with the [native prerequisites](../README.md#get-started),
Clang, LLD and `wasm-ld` on `PATH`. For an offline build put the
source archive for [the pinned revision](https://github.com/anomalyco/blood/archive/c3b7430d145ebedb7248e0b92a86780d14c8c211.tar.gz)
at `build/blood-0.0.28.tar.gz`. The [bootstrap](../integration/build.blood)
checks its SHA-256:
`b5b87eea7f4be87bf54194b66977b2acbd07c45679f7fc3d77572fec9adc9804`.
Use a new private Blood workspace cache outside the
checkout, with an absolute path and no `.` or `..` segments.

```sh
export BLOOD_JOBS=4 BLOOD_THREADS=4 BLOOD_NO_VERDICT_CACHE=1
unset BLOOD_DB BLOOD_STD_STORE BLOOD_OBJ_CACHE
BLOOD_CACHE_DIR=$(mktemp -d) || exit 1
export BLOOD_CACHE_DIR
blood run integration/verify.blood
```

For development, run `blood run integration/build.blood` once and keep
the same `BLOOD_CACHE_DIR`. Then `blood run integration/verify.blood -- --fast`
runs lint and focused unit tests. Use the full command above for distribution
builds, archive Replay, both test engines and benchmarks.

Verify the archive as in the [Blood workflow](../.github/workflows/verify.yml):

```sh
(
  set -eu
  version=$(sed -nE 's/^pub const VERSION: str = "([0-9.]+)"$/\1/p' oath/version.blood)
  cd build
  archive="blood-oath-$version-blood-0.0.28-x86_64-unknown-linux-gnu.tar.gz"
  sha256sum -c "$archive.sha256"
  tar -xzf "$archive" blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -u ../../integration/graphs.sha256 proofs/GRAPHS.sha256
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain) and GNU `time`,
run the [independent workflow](../.github/workflows/lean.yml):

```sh
(
  cd lean || exit 1
  export LEAN_NUM_THREADS=2
  lean --run Verify.lean --external ../build/blood-oath/proofs ../build/bin/blood-oath
)
```

For [individual program proofs](#proofs-for-individual-programs), add
`--full-artifacts` after `--external`. For a baseline and optimized binary, use
the [comparison commands](BENCHMARKS.md#proof-directed-optimization) with a new
output directory. The [offline guide](OFFLINE.md) reproduces the linked
results from the archive. The three checksum lists for the local 0.7.6
archive cover **163 files and 4,992,281 bytes** without overlap:

| List under `proofs/` | Contents | Files | Bytes |
|---|---|---:|---:|
| [SHA256SUMS](../integration/proofs.sha256) | 18 mathematical module pairs | 36 | 761,728 |
| [GRAPHS.sha256](../integration/graphs.sha256) | 10 mathematical graph pairs | 20 | 688,345 |
| `LINKED.sha256` | 6 contract pairs, 25 graph pairs, 3 OCV2 and 4 OCV3 Counterexamples, 38 BIR files | 107 | 3,542,208 |

### Build history and Replay

These identifiers belong to the local 0.7.6 build:

```text
archive SHA-256         c403c6c6b5aa3b74d8f33370b828b4f2eb9f3fca918f72e34f62f50e9da846f7
bin/blood-oath SHA-256  3237e3746677d8011d66348c0c1e0fe88cc5268043eca50dffb66313c6e50492
compiler_image          83ca7b201fc19d41c05a8fda6e8301df65247e587d992c55dd201da44528cec2
std_store               1315322fa01b28cb736a6f9515a3cdaa82fb593e7b854668466426d454104df1
```

Compared with the [published 0.7.5 archive](https://github.com/komplexkonjugat/blood-oath/releases/tag/v0.7.5),
all 56 mathematical files and 38 BIR files were byte-identical. All nine
distinct oath hashes stayed the same. The 31 linked statement and
Certificate pairs and seven Counterexamples changed with the compiler
image and standard library. Source Replay of `example.midpoint` returned
`UNKNOWN` with the 0.7.5 Certificate and also with a standard library
sealed to a different 0.7.6 executable.

Keep the [executable and sealed standard library](../oath/compiler.blood#L59-L74)
together. The verifier [checks the project's toolchain pin](../oath/selection.blood)
before proof reuse. Blood's workspace database under `BLOOD_CACHE_DIR`
is separate from this store and from the Blood Oath evidence cache
selected with `--cache`.

In the local 0.7.6 run, all 38 Source Replay reports matched the
packaged JSON byte for byte: 31 `PROVED` and seven `REFUTED`.
A cache hit reuses the candidate proof
or point. The consumer reconstructs the obligations and checks the
result again. `--budget 0` disables proof search and retains checking.
An explicit `--expect-oath` must agree with the selected lock entry.

The Proof Kernel and [checking limits](../kernel/RULES.md#checked-imports)
are unchanged: 32,768 table nodes and 2,000,000 ticks per module,
16,000,000 ticks per graph.

## Roadmap

- **0.8.0:** Grounded binary translation validation for source lowering,
  WebAssembly and core x86-64 machine code.
- **0.9.0:** Algebraic data types, byte views, `char` and three outcomes
  for `fails`: return, failure or trap.
- **0.10.0:** Full signed arithmetic and exclusive `mut` borrowing.
- **0.11.0:** Collection contracts and concrete generics.
- **0.12.0:** First-order algebraic effects.
