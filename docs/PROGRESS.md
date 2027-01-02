# Bloath 2027.1.0: verification report

For a supported export, [final-binary Replay](#final-binary-replay) checks
the translation from selected Blood source through compiled instructions
to the bytes of a WebAssembly module or a Linux x86-64 shared library.
The source verdict, the translation result and the caller's
[installation obligations](#what-you-trust) are separate.

The [worked example](OPTIMIZATION.md) starts with a reviewed trial
division function in `oath.lock`. Its replacement uses a packed sieve.
The proof covers all 10,000,001 permitted inputs. A project build removes
both bounds checks on reads and the overflow check on the count. The
entry guard still rejects larger inputs. See the [emitted code](BENCHMARKS.md#proof-directed-optimization).

Bloath targets [Blood 0.0.30](https://github.com/anomalyco/blood/tree/v0.0.30),
revision `c28f09053cb2fdabfd3bd6ee6aa8222ad3614309`. The compiled Blood
intermediate representation is [BIR v33](https://github.com/anomalyco/blood/blob/v0.0.30/compiler/bir/bir.blood#L1-L4).
The verification model remains `oath-bir-v4`, `CACHE_FORMAT` is 52, `FORM_VERSION` is 7, `SLOT_FORM_VERSION` is 5, and `OLDEST_CHECKOUT_PIN` is `0.0.30`.

**On upgrade, regenerate linked Certificates, Counterexamples and caches.**
Linked results bind the compiler image and standard library. A Blood
reference's oath hash includes the compiled BIR. If it changes, review
the reference again before updating the pin.

## What changed in 2027.1.0

- **Native proofs.** The command line, attachments and the [62 installed
  modules](../math/) share one headerless `.proof` language. See the
  [migration guide](PROOFS.md#migrating-from-09-to-202710) for loop
  summaries, named method arguments and step-level diagnostics.
- **Release versions.** The first release for a Blood pin has three
  components. Subsequent Bloath revisions on that pin add `.1`, `.2`
  and so on. `bloath --version` reports the Blood version separately.
- **Offline verification.** The [distribution](../integration/build.blood)
  supplies `OKS1` statements and both `OKP1` and `OKC1` certificates.
  The [Lean array suite](../lean/Checks/Arrays.lean) uses existing BIR
  files when available and otherwise runs `bloath emit` on the examples.

### Blood 0.0.30 compatibility

- **Blood 0.0.30.** Set `toolchain: "0.0.30"` in `workspace.blood` or the standalone
  `package.blood`. [Proof commands](../oath/compiler_tests.blood) require
  an exact match, even with a cached Certificate and `--budget 0`.
  The [49-line compiler patch](../integration/blood-0.0.30.patch) still
  exposes the driver entry point and recognizes `@oath`. Only the patch's
  line offsets changed.
- **Ownership checks.** Blood now rejects rebinding a lent local while an
  inline slot borrowed from it is still live. It also rejects returning or
  storing a `view buf<T>` borrowed from a lent local. Finish reading the
  borrow before rebinding, or keep an owned copy. The
  [upstream upgrade guide](https://github.com/anomalyco/blood/releases/download/v0.0.30/UPGRADE.md)
  lists the new checks. The public standard library and package signatures
  are unchanged.
- **Enum matches.** Blood can now read a scalar payload from the register
  whose tag it tested. For an exhaustive switch on a borrowed enum,
  [Bloath](../oath/safety_match.blood) checks the source register,
  declaration, variant and field at the start of the matching arm. The
  [Lean checker](../lean/Oath/BIR/Generic/SafetyArms.lean) tracks the
  tagged register and the slot it was copied from. A different register
  of the same type does not establish the active variant.
- **Verification workflow.** [CI](../.github/workflows/verify.yml) shares
  one verified archive across the unit, integration, benchmark and Lean
  jobs. The jobs still run the checks with verdict caching disabled.
  [Tagged builds](../.github/workflows/release.yml) start without cached
  native objects or Lake outputs.

### Release contents and verification boundaries

- **Pure-Blood `bloath-e2ev` and optional Lean reference checker.**
  The default release archive (`bloath-2027.1.0-blood-0.0.30-x86_64-unknown-linux-gnu.tar.gz`)
  is 100% pure Blood and ships `bin/bloath` and `bin/bloath-e2ev` with no Lean
  runtime or library dependency. Pure-Blood `bloath-e2ev` separates two modes:
  ground replay (`--native-ground|--wasm-ground`, invoked by
  `bloath --require-translation`) covers single-argument unsigned word
  `compose` entries on `toolchain: "0.0.30"` (LLVM route for single-block
  32-bit safety entries such as `xorshift_next` on x86-64 and `run_start` on
  Wasm32; structural route for `varint_len`, `ilog`, and `frame_samples`),
  while direct BIR-to-artifact mode (`bloath-e2ev wasm32|x86_64 SYMBOL
  SUBJECT.bir ARTIFACT`) covers all five ecosystem examples (`varint_len`,
  `ilog`, `value_size`, `frame_samples`, `slots_of`), `prime_count_efficient`,
  `tiles.frame`, and supported view (`is_gif`), record (`exit_code`), and
  optional-byte (`packed_nibble`) shapes on both x86-64 and Wasm32.
  Direct validation includes Blood 0.0.30 LLVM cdylibs with the
  [trapping blame dispatcher](../e2ev/contract.blood) and Wasm modules.
  `value_size`, `slots_of`, and those view/record/optional-byte shapes are
  validated in direct mode, not in `--native-ground`/`--wasm-ground` ground
  replay.
  `--require-translation` resolves `OATH_REPLAY`
  first (binding, never falling back), then sibling `bloath-e2ev`, sibling
  `oath-replay`, `PATH` `bloath-e2ev`, and `PATH` `oath-replay`. The optional
  Lean reference checker ships separately as
  `bloath-lean-2027.1.0-blood-0.0.30-x86_64-unknown-linux-gnu.tar.gz` containing
  `bin/oath-replay`, `LICENSE` and `README.md`, for multi-argument word-entry
  ground replay (`scalar`, `control`, `numeric`, and Wasm `aggregate`
  profiles) and standalone Lean checks. For Blood 0.0.30,
  `oath-replay --native-ground` validates supported infallible LLVM
  cdylibs and the structural fallback. The [Lean frame model](../lean/Oath/X64/LLVM/Frame.lean)
  and [runtime service checks](../lean/Oath/X64/LLVM/Services.lean) still
  use the previous trap layout. Extending the proofs to the new thread-local
  storage layout, split dispatcher and cleanup path remains open.
- **Pure-Blood proof kernel (`kernel/core/`).**
  `oath_kernel` has 620 lines of code in seven files, with no dependencies.
  It uses `OKS1`/`OKP1`/`OKC1` envelopes, Compact Codecs C and D, cross-goal
  DAG sharing and a single proof graph format for `bloath proof`.
  The [offline guide](OFFLINE.md) describes how to check the native
  statements with both Blood and the independent Lean implementation.
- **Seven structured zero-`.proof` cuts.**
  Synthesizes and replays compact shared-column proof graphs without `.proof`
  attachments across the 475 normalized equivalence classes and slice gates
  in `kernel/tests/StructuredGates.lean`.
- **Independent soundness proofs.** The [Lean audit](../lean/Checks/AxiomAudit.lean)
  and [external check](../lean/External.lean) permit only
  `{propext, Quot.sound}`. See [local verification](#tested) for the export counts.
- **Offline `bloath guide`, read-only `bloath diagnose --json`, and Lab ergonomics.**
  `bloath guide [overview|grammar|tactics|math|workflow] [--json]` works from
  the executable alone. `bloath diagnose --json` reports read-only structured
  pin blockers, goal IDs and bounded mismatch paths. The commands include
  `pin` diagnostics, `refute` baseline totality reuse, deterministic release
  relocation and stage-specific grounding diagnostics
  (`oath/ground_diagnostics.blood`).

## Earlier releases

### Translation checking and isolated queries

- The [compiler query database](../oath/query_db.blood) is isolated from
  the workspace database and the evidence cache. Selection starts at
  `Qv2Roots.Defs` and links just the selected functions and their transitive
  callees with `FunctionCone`. Discovery still reads project metadata.
  Functions outside the marked or pinned roots and their callees receive
  no proof obligations or edits in a project build.
- [`refute`](SUPPORT.md#replay-a-counterexample-in-lean) searches for a
  violation and deterministically shrinks a confirmed input. A smaller
  input must still reproduce the failure. `oath-replay --ocv` independently
  checks OCV1 scalar contract failures against the supplied BIR. Use
  source Replay for OCV2 and OCV3. A failed search yields `UNKNOWN`.
- Proof, local safety and editing share a [canonical BIR v33 model](#formal-rules-proved-sound).
  On a single `prove` or `replay`, repeat `--opt` to check a batch of
  sites together. `build --opt 3` selects the compiler optimization level.
- [`--require-translation`](OPTIMIZATION.md#require-a-checked-translation)
  requires a validated delivery for each requested target. The two
  routes are validated LLVM `-O3` and an automatically selected,
  structurally certified fallback.
- The [independent Lean reference checker](../lean/README.md) exposes both
  target checks. The pure Lean `oath-inventory` checks the exported theorem
  inventory. The [acceptance comparison](../lean/README.md#acceptance-comparison)
  originally covered 32 selected constructive statements.

### 0.7.5: Blood 0.0.27 support

Blood's [upgrade notes](https://github.com/anomalyco/blood/blob/v0.0.27/releases/pending/v0.0.27.upgrade.md#L43-L48)
describe the compiler cache change from 43 to 47. `FORM_VERSION` and
`SLOT_FORM_VERSION` remain at 5. BIR v33 removes `CellDrop` from slot ownership
without changing the instruction tags. The [independent reader](../lean/Oath/BIR/Generic/Frames.lean)
checks both slot declarations and frame plans. The [controls](../lean/Checks/Envelopes.lean)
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
Before accepting the [pruned unit](../oath/opt_prune.blood), Bloath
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
  a bound on a different vector. Bloath can independently prove an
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

Bloath 0.7.2 updated the embedded compiler to Blood 0.0.25.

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

Repeat `--opt` to check a batch of proposed edits.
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
from the [fixed signature](../kernel/core/data.blood), with no initial
globals or user axioms. A proof of total correctness also requires an
admission witness: Blood's evaluator must confirm a normal return on a
permitted input. A local safety proof covers only the named checks.

| Route | What the consumer checks |
|---|---|
| [Inline contract](BRIDGE.md) | Link the function, match the ordered clauses to the compiled branches, compare the complete reconstructed statements and check every definition and proof. |
| [oath manifest](OATHS.md#review-the-oath) | Check the approved hash, definitions, implementation and admission. For [read-only inputs](SLICES.md), distinguish unconditional safety from the condition for an exact result. Reconstruct the actual linked helper when reusing its proof. |
| [Pinned substitution](OATHS.md#check-a-substitution) | Reopen the reference in `oath.lock`, match the approved oath hash and check the candidate against that reference. |
| [Blood reference](../oath/reference_cli.blood) | Match the word types and the written interval to the entry branches. Require a finite normal run on each side with a common return value for every permitted input. Evaluate both at admission. |
| [Local safety](../oath/safety.blood) | Reconstruct the entry bounds, transfers, incoming edges including loop backedges, and the condition at each selected instruction. Check the arithmetic proof terms and require all caller obligations to be discharged before editing. |
| [Standalone Check](PROOFS.md) | Check the mathematical statements and certificate in an ordered module or graph. Source Replay additionally establishes the binding to the linked program. |

To confirm a counterexample, `blood.eval` must reproduce the violation.
A [pinned counterexample](../oath/pinned_counter.blood) also requires a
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
  formalization proves that an accepted graph establishes the requested
  result under its remaining external assumptions. A closed graph has none.
  The proofs include [relocation of imported declarations](../lean/README.md#checked-imports-and-relocation).
- **[Execution](../lean/README.md#scalar-bir-adequacy).** Given a checked
  proof, independent validation of the serialized BIR and the required
  interpretation, the theorems derive finite executions in the formal
  machine. They cover loops, direct recursion, [words](../lean/README.md#fixed-width-operations),
  [owned byte arrays](../lean/README.md#owned-arrays-and-prime-counting),
  [read-only views and calls](../lean/README.md#immutable-views-and-calls).
- **[Reading the specification](../lean/OathKernel/Adequacy/Specification.lean).**
  The consumer selects the contract, bounded mathematical result or
  Blood reference before reading the certificate. For a reference, both
  linked entries must return the same word throughout the selected
  interval. Their executions may take different numbers of steps.
- **[Preservation](../lean/README.md#batch-preservation).** The
  v33 decoder retains instruction locations for the whole batch. Normal termination of the original rules
  out a failing guard on every reachable visit, including after a loop
  back edge or a return to a caller. The edited run reaches the same
  states and result. [Release correspondence](../lean/Oath/BIR/Release.lean)
  binds both versions to the selected library links.
- **[Entry denial](../lean/Oath/BIR/EntryDenial.lean).** Outside the
  reference interval, [`Result.export_denial`](../lean/OathKernel/Adequacy/Refusal.lean)
  requires coverage of the implementation's own exported entry. With
  that coverage the edit preserves rejection of excluded inputs.
  For read-only views, [`native_immutable_total`](../lean/OathKernel/LoopsAdequacy/Views.lean)
  establishes a return on every eligible input given the linked helper,
  admission witness, local progress argument and successful Replay.
- **[Simultaneous edits](../lean/Oath/BIR/Generic/Batch.lean).** The v33
  reader handles 128 operation tags and six terminators. The [machine](../lean/Oath/BIR/Generic/Machine.lean)
  tracks scoped memory and loans. Unmodeled instructions make open
  requests with arbitrary replies. [`Batch.sound`](../lean/Oath/BIR/Generic/WideEdits.lean)
  requires exact byte validation and the guard conditions on **every
  reachable visit in the original**, under the permitted choices.
  The simultaneous edit preserves reachable states, steps, blame and
  infinite executions. It requires no termination hypothesis.
  [Safety plans](../lean/Oath/BIR/Generic/SafetyAuthorization.lean) and
  [project coverage](../lean/Oath/BIR/Generic/Project.lean) establish
  those premises for supported requests. [`Release.batch_sound`](../lean/Oath/BIR/Release.lean)
  checks the pinned release digests and relates both versions of the
  verified program to both target links, including relocated edits and
  excluded inputs. These are theorems about the formal checks.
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

### Final-binary Replay

A passing `oath-replay --wasm-ground` or `--native-ground` binds the
following inputs **in one check**. It applies to the selected entry and
exact file, under the installation contract in the consumer pin.

1. **Authority and source.** The checker compares the delivery to the
   independent consumer pin, including the target, source profile,
   descriptors, source closure, entry, symbol and argument widths.
   `reference` mode also binds the canonical single-entry `oath.lock`,
   reference source and BIR, oath hash, interval, admission witness and
   graph statements. The delivery must supply a valid comparison proof.
   `safety` mode instead checks the marked entry's plans. Its conclusion
   concerns guard safety. The [source checks](../lean/Oath/Source/Compose.lean)
   connect the selected source to `original.bir`.
2. **Edits and release.** The checker reconstructs the whole batch on
   the original, verifies `edited.bir`, then matches `release.bir` and
   `optimized.bir` for the target. An empty batch requires unchanged
   bytes within each pair. The current reference profile requires an
   empty batch. Each step must use the previous step's exact output.
3. **Two-Path compilation.** After the source check, the
   [fallback driver](../lean/Oath/Ground/Fallback.lean) tries the LLVM
   `-O3` offer first. A missing or declined offer triggers the structural
   path on the same input key. It emits and checks a new image. A failed
   source check blocks both paths. Replay reconstructs the route decision
   and checks the selected image, including a declined offer when supplied.
   It cannot repair an incomplete delivery.
4. **Exact file and installation.** The [Wasm32 check](../lean/Oath/Wasm/Replay/Validate.lean)
   covers the baseline and delivered `.wasm`. The [Linux x86-64 check](../lean/Oath/X64/Replay/Validate.lean)
   covers the delivered ELF `ET_DYN` `.so`. The target checks connect
   formal execution under the pinned installation conditions to the
   observations allowed by the selected source. They preserve the
   applicable input domain. They do not establish termination for
   arbitrary safety-only inputs.

`bloath` additionally [compares current files and the selected lock](../oath/ground_source.blood)
to the pin. A [required build](../oath/ground_build.blood) binds the
current release links and compiler output, rechecks its inputs and
installs all requested files and receipts together. For each validated
target, keep `key_sha256` for the inputs, `route` for the selected path
and `artifact_sha256` for the delivered bytes. **The input key alone
identifies neither the route nor the output.** Compare the artifact
digest to the file you install. The build's `capture_key_sha256` and
`capture_profile` describe its own compiler invocation. Native required
builds use ThinLTO; the independent checker's fixed toolchain descriptor
says `no LTO`. The descriptor is part of the checked input and cannot
attest to how the file was built. Replay checks the bytes themselves.

The public modes currently take one closed word entry. The BIR results
for slices do not imply a public slice entry for these modes. LLVM
validation does not cover grouped-turn or tail SIMD loops. If neither
route validates, translation remains `UNKNOWN`. Also outside current
support are general ADTs and `mut` in `equiv`, `fails` as a separate
outcome, private-field invariants, contracted `std` collections,
generic proofs, closures and effects. See the [support guide](SUPPORT.md#where-verification-stops).

### Refusal controls

The [22 translation controls](BRIDGE.md#translator-faults) include
standalone-accepted mathematics for incorrect translations. Five further
refusal theorems cover a disagreement, a trapping reference, a divergent
reference, a wrong interval or denial branch, and an unsafe read.
The [Blood tests](../oath/opt_wire_tests.blood), [installed CLI tests](../integration/optimization_tests.blood),
[independent Lean tests](../lean/Checks/DirectResults.lean) and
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

The universal proofs apply to inputs meeting their premises. For a
particular program, select its specification independently and check
the binding to the linked BIR. The [standalone checker](../lean/README.md#checking-a-program-and-an-edit)
can replay a certificate and validate the selected entry and proposed
edits. The [routine suite](../lean/Tests.lean) uses compiled checks for
selected certificates and BIR files, with a bounded [Lean kernel smoke
suite](../lean/README.md#real-proofs-by-lean-kernel-reduction) for refusal
and execution controls.

## Tested

### 2027.1.0 verification requirements (Blood 0.0.30)

The [verification driver](../integration/verify.blood) requires at least
**534 native unit tests** and **189 native integration tests**, or **723**
in the combined run. The pure `e2ev` suite runs separately on both engines.
Skipped, refused and cached verdicts do not satisfy these checks.

### Historical baseline: local 0.9.1 verification (Blood 0.0.30)

These are local results on Linux x86-64 with Clang and LLD 21.1.8 and
Lean 4.37.1. See [benchmarks](BENCHMARKS.md) for the compiler image,
standard library, archive digest and paired Check and Replay measurements.

| Check | Result |
|---|---|
| [Distribution](../integration/build.blood) | A clean build with a new cache reproduced the archive byte for byte. All three checksum lists passed. All 38 linked reports used the same compiler image and standard library, with 31 `PROVED`, seven `REFUTED` and empty axiom lists. |
| [Blood workflow](../integration/verify.blood) | Zero lint findings. **318/318** VM and **737/737** native tests passed, including the native integration suite. The pure `e2ev` suite passed **9/9** on each engine. No skips, refusals or cached verdicts. |
| `blood test e2ev --engine native` | **13/13** passed, including the live translation tests. |
| [Benchmarks](BENCHMARKS.md) | All eight mathematical modules and four Replay pairs passed their work and size limits. |
| [Ecosystem examples](../release-examples/ecosystem/) | All five packages returned `PROVED` with empty axiom lists. Removing `x = x \| (x >> 32)` from `pb_varint_len` gave `REFUTED` at `v = 4611686018427387904` in `prove`, `refute` and `replay`. The implementation returned 5; the reference returned 9. |
| [Stock and baseline builds](../release-examples/ecosystem/varint_len) | With `--release --lto thin`, all 23 x86-64 and 10 Wasm32 object keys and file digests matched. Each linked binary matched stock Blood byte for byte. |
| Offline `bloath-e2ev` | On separate `--translation --lto off` builds, the unpacked validator checked `pb_varint_len` on x86-64 (38 instructions) and Wasm32 (39 instructions) with `PATH=/nonexistent`. |
| [Lean workflow](../lean/Verify.lean) | A clean `Verify.lean --external` build and all [standalone tests](../lean/Tests.lean) passed. The [kernel smoke suite](../lean/Refusal.lean) peaked at 2,993,876 KiB, below the 3,670,016 KiB limit. |
| [Lean audit](../lean/Audit.lean) | Stock Lean checked 3,257 audit roots and 469 refusal roots without `Classical.choice`, `WellFounded.fixF`, `sorryAx` or non-`Prop` `Acc.rec`. |
| Standalone Lean Check | `oath-replay` checked all **56** distinct `.okp` files from the archive with zero residual obligations. |
| Tile border | The [two checks](../.github/workflows/verify.yml) against a mathematical definition and a pinned Blood reference produced byte-identical edits. The offline Lean checker accepted both. |
| [Independent soundness proofs](../lean/External.lean) | `nanoda_bin` rechecked **3,726** theorem roots and their dependencies (**37,051** declarations). The only axioms used were `propext` and `Quot.sound`. |

The [inventory checker](../lean/Inventory.lean) compares selected
[theorem exports](../lean/External.lean) with
[`lean/theorems.tsv`](../lean/theorems.tsv). The compiler pins and
enum proofs changed 214 dependency digests. All 3,726 theorem names,
statement digests and axiom lists are unchanged.

The [enum tests](../lean/Checks/SafetyTests.lean) check the same two
division sites in `demo.active` with the old slot projection and the
new register projection. Multiple payload reads in one arm remain
outside this safety check. In particular, [`memory.select`](../lean/Checks/source/memory.blood)
returns `UNKNOWN` for safety. Its [source lowering test](../lean/Checks/SourceAggregate.lean)
compares the complete linked BIR with the live subject and checks all
three variants and the invalid-tag trap.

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

- **Optional WebAssembly checks.** With `OATH_WASM_TOOLS=1`, the
  [standalone suite](../lean/Tests.lean) passed. WABT and V8 checked
  [live Wasm Replay](../lean/Checks/WasmReplayTests.lean), including a
  relocated shift and the structural fallback for a signaling NaN.
- **Optional native LLVM checks.** With `OATH_X64_LLVM=1`, the
  [Lean scalar suite](../lean/Checks/X64LLVMExec.lean) passes on the
  saved ELF and stops at `refused release twice` on a fresh build.
  Blood 0.0.29 and 0.0.30 produced byte-identical shared libraries for
  [this package](../lean/Checks/x64llvm/). The trapping entry uses a
  runtime layout outside the [Lean checker's coverage](#release-contents-and-verification-boundaries).
  The run stops before the [dual-target checks](../lean/Checks/AcceptanceGates.lean).
  See [final-binary Replay](#final-binary-replay) for the corresponding
  proof boundaries and [benchmarks](BENCHMARKS.md#workspace-linking-refutation-and-translation)
  for earlier measurements.
- **Pinned sieve.** The native and WebAssembly project builds remove
  the two load checks and one addition check. `prime.so` and `prime.wasm`
  both returned 4 for 9 and 664,579 for 10,000,000. Both trapped at
  10,000,001 with trap code 5. After a trap, [discard the WebAssembly instance](https://github.com/anomalyco/blood/blob/v0.0.30/docs/guide/ffi.md#L63)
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
  also exercise `prove --opt` and its separate optimization report.

<a id="still-trusted"></a>

## What you trust

Read each result with its inputs. Ordinary source Replay stops at the
linked program. A successful [final-binary Replay](#final-binary-replay)
adds a checked translation for a specific file. Actual installation and
execution still depend on the caller and platform.

| Assumption | Exact definition or boundary | Independent check | Remaining exposure |
|---|---|---|---|
| Specification intent | The contract, pinned oath, reference, domain and required observations describe the intended behavior. | Review the [definitions and oath hash](OATHS.md#what-identifies-the-result); check the admission witness and test disputed points. | Agreement with a mistaken reference still permits its mistakes. An admission witness establishes a nonempty domain. |
| Language and machines | The formal [Blood fragment](../lean/Oath/Source.lean), [BIR v33 machine](../lean/Oath/BIR/Generic/Machine.lean), [Wasm semantics](../lean/Oath/Wasm/Step.lean) and [x86-64 ISA semantics](../lean/Oath/X64/Step.lean) specify the intended operations, traps and allowed choices. | Independent soundness proofs connect these definitions. Differential tests compare executions with Blood, engines and hardware. | Theorems about a definition cannot establish that the definition matches every external implementation or the ISA manual. |
| Proof kernels | Lean 4.37.1 checks the formalization; `nanoda` 0.4.31 rechecks the [selected exports](../lean/README.md#independent-kernel-check) with only `propext` and `Quot.sound` permitted. | The [acceptance comparison](../lean/README.md#acceptance-comparison) checks 45 statements with five independent checkers across six configurations. | Correct execution of checking binaries, toolchains and sandbox. The comparison covers only its listed statements. |
| Theorem selection and export | [`Audit.lean`](../lean/Audit.lean), [`Refusal.lean`](../lean/Refusal.lean) and [`External.lean`](../lean/External.lean) select roots. `leanexport` serializes their closures. | [`oath-inventory`](../lean/Inventory.lean) checks names, statements, dependencies and axioms against [`lean/theorems.tsv`](../lean/theorems.tsv). The comparator checks its own [list](../lean/comparator.json). | Review which properties were selected, their hypotheses, the inventory and the exporter. Unselected properties gain no guarantee. |
| Input capture and hashing | The consumer chooses the checkout, pin, entry, toolchain, files, digest algorithm and expected identities. | Compare actual files, recompute digests, reconstruct the source closure, check the exact delivered bytes and recheck before publication. | File access, input identification, hash implementation and collision resistance, honest approval of the pin, and no replacement after checking. |
| Blood driver and evaluator | [Selection](../oath/selection.blood), lowering, linking, contract matching, translation of obligations and `blood.eval` admissions and failures. | The independent Lean reference checker reconstructs supported BIR executions and pointwise failures. Final-binary Replay also checks supported source lowering and target translation. | Ordinary Replay relies on these Blood implementations. Ordinary `build` also relies on code generation and linking. Compiled checks depend on their compiler and runtime. |
| Graph reader | Bloath decodes the [statement](../declarative/statement.blood) and the [certificate](../declarative/payload.blood) against the consumer's selected job. | [Independent Lean reader](../lean/OathKernel/Native/Wire.lean) and [paired refusal tests](../lean/Checks/NativeWireTests.lean). | Correct framing, hashing and selection of the intended inputs. |
| Pure-Blood Proof Kernel | [`oath_kernel`](../kernel/core/) has 620 lines of code in seven locked production files for proof graphs, Compact Codecs C/D and structured zero-`.proof` cuts. The kernel has zero runtime capabilities. | Fresh checks from the fixed signature, independent Lean soundness proofs, parity checks in [`StructuredGates.lean`](../kernel/tests/StructuredGates.lean) and [`NativeWireTests.lean`](../lean/Checks/NativeWireTests.lean), and differential tests. | Correct implementation of decoding, arena operations, conversion and budgets. Implementation equivalence remains unproved. |
| Wasm32 caller | Supply [one bit pattern per parameter](../lean/Oath/Wasm/Replay/Source.lean), each in `0 .. 2^width - 1`. LLVM uses the declared Wasm word types; structural entries take `i64` words. For four-byte slices in the [release model](../lean/Oath/BIR/Generic/ReleaseDomain.lean), `n <= 536870911`, unsigned `base + 4*n < 2^32` and `n = 0 ∨ base != 0`. | Check argument widths, alignment, initialized readable ranges, lifetime, separation and the target layout. | For other layouts recompute stride, alignment, bounds and available address space. A valid integer extent alone gives no memory access rights. |
| Wasm32 installation | Fresh, private linear memory with room for data, live buffers and stack **before** entry preconditions run. Structural calls reserve `[0,16)` for the trap record. The LLVM profile assumes no writable reservation or trap channel. Never reuse an instance after a trap. | [Module and entry checks](../lean/Oath/Wasm/Replay/Validate.lean), WABT validation and execution tests. | The host supplies stack, memory and any contracted allocator or services. Allocation can fail. The engine, host runtime, OS and silicon must implement the model. |
| Linux x86-64 caller | System V AMD64 ABI, `x86-64-v3`, RNE (round to nearest, ties to even), MXCSR `DAZ=0`, `FTZ=0`, all exceptions masked. Start with `0x1f80`; [status bits 0 through 5](../lean/Oath/X64/Ymm.lean) are sticky and may be raised. | Check argument representations, ABI and controls. For four-byte slices require `n < 2^48`, no carry in unsigned `base + 4*n` and `n = 0 ∨ base != 0`. | Supply canonical live addresses, valid initialized ranges and the required separation. Recompute stride, alignment and bounds for other layouts. Do not rely on cleared status flags on return. |
| Linux x86-64 installation | Map the checked code and relocations, preserve executable text, provide disjoint thread-local storage (TLS) and aligned [writable stack pages](../lean/Oath/X64/LLVM/Loops/Validate.lean) **before** any precondition. Use the reported entry, including `blood_entry` for structural code. | [ELF and entry checks](../lean/Oath/X64/Replay/Validate.lean), live `dlopen` and execution tests. | Actual loader and symbol resolution, TLS, `blood_last_trap_code`, LLVM `_setjmp` handling, runtime and allocator contracts, OS kernel, memory mappings and silicon. |

## Reproduction

Start from a clean checkout with the [native prerequisites](../README.md#get-started),
Clang, LLD and `wasm-ld` on `PATH`. For an offline build put the
source archive for [the pinned revision](https://github.com/anomalyco/blood/archive/c28f09053cb2fdabfd3bd6ee6aa8222ad3614309.tar.gz)
at `build/blood-0.0.30.tar.gz`. The [bootstrap](../integration/build.blood)
checks its SHA-256:
`39f95ef60700209a4df1aeeafbdec9ff245df5aa92a552646ff920bee9222ed2`.
The [Linux x86-64 toolchain](https://github.com/anomalyco/blood/releases/download/v0.0.30/blood-0.0.30-linux-x86_64.tar.gz)
has SHA-256 `634709a5df3dcea0b6922ad6d48c426cfe92987f1457c4a13e678ab4915cf1ab`.
Use a new private Blood workspace cache outside the
checkout, with an absolute path and no `.` or `..` segments.

```sh
export BLOOD_JOBS=4 BLOOD_THREADS=4 BLOOD_NO_VERDICT_CACHE=1
unset BLOOD_DB BLOOD_STD_STORE BLOOD_OBJ_CACHE
BLOOD_CACHE_DIR=$(mktemp -d) || exit 1
export BLOOD_CACHE_DIR
blood run integration/verify.blood
```

For the independent archive comparison, repeat the setup in a second
clean checkout with a new cache. Run `blood run integration/build.blood -- --dist`
and compare the two `.tar.gz` files with `cmp`.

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
  archive="bloath-$version-blood-0.0.30-x86_64-unknown-linux-gnu.tar.gz"
  sha256sum -c "$archive.sha256"
  tar -xzf "$archive" bloath/proofs
  cd bloath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -u ../../integration/graphs.sha256 proofs/GRAPHS.sha256
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain) and GNU `time`,
run the [independent workflow](../.github/workflows/verify.yml):

```sh
(
  cd lean || exit 1
  export LEAN_NUM_THREADS=2
  export OATH_BLOOD="$(realpath ../build/bin/bloath)"
  lean --run Verify.lean --external ../build/bloath/proofs "$OATH_BLOOD"
)
```

The optional live target tests (`OATH_X64_LLVM=1` and `OATH_WASM_TOOLS=1`)
require Clang, LLD, `wasm-ld`, WABT and Node. For the [acceptance comparison](../lean/README.md#acceptance-comparison),
run `lean --run Verify.lean --comparator` separately in `lean/` with
the same environment and bubblewrap available. This starts a clean
build. To include the live target checks in the Blood integration suite,
run from the repository root after building `oath-replay`:

```sh
OATH_REPLAY="$PWD/lean/.lake/build/bin/oath-replay" \
  blood test integration --engine native --timeout 240 --all-errors --json
```

For a baseline and optimized binary, use
the [comparison commands](BENCHMARKS.md#proof-directed-optimization) with a new
output directory. The [offline guide](OFFLINE.md) reproduces the linked
results from the archive. The 2027.1.0 distribution includes 35 examples.
Each has a statement and both certificate formats. The nine linked
examples also have a BIR file.

| List under `proofs/` | Contents | Files |
|---|---|---:|
| [SHA256SUMS](../integration/proofs.sha256) | 19 mathematical examples | 57 |
| [GRAPHS.sha256](../integration/graphs.sha256) | 7 mathematical graphs | 21 |
| `LINKED.sha256` | 9 linked examples with BIR | 36 |

### Build history and Replay

The default Linux archive is
`bloath-2027.1.0-blood-0.0.30-x86_64-unknown-linux-gnu.tar.gz`, which ships
pure-Blood `bin/bloath` and `bin/bloath-e2ev` with no Lean dependency.
The optional Lean reference checker ships separately as
`bloath-lean-2027.1.0-blood-0.0.30-x86_64-unknown-linux-gnu.tar.gz`.
Verify each `.sha256` file before extraction. To package `bloath-lean` from
a source checkout with the pinned Lean toolchain:

```sh
(cd lean && LEAN_NUM_THREADS=2 lake build oath-replay)
blood run integration/build.blood -- --dist-lean
```

Set `OATH_REPLAY` to the extracted `bin/oath-replay` path to cross-check
`bloath prove|replay|build --require-translation` against the Lean reference
checker instead of sibling `bloath-e2ev`. To identify a specific build,
compare the archive and executable digests and the `compiler_image` and
`std_store` fields in its JSON reports.

The mathematical checksums are fixed in the repository. The build
generates the linked checksums from the selected compiler image and
standard library. For a worked example, see the
[first-true scan](BRIDGE.md#one-bounded-loop).

Keep the [executable and sealed standard library](../oath/compiler.blood#L68-L109)
together. The verifier [checks the project's toolchain pin](../oath/selection.blood)
before proof reuse. Blood's workspace database under `BLOOD_CACHE_DIR`
is separate from this store and from the Bloath evidence cache
selected with `--cache`.

A cache hit reuses the candidate proof
or point. The consumer reconstructs the obligations and checks the
result again. `--budget 0` disables proof search and retains checking.
An explicit `--expect-oath` must agree with the selected lock entry.

The Proof Kernel and [checking limits](../kernel/RULES.md)
are unchanged: 32,768 table nodes and 2,000,000 ticks per module,
16,000,000 ticks per graph.

## Roadmap

- Algebraic data types, byte views, `char` and three outcomes
  for `fails` (return, failure or trap). Extend typed `pin` and equivalence
  to multiple arguments and compound signatures, and automate path-sensitive
  guard and control-flow proofs.
- Full signed arithmetic, IEEE-754 floats, SIMD, exclusive `mut`
  borrowing, checked callee summaries and automatic equivalence tactics
  that require no `.proof` file.
- Contract summaries for `std`, collection contracts, concrete
  generics and closures.
- First-order algebraic effects (`needs`/`provide`) and scoped
  `CONDITIONAL` verification at FFI and OS boundaries.
