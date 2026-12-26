# Blood Oath 0.7.0: verification report

The results, archive identities and comparison with 0.5.0 below describe
the 0.6.0 baseline. Regenerate linked certificates and caches for 0.7.0.

The [worked example](OPTIMIZATION.md) starts with trial division in Blood.
After reviewing and pinning it, we replaced it with a packed sieve. The
proof covers all 10,000,001 permitted inputs. It also justifies removing
the bounds check on the outer loop's read. That change reduced median
runtime on Linux and WebAssembly in both [local runs](BENCHMARKS.md#runtime-of-the-exported-functions).
Removing the inner loop's check instead made the native sieve **slower**.

Blood Oath targets [Blood 0.0.24](https://github.com/anomalyco/blood/tree/v0.0.24),
revision `41b020de0f8213cccfbd1d538d937ca0eb4b9c1a`. The compiled Blood
intermediate representation is [BIR v31](https://github.com/anomalyco/blood/blob/v0.0.24/compiler/bir/bir.blood#L1-L4).
The verification model remains `oath-bir-v4`.

**On upgrade, regenerate linked certificates, counterexamples and evidence
caches.** The [build identities](BENCHMARKS.md#build-identities) changed.
The [existing Oath hashes and mathematical proof pins](#build-history-and-replay)
carry over from 0.5.0.

## What changed since 0.5.0

- **[Discovery](SUPPORT.md#discover-functions-with-oath).** `prove PATH`
  checks the functions marked `@oath` and finds sibling `.proof` files.
  Simple contracts can use automatic proofs. For a direct comparison
  or optimization, omitting the function name requires exactly one
  marked candidate. `--proof` selects an explicit attachment.
- **[Direct Blood-Reference Oaths](OATHS.md#direct-blood-reference-oaths).**
  `pin` computes an Oath hash from the model, interface, inclusive input
  interval and linked reference BIR. It runs the reference on an
  admission witness. Keep the approved hash separately and supply it
  with `--expect-oath`. `prove`, `equiv` and source Replay check both
  programs over the entire interval. This route needs only the Blood
  reference to specify the behavior.
- **[Proof-directed optimization](OPTIMIZATION.md#6-check-the-proof-and-inspect-the-sites).**
  `--explain-opt` lists checks at their source expressions. `--opt-site`
  selects one change to the compiled program (O1). For a marked export,
  `--opt-out` can also build a pair of linked libraries (O2). The
  [version 1 JSON report](../oath/opt_report.blood) separates the
  original verdict, edit, release checks and published files.

**The exit code describes the proof.** A successful proof and a refused
optimization still give `PROVED` and exit 0. [CI requiring a changed
executable](OPTIMIZATION.md#require-an-optimized-build-in-ci) must check
`optimization.stage == "complete"` and `optimization.applied == true`
in the current `--json` report and verify the file digest.

## Proved

These are guarantees about the linked programs in the supported BIR
model. A proof of agreement with another program inherits the behavior
of the chosen reference. A mathematical Oath can specify the result
independently of either implementation.

| Program | Guarantee or confirmed violation |
|---|---|
| [`prime_count_efficient`](../release-examples/prime/prime_count_efficient.blood) | Both programs terminate normally and return the same `i64` for every `u32` from 0 through 10,000,000. [`prime_count_reference`](../release-examples/prime_count_reference.blood) tests divisors through the square root. Both the original and the edited export reject every larger word at entry. |
| [`trial` and `packed`](PRIMES.md#pin-trial-division) | The signed examples agree on the same interval. [Separate mathematical proofs](PRIMES.md#check-the-full-domain-substitution) establish the inclusive prime count and the ordered substitution. |
| [Wrong mask](OPTIMIZATION.md#faulty-bitmask) | `REFUTED` at 9. The write marks the already counted 3 and misses 9. Expected **4**, observed **5**. Every access in this run stays in bounds. |
| [Byte sieve](PRIMES.md#the-wrong-stride) | Counts primes through 1,000,000 under a separate, restricted Oath. The wrong stride skips 6: expected **3**, observed **4**. |
| [Exported binary search](SLICES.md#prove-safety-for-every-represented-length) | Normal termination for every represented slice and key. Changing the check on `xs[mid]` preserves the returned value, even on unordered inputs and for lengths above `u32.MAX`. |
| [Lower and upper bounds](SLICES.md#separate-safety-from-sortedness) | For lengths through `u32.MAX`, the result is in `0..xs.len`. On sorted inputs it counts the elements `< key` or `≤ key`. [Replacing the midpoint helper](SLICES.md#substitute-a-helper) preserves each result on the whole safety domain. |
| [Tile border](OATHS.md#direct-blood-reference-oaths) | `(n+2)² − n²` and `4*(n+1)` agree on `0..1,000,000`. The mathematical Oath and Blood reference justify the same subtraction edit. |

The [tile example](../release-examples/border/) was written after the
verifier. Both proofs use ordinary imports and attachments. Neither
required a new verifier rule or a program-specific Lean interpretation.
A wrong border calculation gave `REFUTED` at 5: expected 24, observed 11.
See the [source sizes, sites and checking costs](BENCHMARKS.md#single-site-edits-o1)
for the border, search, trial division, packed sieve and sum of squares.

### What accepts a proof

The consumer selects the source, contract or pinned Oath and reconstructs
the obligations. Tactics, proof files and caches can supply proof terms.
Every positive path runs a fresh [Proof Kernel](../kernel/core/) check
from the [fixed signature](../kernel/core/signature.blood), with no initial
globals or user axioms. For `PROVED` on a Blood program, Blood's evaluator
must also confirm a normal return on a permitted input, the admission witness.

| Route | What the consumer checks |
|---|---|
| [Inline contract](BRIDGE.md) | Link the function, match the ordered clauses to the compiled branches, compare the complete reconstructed statements and check every definition and proof. |
| [Oath manifest](OATHS.md#review-the-oath) | Check the approved hash, definitions, implementation and admission. For [read-only inputs](SLICES.md), distinguish unconditional safety from the condition for an exact result. Reconstruct the actual linked helper when reusing its proof. |
| [Substitution with Oath manifests](OATHS.md#check-a-substitution) | Check both roots and the equality theorem in one ordered graph under the same Oath hash. Confirm both admissions. |
| [Blood reference](../oath/reference_replay.blood) | Match the word types and the written interval to the entry branches. Require a finite normal run on each side with a common return value for every permitted input. Evaluate both at admission. |
| [Standalone Check](PROOFS.md) | Check the mathematical statements and certificate in an ordered module or graph. Source Replay additionally establishes the binding to the linked program. |

To confirm a counterexample, `blood.eval` must reproduce the violation.
A [direct counterexample](../oath/reference_replay.blood) also requires a
proof of normal termination of the reference on **its entire interval**.
The reference supplies the expected result at the proposed input.
A trapping or nonterminating reference, a pin mismatch, an empty domain,
a hole or a proof that assumes a narrower domain gives `UNKNOWN`.

### From proof to executable

1. **Check the edit.** [O1](../oath/opt_wire.blood) reconstructs the
   exact bytes of one instruction change and compares the entire
   decoded program. A load can have two fields describing the same
   access. Both must change together. The proof covers every reachable
   visit to the instruction on the proved domain.
2. **Check the original export.** [O2](../oath/opt_release.blood) closes
   a single-export library and runs stock `blood.prove.verify_direct_unit`
   on the unedited unit, including its ownership, structure and original
   proof annotations. It matches that unit to the release link and
   the verified program, including the target, symbol and interface.
3. **Check every caller.** O2 reconstructs coverage, reruns the kernel
   and admission checks and validates the edit again at the release
   offsets. An unsigned scalar reference must cover the entire word
   or the implementation must enforce the same entry interval.
   The search export uses a separate proof for every represented input.
4. **Build both versions.** Stock verification of the candidate must
   identify precisely the new proof annotation by kind, block,
   instruction and origin. The [emitter](../oath/opt_emit.blood) uses
   `compiler.emit_fn_unit_in_shard` for both definitions, checks the
   original placement in the stock LLVM shards, replaces one definition
   and links fresh objects. Publication requires a new output directory.

Dropping `requires` from the sieve preserves the proof on the pinned
interval. It leaves larger inputs uncovered. O1 still succeeds and
O2 stops at `coverage` on both targets. The length-limited lower-bound
proof likewise cannot authorize the unrestricted search export.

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
  For supported mathematical Oaths, the checker follows the selected
  definitions through their types and bodies. Every dependency used
  to determine a public result must be transparent. For a Blood
  reference it reconstructs the two executions directly. Independent
  termination witnesses allow the algorithms to take different numbers
  of steps. A validated disagreement excludes every accepted agreement
  proof for those programs and that Oath.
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
| Second edit, one projection only or malformed framing | Reconstruct all required byte spans and require exact equality everywhere else. |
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
independent BIR execution theorems. See [kernel costs and limits](BENCHMARKS.md#kernel-replay).

## Tested

These are **local** results from clean Linux x86-64 builds with Blood
0.0.23, LLVM 21.1.8 and Lean 4.37.1. [Measurements](BENCHMARKS.md)
include standalone Check alongside full source Replay, work by module
and declaration, and the identities of the archives and executables.

| Check | Result |
|---|---|
| [Blood workflow](../integration/verify.blood) | Requires zero lint findings, **111 VM** and **343 native** tests, with no cached, skipped, refused or omitted tests. All 56 proof benchmark and 56 replay samples must pass the work and size checks. |
| [Standalone Check](../lean/Verify.lean) | The independent Lean reference checker accepted 24 modules and 35 graphs, refused each at zero fuel and rejected requests above the limits. The Blood and Lean CLIs agreed on **1,975 pairs**, including mutations with recomputed checksums. |
| [Independent BIR checks](BRIDGE.md#independent-scalar-validation) | 38 files, 27 distinct envelopes. These include seven reference/candidate pairs and seven refuted cases. The [offline run](OFFLINE.md#independent-checks) without Blood checked 1,940 pairs and the same packaged inputs. |
| [Lean audit](../lean/Audit.lean) | 9,026 declarations. Nine small checker reductions share an allowance of 4,608 ticks. The [refusal suite](../lean/Refusal.lean) uses 505 of 512 steps and 7,720 of 8,192 literal bytes. |
| [External checker](../lean/README.md#independent-kernel-check) | `nanoda` checked 341 theorem roots and 8,956 declarations by default, **428 roots and 10,165 declarations** with `--full-artifacts`. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. Withholding `Classical.choice` produced the required rejection. |
| [Full kernel run](BENCHMARKS.md#kernel-replay) | 1,981.57 seconds. All 20 metered units stayed below 3.5 GiB each. `CallContract` peaked at 3,542,132 KiB, leaving 127,884 KiB. |

### Executable checks

The [comparison harness](../release-examples/compare.mjs) built each
baseline independently with stock Blood `--opt 3`. All six matched the
corresponding unedited libraries byte for byte. The independent Lean
reference checker accepted both BIR pairs for each build and refused
each unchanged release link offered as the candidate.

- **Search, `0.3.6`.** Both targets passed 40,400 cases, including empty,
  unordered and duplicate-filled slices. Each call preserved the input.
- **`prime_count_efficient`, `0.8.13` and `0.15.17`.** For each edit and target,
  280 calls matched an independent byte sieve, including 664,579 at
  10,000,000. Calls with 10,000,001, 2³¹ and 2³²−1 preserved the entry
  failure. Native runs reported trap code 5 and identical caller blame.
  Fresh WebAssembly instances recorded `[5, 0, 542027868, 0, 0, 0]`.
- **Two-sided entry checks.** A separate local experiment used
  `requires 1 <= n && n <= 9` on both functions for each unsigned width.
  The checked remainder in `7 % (n.to_i64() + 1 - n.to_i64())` qualified
  for O1. Blood and Lean accepted all eight release pairs. Each build
  produced identical binaries (`applied: false`). On both targets all
  nine permitted inputs returned zero. Zero, 10, the word with just the
  high bit set and the maximum word all gave the same entry failure
  before and after the edit.
- **[Disassembly](BENCHMARKS.md#linked-libraries-o2).** The selected
  check disappeared in optimized LLVM IR and in the native or WebAssembly
  instructions. The other sieve read stayed checked. Editing the addition
  at `0.6.2` in `binary_search` produced identical WebAssembly bytes
  and `applied: false`. The CLI
  reports `backend_check_survives: "unknown"`; measuring the generated
  code is a separate step.

## Still trusted

1. **The specification.** Review the contract, Blood reference or
   mathematical definitions, the input domain and their interpretation.
   A hash identifies the reviewed inputs. It cannot establish intent.
2. **The Blood implementation.** The [Proof Kernel](../kernel/core/)
   contains 704 lines of code in seven production files, excluding blanks
   and full-line comments. Its [package](../kernel/package.blood) has no
   dependencies or capabilities. The verifier also relies on decoding,
   source lowering and linking, clause matching, BIR translation,
   `blood.eval` and the implementation of the optimization checks.
   The differential tests leave implementation equivalence unproved.
3. **Independent checks.** The BIR theorems use an independent decoder and
   the formal v31 semantics. They rely on the interpretation of that
   machine, identification of the inputs, reification, export and the
   checking kernels. Compiled checks also rely on Lean's compiler and runtime.
4. **Executables.** Definition placement, LLVM and WebAssembly code
   generation, linking, the runtime and hardware lie outside the proofs.
   Callers must supply valid representations and sufficient memory and
   stack. See the [design boundary](../DESIGN.md#trust-boundaries).

## Reproduction

Start from a clean checkout with the [native prerequisites](../README.md#get-started),
Clang, LLD and `wasm-ld` on `PATH`. For an offline build put the pinned
source archive at `build/blood-0.0.24.tar.gz`. The [bootstrap](../integration/build.blood)
checks its SHA-256. Use a new private Blood workspace cache outside the
checkout, with an absolute path and no `.` or `..` segments.

```sh
export BLOOD_JOBS=8 BLOOD_THREADS=8 BLOOD_NO_VERDICT_CACHE=1
unset BLOOD_DB BLOOD_STD_STORE
export BLOOD_CACHE_DIR="$(mktemp -d /var/tmp/blood-cache.XXXXXXXX)"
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
  archive="blood-oath-$version-blood-0.0.24-x86_64-unknown-linux-gnu.tar.gz"
  sha256sum -c "$archive.sha256"
  tar -xzf "$archive" blood-oath/proofs
  cd blood-oath
  diff -u ../../integration/proofs.sha256 proofs/SHA256SUMS
  diff -u ../../integration/graphs.sha256 proofs/GRAPHS.sha256
  diff -r ../bin/proofs proofs
  sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
)
```

With the [pinned Lean toolchain](../lean/lean-toolchain), GNU `time`
and Node.js, run the [independent workflow](../.github/workflows/lean.yml)
and compare the actual libraries in a fresh directory:

```sh
(
  cd lean &&
  lean --run Verify.lean --external ../build/blood-oath/proofs ../build/bin/blood-oath
)
node release-examples/compare.mjs build/comparison
```

For [individual program proofs](#proofs-for-individual-programs), add
`--full-artifacts` after `--external`. For timings and disassembly, use
the [measurement commands](BENCHMARKS.md#linked-libraries-o2) with a new
output directory. The [offline guide](OFFLINE.md) reproduces the linked
results from the archive. Its three checksum lists cover 163 files
without overlap:

| List under `proofs/` | Contents | Files | Bytes |
|---|---|---:|---:|
| [SHA256SUMS](../integration/proofs.sha256) | 18 mathematical module pairs | 36 | 761,728 |
| [GRAPHS.sha256](../integration/graphs.sha256) | 10 mathematical graph pairs | 20 | 688,345 |
| `LINKED.sha256` | 6 contract pairs, 25 graph pairs, 3 OCV2 and 4 OCV3 counterexamples, 38 BIR files | 107 | 3,542,158 |

### Build history and Replay

Keep the [executable and sealed standard library](../oath/compiler.blood#L59-L74)
together. The verifier [checks the project's toolchain pin](../oath/selection.blood#L123-L136)
before proof reuse. Blood's workspace database under `BLOOD_CACHE_DIR`
is separate from this store and from the Blood Oath evidence cache
selected with `--cache`.

- **Current image.** All 38 source Replay reports matched the packaged
  JSON byte for byte: 31 `PROVED` and seven `REFUTED`. Using `--cache`
  with `--budget 0` reproduced all 38. Damaging each cached certificate
  or counterexample in turn gave `UNKNOWN`. Restoring it restored the
  original result. Zero budget disables proof search; checking still runs.
- **0.5.0 and 0.6.0.** All 29 shared results retained their verdicts,
  admission witnesses where applicable and six distinct Oath hashes.
  All 22 shared BIR files and both mathematical checksum lists were
  byte-identical. Each verifier refused all 29 linked results from the
  other build, both as explicit inputs and under its own cache keys.
  Restoring matching files restored all 29 results on each side.
  Each linked subject includes the compiler image and sealed library.
  On 0.6.0 the [legacy flags](OATHS.md#compatibility) reproduced the
  same 29 JSON reports as the current spellings.

The [compiler patch](../integration/blood-0.0.24.patch) remains 49 lines.
The Proof Kernel and [checking limits](../kernel/RULES.md#checked-imports)
are unchanged: 32,768 table nodes and 2,000,000 ticks per module,
16,000,000 ticks per graph.

## Roadmap

**0.7.0: CLI, whole-function optimization and developer experience.**
Automatically remove proven-redundant checks across ordinary Blood
builds. Separate the actions into composable verbs with clean defaults
and versioned JSON schemas. A refused optimization or build request
will exit non-zero.

**Toward 1.0:**

- **0.8.0:** Algebraic data types, byte views, `char` and three outcomes
  for `fails`: return, failure or trap.
- **0.9.0:** Full signed arithmetic and exclusive `mut` borrowing.
- **0.10.0:** Collection contracts and concrete generics.
- **0.11.0:** First-order algebraic effects.
