# Pinned oaths and proof-directed optimization in Bloath 0.9.0

Start with trial division, replace it with a bit-packed sieve, then
remove both read bounds checks and a checked addition. The promise stays the same:
for every `n` from 0 through 10,000,000, both functions must finish
normally and return the same count.

| Who | Work |
|---|---|
| Human reviewer | Review the simple Blood reference and its domain. Protect the resulting [`oath.lock`](OATHS.md#direct-blood-reference-oaths) in version control or CI. |
| Coding agent or human | Write the optimized Blood package and its `.proof` files. Run the verifier while developing the proofs. |
| `bloath` | Reconstruct the obligations, check the proof terms in the Blood Proof Kernel, validate all selected edits together and build the requested library. |

This example checks the edits to compiled Blood IR (BIR). To require
independent Replay of the final `.wasm` or `.so` bytes for a supported
single export, see [Require a checked translation](#require-a-checked-translation).
That workflow has a narrower input format than the sieve project.

The [built-in prover](SUPPORT.md#discover-functions-with-oath) handles
specific patterns directly from `@oath`, including the straight-line
[`midpoint_u32`](../examples/midpoint.blood) contract and the
[first-true scan](../examples/first.blood) over eight Booleans.
Loops with input-dependent bounds and rewrites like this sieve use
proofs written by a person or coding agent in
[Bloath's proof language](PROOFS.md). All proof sources are untrusted.

Put `bloath` on `PATH` using the [build or archive](../README.md#get-started).
Run the commands below from [`release-examples/`](../release-examples/).
The distribution includes the finished files. To follow along by writing
them, create `prime/` before pinning. Include the [reference proof and its
imports](#faulty-bitmask) at pin time to reproduce the counterexample.
Use a fresh copy of the pinned project for each failure case.

## 1. Write the slow reference

Create [`prime_count_reference.blood`](../release-examples/prime_count_reference.blood):

```blood
namespace direct

@oath
pub fn prime_count_reference(n: u32) -> i64 requires n <= 10_000_000 {
    let count = 0i64
    let t = 2i64
    while t <= n.to_i64() {
        let d = 2i64
        while d * d <= t && t % d != 0 { d += 1 }
        if d * d > t { count += 1 }
        t += 1
    }
    count
}
```

For each `t` starting at 2, try divisors through its square root. If
`d * d > t`, the search exhausted the possible small divisors and `t`
is prime. The order of the tests includes perfect squares.

`@oath` marks the verification target. Bloath discovers the marker
and supplies the function to Blood's front end. `requires` is Blood's
native entry contract. The unsigned argument supplies the lower bound,
and `n <= 10_000_000` supplies the upper bound. Blood checks the
precondition at runtime. Bloath reads the written bounds and checks
that the compiled entry enforces them.

## 2. Review and pin the oath

After reviewing the program and the interval, run:

```sh
bloath pin prime_count_reference.blood \
  --as example.prime_count_efficient --project prime
```

`pin` compiles the reference to Blood's intermediate representation
(BIR), runs it on an **admission witness** (here `0 → 0`) and writes
`prime/oath.lock`. The entry associates the new name with the original
source, signature, admission witness, oath hash and available reference proof files.
The [oath hash](../oath/reference_domain.blood) covers the model, argument
and result types, inclusive interval and exact linked reference BIR.

Review the lock once and protect changes to it separately from changes
to the implementation. Its checksum detects damage. A person able to
replace the entire file can also replace the promise. In CI, use a trusted
copy of the lock or require an independently approved `--expect-oath HASH`.
Only `pin` updates the entry. `--hash-only` prints the hash without writing.
`prove` establishes termination and agreement on the entire domain.

## 3. Write the optimized Blood package

In [`prime/package.blood`](../release-examples/prime/package.blood),
declare the package and the symbol callers will use:

```blood
Package {
    name: "example"
    toolchain: "0.0.29"
    ffi: Ffi { symbols: ["prime_count_efficient"] }
}
```

Write [`prime/prime_count_efficient.blood`](../release-examples/prime/prime_count_efficient.blood):

```blood
namespace example

@oath
@export("prime_count_efficient")
pub fn prime_count_efficient(n: u32) -> i64 requires n <= 10_000_000 {
    if n < 2 { return 0 }
    let a = [0u8; 625000]
    let count = 1i64
    let p = 3i64
    while p <= n.to_i64() {
        if (a[p.to_u64() / 16] & (1u8 << ((p.to_u64() / 2) % 8).to_u8())) == 0 {
            count += 1
            let m = p * p
            while m <= n.to_i64() {
                a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << ((m.to_u64() / 2) % 8).to_u8())
                m += 2 * p
            }
        }
        p += 2
    }
    count
}
```

Count 2 separately, then store one bit per odd number. Each byte covers
sixteen consecutive integers. For odd `t`, byte `t / 16` and bit
`(t / 2) % 8` [identify exactly one number](PRIMES.md#what-each-bit-means).
The last possible odd input, 9,999,999, uses byte 624,999 and bit 7.
When the outer loop finds an unmarked `p`, the inner loop crosses out
`p * p`, `p * p + 2 * p` and the remaining odd multiples through `n`.

The `@export` name matches the package's FFI declaration. Keeping the
same `requires` on the exported entry also fixes what happens when a
caller passes a larger `u32`.

## 4. Generate the proof obligations

```sh
bloath goals prime
```

Bloath links both functions, translates their control flow into
dependent type theory and prints an `import loops` template of the form
`theorem entry(...) -> ... { ? }`. The `?` marks the term to supply.
The [generated goal](../oath/reference_graph.blood) requires **both**
computations to terminate normally and return equal `i64` values on
every permitted input. Each computation can take its own number of loop
iterations. The goal includes the entry checks, intermediate arithmetic,
array initialization, reads, writes and shift counts.

For a named entry, `bloath prove prime example.prime_count_efficient
--dump-obligations` also prints this template. Plain `bloath prove PATH`
checks pinned and marked functions as a batch. A printed template describes
the proof required. It gives no verdict on the replacement.

## 5. Write the sibling proofs

Use the printed goal to write
[`prime/prime_count_efficient.proof`](../release-examples/prime/prime_count_efficient.proof).
The [short attachment](PROOFS.md#short-attachments) takes its type
directly from that goal:

```text
import loops
import bounded

attach entry := fn(n,h) =>
    let hi = both_right(le(0,n),le(n,10000000),h);
    let fit: Holds(le(n,capacity(32))) =
        le_trans(n,10000000,capacity(32),hi,bound_fits(32,10000000,num_bound(10000000,32)));
    rw(fit,hi,same_refl(625000),bounded_agreement(n,hi))
```

`h` carries the two interval bounds. `hi` extracts the upper bound;
`fit` proves that the input fits `u32`. The last line handles the entry
tests and the initializer length, then uses `bounded_agreement` for the
two loop bodies.

`loops` comes from the [bundled proof library](../math/loops.proof)
and imports the [machine definitions](../math/machine.proof). The
remaining imports are regular sibling files. The person or agent writing
the proof can reuse the checked library sources and provide the
algorithm-specific arguments. To reproduce the example, use the following
files from [`prime/`](../release-examples/prime/) beside the attachment:

| Files in `prime/` | What they establish |
|---|---|
| [`primes.proof`](../release-examples/prime/primes.proof), [`words.proof`](../release-examples/prime/words.proof) | Reusable definitions and lemmas about factors and individual bits. The build compares these copies with `math/`. |
| [`bounds.proof`](../release-examples/prime/bounds.proof), [`counting.proof`](../release-examples/prime/counting.proof) | Loop bounds and the count through the previous candidate. |
| [`divisors.proof`](../release-examples/prime/divisors.proof), [`candidates.proof`](../release-examples/prime/candidates.proof) | Trial division terminates and counts precisely the primes. |
| [`odds.proof`](../release-examples/prime/odds.proof), [`odd_count.proof`](../release-examples/prime/odd_count.proof), [`coordinates.proof`](../release-examples/prime/coordinates.proof) | Odd indices, increments and the byte and bit bounds. |
| [`marks.proof`](../release-examples/prime/marks.proof), [`crossing.proof`](../release-examples/prime/crossing.proof), [`packed_bits.proof`](../release-examples/prime/packed_bits.proof), [`packed_rows.proof`](../release-examples/prime/packed_rows.proof) | Which composites have been marked and why a write preserves every other bit. |
| [`strike.proof`](../release-examples/prime/strike.proof), [`odd_loop.proof`](../release-examples/prime/odd_loop.proof) | Safe reads and writes at every visit, progress and the final count. |
| [`agreement.proof`](../release-examples/prime/agreement.proof), [`bounded.proof`](../release-examples/prime/bounded.proof) | Connect the bit operations to the compiled loops and show both return the same count. |

The attachment and its siblings total 18 `.proof` files and 1,317
lines of code, counting reused sources, comments and blank lines. The smaller
[tile border example](OATHS.md#direct-blood-reference-oaths) has five
proof files and 69 lines of code by the same count. To inspect the work
per declaration, use [`--costs`](PROOFS.md#inspect-proof-costs).

Run these commands as you develop the proof:

```sh
bloath prove prime
bloath check prime
```

Discovery first tries `prime/example.prime_count_efficient.proof`, then
`prime/prime_count_efficient.proof`. Here the function and source file
share the same base name. `--proof FILE.proof` selects a
specific attachment and bypasses cache reads. The elaborator turns the
source into proof terms. The [Proof Kernel](../kernel/core/) checks the
entire graph from the fixed signature, including imported lemmas.

## 6. Check the proof and inspect the sites

```sh
bloath prove prime --explain-opt
```

Bloath recompiles the snapshot and compares its signature and oath hash with the lock.
It checks the proof against both linked programs and uses `blood.eval`
to confirm normal, equal returns on the admission witness, `n = 0`.
Here are the relevant lines:

```text
PROVED  example.prime_count_efficient
  proof       both return normally and agree on 0..10000000; admission at [0]
  O1          available checks (select with --opt)
  scope       u32 0..10000000 inclusive; same normal result, equal to direct.prime_count_reference
  outside     same entry requires violation
  0.8.13  LoadPlace.Checked -> LoadPlace.Proved: index < length (a[p.to_u64() / 16])
  0.11.2  IntAddChecked -> IntAddNoWrap: sum fits (count += 1)
  0.15.17  LoadPlace.Checked -> LoadPlace.Proved: index < length (a[m.to_u64() / 16])
  inferred    14 by Blood (see --json for all sites)
```

The coordinates are zero-based `definition.block.instruction`.
`0.8.13` reads the outer candidate, `0.11.2` increments the count and
`0.15.17` reads the byte in the inner loop before setting a bit. The
load stays reachable. Its out-of-bounds failure is ruled out on every
visit, including later iterations. The store has its own proof.

`--explain-opt` lists proposals. Each `--opt` selects a distinct
site in the batch and includes the inventory. Coordinates belong to
the current linked program; inspect them again after editing the source.

## 7. Emit the library

Install Clang and LLD for Linux x86-64, plus `wasm-ld` for WebAssembly.
The [measurements](BENCHMARKS.md#proof-directed-optimization) use LLVM 21.
From `release-examples/`, build the package with all three eligible edits:

```sh
bloath build prime --release --explain -o prime.so
bloath build prime --target wasm32-unknown-unknown --release -o prime.wasm
```

`prime/package.blood` declares FFI symbols and has no `entry`, so `build`
selects `--cdylib` automatically. An explicit `--cdylib` or `--emit` takes
precedence. Relative outputs go in the directory where you run the command.
If a WebAssembly call traps, [discard the instance](https://github.com/anomalyco/blood/blob/v0.0.29/docs/guide/ffi.md#L63)
and create a fresh one before calling the export again.

The [project verifier](../oath/build_check.blood) finds the locked entry
in the actual target closure. It rechecks the proof and entry guard,
recovers each proposed change on the original program, then validates
the entire edited BIR. The [emitter](../oath/build_emit.blood) matches
the original LLVM definition and any inlining copies before replacing
them. With ThinLTO, Blood 0.0.29 emits only the owning definition, so
`0 attached copies updated` is expected. The build rechecks its inputs
before publishing the new library.
An invalid lock, a refused mandatory proof or a failed build leaves an
existing output intact.

### Which functions can the build change?

`build` starts at every function pinned in `oath.lock` and every `@oath`
function reachable in the selected build. It follows calls from those
entries through every level of helpers. Callers and siblings outside
that set receive stock Blood compilation. Bloath skips safety analysis
and BIR and LLVM edits for them, and `--explain` omits them.

Each entry requires a complete proof. An unmarked, unpinned helper can
keep unproved checks. To remove a check from a shared helper, the builder
must prove it safe independently of any one caller. A partial edit appears
as `SAFETY` in `--explain` and does not count as a verified function.

In the [mixed program test](../integration/workflow_tests.blood), the
marked `mix.fill` loses three checks. The same loop in the unrelated
`mix.run` keeps all its checks. The marked `mix.root` calls `mix.helper`,
which calls `mix.leaf`. One addition in `mix.leaf` loses its overflow
check; `base + extra` keeps its check. Marking `mix.run` leaves an open
index and an unmodeled call, so the build exits 2 with `UNKNOWN` and
preserves the previous binary.

### Compare the whole build

Use `--compare` in place of `-o` to build both versions in one invocation.
Choose a new directory for each target:

```sh
bloath build prime --release --compare dist-native
bloath build prime --target wasm32-unknown-unknown --release --compare dist-wasm
```

`dist-native/` contains `baseline.so` and `optimized.so`. `dist-wasm/`
contains `baseline.wasm` and `optimized.wasm`. The baseline keeps the
original LLVM definitions. The optimized build applies every validated
edit, using the same linked program, compiler and flags. The two binaries
can be identical. Add `--explain` to see which checks changed. A failed
proof or link publishes neither binary, and a repeat leaves the existing
directory intact.

### Compare one edit at a time

The following lower-level commands emit matched libraries for measuring
the outer-loop bounds check in isolation. Choose a new directory for
each build. Both link at `-O3`:

```sh
bloath prove prime --opt 0.8.13 --opt-out outer-native

bloath prove prime --opt 0.8.13 \
  --target wasm32-unknown-unknown --opt-out outer-wasm
```

The selected `@export` supplies `prime_count_efficient`. The package defaults
to `prime` and the target to `x86_64-unknown-linux-gnu`. You can give
`--release PATH`, `--symbol EXPORT` and `--target TRIPLE` explicitly.
For an unexported entry, `--opt-out` writes just the first pair unless
you supply a separate export package with `--release`.

| Files | Contents |
|---|---|
| `original.bir`, `candidate.bir` | Verification inputs before and after the single edit (O1). |
| `release.bir`, `optimized.bir` | Matching target-specific library links for the build (O2). |
| `baseline.ll`, `optimized.ll` | LLVM IR for the shard containing the selected function, before Clang optimization. |
| `baseline.so`, `optimized.so` or `baseline.wasm`, `optimized.wasm` | Linked libraries with the original and edited code. |

**O1 checks a batch.** Repeat `--opt` with distinct coordinates to
select several checks in the same original program. The example above
selects one. `--opt` selects a site on `prove` or `replay`, and on `build`,
`--opt` still selects a compiler optimization level. Starting with a proved
program, the
[validator](../oath/opt_wire.blood) reconstructs every literal edit and
compares the complete decoded program too. For this load, the ownership
record and the bounds field encode the same access. Both must change
together. `--candidate FILE.bir` asks the validator to check supplied
bytes against the same reconstruction. Omitting `--opt-out` stops after
the check.

**O2 checks the export and builds it.** The
[release path](../oath/opt_release.blood) first asks Blood's stock
`verify_direct_unit` to verify the **unedited** unit, including its
structure, ownership and existing proof annotations. It checks the
unit against the linked program, reconstructs the reference, coverage
and proof, reruns `oath_kernel` and admission, and validates the edit
again at the target's offsets. Blood's stock verifier checks annotations
using its own inference rules. It must accept the original and refuse
the candidate at precisely the new annotation. Bloath checks the
kind, block, instruction and origin of that refusal.

The [emitter](../oath/opt_emit.blood) uses Blood's `emit_fn_unit_in_shard`
to render both definitions. It requires a unique exact match in the
stock IR export and the source-located release shards. It replaces that
definition, compiles fresh objects and links both libraries. The
[compiler patch](../integration/blood-0.0.29.patch) still changes only
the driver entry point and recognition of `@oath`.

**Measure before choosing a site.** Removing a bounds check can change
code layout. In the [local runs](BENCHMARKS.md#proof-directed-optimization),
the same search edit had different effects on native and WebAssembly runtime.

### Require an optimized build in CI

For `build`, a zero exit means the program was built. For the `prove --opt`
comparison command, the exit code describes the proof. Save its report
with `--json`. Run the following with `jq`, GNU `sha256sum`, a fresh
output path and a separately protected `prime/oath.lock`:

```sh
set -eu
bloath check prime/oath.lock
bloath prove prime --opt 0.8.13 --opt-out dist-ci --json > build.json

jq -e --arg pin "$(jq -er '.entries[] | select(.function == "example.prime_count_efficient") | .signature.oath_hash' prime/oath.lock)" '
  .verdict == "PROVED" and .oath_hash == $pin and
  .optimization.version == 2 and .optimization.o1 == "validated" and
  (.optimization.edits | length) == 1 and
  .optimization.stage == "complete" and .optimization.applied == true and
  .optimization.output == "dist-ci" and
  .optimization.release.target == "x86_64-unknown-linux-gnu" and
  .optimization.release.symbol == "prime_count_efficient" and
  .optimization.release.optimized.file == "optimized.so"
' build.json
digest=$(jq -er '.optimization.release.optimized.sha256' build.json)
printf '%s  dist-ci/optimized.so\n' "$digest" | sha256sum -c -
```

`optimization.version` identifies the [version 2 report](../oath/opt_report.blood).
`checks` includes inferred, unsupported, selected and retained operations.
`edits` records the site, type, registers, origin and changed spans for each edit.
`transaction` binds the proof subject and evidence identity to the batch
and both BIR digests. `release` adds the target, symbol, stock decisions,
coverage recheck, correspondence, flags, source and plan identities,
and hashes of the units, shards, object lists and binaries.
`stage` and `reason` locate a refusal.

`applied` becomes true when publication succeeds and the linked binaries
differ. Identical binaries give `applied: false`. The report records
`backend_check_survives: "unknown"`; `instruction_delta` and
`runtime_delta_ns` remain `null`. Inspect the actual optimized IR,
disassembly and WebAssembly text to confirm the branch disappeared.
Measure runtime separately on [matched binaries](#compare-the-whole-build).

### Binary search

The [search package](../release-examples/search/) exports `binary_search`.
From `release-examples/`, using a fresh output directory:

```sh
bloath build search --release --explain --compare dist-search
```

The [sibling proof](../release-examples/search/binary_search.proof)
covers the read of `xs[mid]` and the addition `mid + 1` for every
represented slice and key. To isolate just the read, run
`bloath prove search --opt 0.3.6 --opt-out search-read`.
Even for lengths above `u32.MAX`, the narrowed upper endpoint stays
within `xs.len`. The edit preserves the returned value on unordered
inputs too. The [insertion-position oath](SLICES.md#separate-safety-from-sortedness)
gives a stronger result on its smaller domain.

### Which edits qualify?

- In the scalar profile, O1 supports checked `i64` addition, subtraction,
  multiplication and remainder, and indexed loads and stores on owned
  byte arrays. In the read-only profile it supports indexed `u32` loads
  and checked `u32` addition. O1 targets the entry function. The project
  builder can also check helpers independently. It checks each site
  against the original and then checks all edits together.
- O1 needs a checked graph establishing normal termination throughout
  the selected domain. Examples include direct comparisons, the
  [scalar and slice oath layouts](../lean/README.md#checking-a-program-and-an-edit)
  and all-input read-only proofs. The inventory records why it retains
  other operations, including checked division and shifts.
- O2 also requires a matching, self-contained package with one export.
  For a direct scalar comparison the candidate has one linked function
  and a `u8`, `u16`, `u32` or `u64` input. The reference covers every
  word or the candidate enforces the same entry interval. The latter
  case preserves the same `RequiresViolation` and origin on every
  excluded word, before either execution reaches the edit. Read-only
  exports use the all-input proof shown above.

See the [independent Lean checks](../lean/README.md#checking-a-program-and-an-edit)
for the graph, original and edited BIR and the corresponding library
links. These checks end at the release BIR.

### Require a checked translation

There are three distinct results to inspect:

| Request | What success establishes |
|---|---|
| Ordinary `build` or `--compare` | Blood built the requested files after checking the required proofs and BIR edits. |
| `build --release --compare NEW_DIR --translation --lto off` | A closed release library's inputs and linked bytes were captured. The capture includes source files. Keep them private as appropriate. Translation is `UNKNOWN`. |
| `--require-translation TARGET PIN_DIR BUNDLE_DIR` | The default pure-Blood `bloath-e2ev` validator (or an alternate checker selected via `OATH_REPLAY`, such as `oath-replay` from `bloath-lean`) accepted the selected source, edits, target link, route and final bytes under the pinned installation contract. Require `translation.status == "VALIDATED"`. |

Use the last form for one closed `@oath` or pinned word entry in a
single package. Multi-package inputs and a local `std` are refused.
Prepare
the [consumer pin and delivery](../lean/README.md#final-binary-replay)
separately for each target. The pin must be reviewed independently of the
delivery. A capture does not create an approved pin or the required proof.

Default release archives (`bloath-0.9.0-...tar.gz`) are pure Blood and include
`bin/bloath-e2ev` beside `bin/bloath`, with no Lean dependency. `bloath-e2ev`
has two distinct modes:

- **Ground replay mode (`--native-ground|--wasm-ground`, invoked by
  `bloath --require-translation`):** covers single-argument unsigned word
  `compose` entries on `toolchain: "0.0.29"` (LLVM route for single-block
  32-bit safety entries such as `xorshift_next` on x86-64 and `run_start` on
  Wasm32; structural route for `varint_len`, `ilog`, and `frame_samples`).
- **Direct BIR-to-artifact mode (`bloath-e2ev wasm32|x86_64 SYMBOL SUBJECT.bir
  ARTIFACT`):** covers all five ecosystem examples (`varint_len`, `ilog`,
  `value_size`, `frame_samples`, `slots_of`), `prime_count_efficient`,
  `tiles.frame`, and supported view (`is_gif`), record (`exit_code`), and
  optional-byte (`packed_nibble`) shapes on both x86-64 and Wasm32.
  `value_size`, `slots_of`, and those view/record/optional-byte shapes are
  validated in direct mode, not in `--native-ground`/`--wasm-ground` ground
  replay.

`--require-translation` looks for sibling `bloath-e2ev`, then sibling
`oath-replay`, then `bloath-e2ev` and `oath-replay` on `PATH`.
To run multi-argument word-entry ground replay (`scalar`, `control`, `numeric`,
and Wasm `aggregate` profiles), independently cross-check
`--native-ground`/`--wasm-ground`, or use standalone Lean verification modes
(`--dag`, `--ocv`, `--bir`, `--direct`, `--total`, `--contract`,
`--safety-plan`), download `bloath-lean-0.9.0-...tar.gz` (or run
`lake build oath-replay` in `lean/`) and set `OATH_REPLAY` to its
`bin/oath-replay` path. An empty or unusable override fails the check without
falling back.

With the paths below set to those inputs, run from the project directory:

```sh
bloath build . -o checked --json \
  --require-translation x86_64 "$native_pin" "$native_bundle" \
  --require-translation wasm32 "$wasm_pin" "$wasm_bundle" > result.json
```

Omit either target for a single library. Use a new output directory.
The [builder](../oath/ground_build.blood) uses release `-O3` with ThinLTO
on Linux x86-64 and no LTO on Wasm32. Omit `--lto` when requesting both.
It builds privately, checks the selected function, source files, lock,
batch and release links against this build and runs each target check.
It rechecks the inputs before publishing everything in one rename.
A refused required target exits 2 and leaves the destination unchanged.

The [Two-Path translation](PROGRESS.md#final-binary-replay) tries LLVM
first. When the LLVM result cannot be validated, the fallback uses the
same approved inputs to produce and check a structural translation.
The delivery must include the selected output. An arbitrary rejected
bundle will not be repaired by the CLI. Keep the route and entry name
with the file: native structural code uses `blood_entry`, and structural
WebAssembly takes `i64` words. Follow the [installation contract](PROGRESS.md#what-you-trust)
even for inputs that will fail a precondition.

For the two-target command, inspect `checked/translation.json`,
`checked/x86_64-key.json` and `checked/wasm32-key.json`. Check each
target's `route`, `leaves`, `key_sha256` and `artifact_sha256`.
For example, after a successful build:

```sh
set -eu
jq -e '.verdict == "BUILT" and .translation.status == "VALIDATED" and
       (.translation.targets | length) == 2 and
       all(.translation.targets[]; .status == "VALIDATED")' result.json
for pair in x86_64-unknown-linux-gnu:entry.so wasm32-unknown-unknown:entry.wasm; do
  digest=$(jq -er --arg t "${pair%:*}" \
    '.translation.targets[] | select(.target == $t) | .artifact_sha256' result.json)
  printf '%s  checked/%s\n' "$digest" "${pair#*:}" | sha256sum -c -
done
```

For `prove` or `replay` of a single entry, the same required flags check
the supplied delivery against current sources without installing files.
The source verdict and the translation result are separate. A source
`PROVED` with an `UNKNOWN` required translation exits 2.

## 8. When something goes wrong

Start each experiment with the original files and the **same reviewed
`prime/oath.lock`**. Run the commands individually to inspect their exit codes.

### Faulty bitmask

In `prime/prime_count_efficient.blood`, drop `/ 2` from the **write** mask only:

```blood
a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << (m.to_u64() % 8).to_u8())
```

Inputs 0 through 8 still give the right answer. At 9, the write marks
bit 1 (the already counted 3). The read checks bit 4, finds it clear
and counts 9 as prime. The verifier can find the disagreement automatically.
Confirming it requires a proof of reference termination on the whole interval.

The example includes [`prime_count_reference.proof`](../release-examples/prime_count_reference.proof)
beside `prime_count_reference.blood`. Its imports use the bundled `loops` and
five regular files **in the same directory as the reference**:
[`bounds.proof`](../release-examples/bounds.proof),
[`candidates.proof`](../release-examples/candidates.proof),
[`counting.proof`](../release-examples/counting.proof),
[`divisors.proof`](../release-examples/divisors.proof) and
[`primes.proof`](../release-examples/primes.proof).

```sh
bloath refute prime example.prime_count_efficient --out mask.ocv
```

`oath_kernel` checks the reference proof saved by `pin`. `blood.eval` executes both
programs at 9. The command writes `mask.ocv` and exits 1. Selected lines:

```text
REFUTED  example.prime_count_efficient
  input       n = 9
  expected    4 (checked)
  observed    5
  at          prime/prime_count_efficient.blood in example.prime_count_efficient
```

The counterexample carries the reference proof. Replay reproduces the
same result against the edited source:

```sh
bloath replay prime example.prime_count_efficient mask.ocv
```

### Faulty proof or assumptions

Restore the correct sieve. These errors give `UNKNOWN` (exit 2) at the
indicated step. A build requires a valid proof against the reviewed lock.

- **Invalid step.** Replacing `bounded_agreement(n,hi)` with `refl`
  leaves two different loop bodies to justify.
- **Narrower domain.** Replace `le(n,10000000)` with `le(n,10)` in
  `both_right`. The checker reports `E_GOAL_MISMATCH`. `h` still covers
  the original interval. Any extra premise in a helper must be proved
  at its use.
- **Hole.** `attach entry := ?` prints the missing goal. A complete
  term is required for every theorem, including imported lemmas.
- **Vacuous proof.** Trying to pin a reference with `requires 10 <= n && n <= 5`
  gives `empty reference domain` and leaves any existing pin intact.
  Every oath requires a concrete admission witness.
  For agreement, both functions must run normally
  and return the same value there.
- **Damaged Certificate.** Source Replay and cache hits reconstruct
  the obligations and check the graph afresh, even with proof search
  disabled by `--budget 0` on `prove`.

### Edited reference

Changing or moving `prime_count_reference.blood` after pinning leaves
the stored baseline intact. Try changing the initial count in the lock
itself from `0i64` to `1i64`. `check`, `prove` and `build` reject the
damaged file with `UNKNOWN`, even on a cache hit. Restore the reviewed
lock. Run `pin` again only to approve a new baseline.

### Dropped entry contract

Restore the reference and proof. Remove `requires n <= 10_000_000`
only from `prime_count_efficient`. The proof still covers the pinned interval.
The export now admits larger inputs too. Inspect the new coordinates
and select the outer read, now `0.7.13`. The inner read moves to `0.14.17`.

```sh
bloath prove prime --explain-opt
bloath prove prime --opt 0.7.13 --opt-out dist-bad
```

```text
PROVED  example.prime_count_efficient
  O1          validated
  O2          refused x86_64-unknown-linux-gnu prime_count_efficient
  coverage  the proof does not cover the unrestricted export; no validated guard and fallback
```

The proof verdict stays `PROVED` and the command exits **0**. The report
has `optimization.stage == "coverage"` and `optimization.applied == false`.
The original executable stays intact. A wrong site, a second instruction
change or an existing output directory also stops publication. For a
required build, use the [CI check](#require-an-optimized-build-in-ci)
above to require both `stage == "complete"` and `applied == true`.
