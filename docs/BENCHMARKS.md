# Blood Oath 0.7.0 measurements

The [worked example](OPTIMIZATION.md) proves that a packed sieve agrees
with trial division for every input from 0 through 10,000,000. Its
Certificate is **102,241 bytes**. [Standalone Check](#whole-process-measurements)
took **11.422 ms**. Source Replay with `oath.lock` took **317.114 ms**,
including both links, a fresh proof check and the admission witness.

The [project build](#proof-directed-optimization) removes three checks
from the sieve. The x86-64 export shrank from 600 to 548 bytes. A
separate [single-site experiment](#runtime-of-the-exported-functions)
isolates the effect of removing each bounds check. Removing a check
can also increase runtime, as it did for native binary search here.

See [attachment costs](#attachment-size-and-cost) for proof authoring,
[repeatable costs](#repeatable-costs) for checking work and
[build identities](#build-identities) for the measured archive.

## Reproduce the measurements

We measured local builds on Linux x86-64 with an AMD Ryzen 9 9950X3D
(16 cores, 32 threads), Blood 0.0.24, Clang and LLD 21.1.8, and Lean
4.37.1. We reused the Blood workspace cache, disabled verdict reuse
and built the release executable and sealed standard library together.
The independent workflow started after the distribution build and
overlapped the Blood test suites. See the [verification results](PROGRESS.md#tested)
and [build identities](#build-identities).

GNU `time` recorded 319.90 s and 10,752,132 KiB peak RSS for
`blood run integration/verify.blood`, including the distribution.
The [independent workflow](../lean/Verify.lean) with `--external`
took 196.12 s and peaked at 1,117,172 KiB. Both exited 0.

Follow the [reproduction steps](PROGRESS.md#reproduction) for the full run.
To repeat just the Blood measurements after a distribution build:

```sh
export BLOOD_JOBS=10 BLOOD_THREADS=10 BLOOD_NO_VERDICT_CACHE=1
blood run integration/bench.blood
blood run integration/replay.blood
```

The [workflow](../.github/workflows/verify.yml) saves `build/bench.jsonl`,
`build/replay.jsonl`, their Markdown summaries and the generated `build/goals/`.
Each workload gets one unrecorded warm-up and seven new processes. Each
column reports its own median. Fresh processes can benefit from the OS
file cache. The drivers enforce work and size limits; timings are descriptive.

## Proof-directed optimization

### Project builds

We compared stock Blood with the [pinned project](OPTIMIZATION.md#7-emit-the-library)
using `--cdylib --release`. The project builder checked both loads
(`0.8.13`, `0.15.17`) and the addition (`0.11.2`) on the original
program, then validated one candidate containing all three edits.
`nm -DS` gives the exported symbol size. `objdump -d --no-show-raw-insn
--disassemble=prime_count_efficient` gives the native instruction counts.

| x86-64 `prime_count_efficient` | Stock | Project build |
|---|---:|---:|
| Symbol bytes | 600 | 548 |
| Instructions | 145 | 132 |
| Calls | 8 | 5 |
| Conditional jumps | 16 | 13 |

The [installed test](../integration/workflow_tests.blood) verifies both
native and WebAssembly edits, checks the retained entry guard in LLVM IR
and calls the native export. It returns 4 at 9 and 664,579 at 10,000,000.
At 10,000,001 it records trap code 5.

The same suite counts calls to the **bounds / overflow** traps in the
LLVM IR passed to Clang for a mixed program. Stock Blood and the first
Blood Oath build use the same source with no markers or pins. The last
build marks `mix.fill` and `mix.root` with `@oath`.

| Function | Stock Blood | No markers or pins | Two marked entries |
|---|---:|---:|---:|
| `mix.run`, unrelated loop with I/O | 4 / 1 | 4 / 1 | 4 / 1 |
| `mix.fill`, pure loop | 3 / 1 | 3 / 1 | 1 / 0 |
| `mix.leaf`, called via `mix.root` → `mix.helper` | 0 / 2 | 0 / 2 | 0 / 1 |

With no markers or pins, `--explain` reports `0 verified, 0 optimized in LLVM IR`.
Blood Oath follows calls only from reachable `@oath` entries and functions
pinned in `oath.lock`. The last build removes three checks in `mix.fill`
and one in the unmarked `mix.leaf`. The remaining overflow check guards
`base + extra`. All three binaries accept indices 1 and 63 and trap on
64 in `mix.run`. Marking `mix.run` makes `prove`, `check` and `build`
report `UNKNOWN` and exit 2.

### Single-site edits (O1)

Each coordinate is `definition.block.instruction` in the original compiled
Blood IR (BIR). Each edit starts from that original. The [Blood validator](../oath/opt_wire.blood)
reconstructs the candidate bytes and checks the whole decoded program.
The [independent Lean reference checker](../lean/README.md#checking-a-program-and-an-edit)
has a separate decoder and checking algorithm. The fuel columns cover
one check of the original proof including imports. Lines of code include
blanks and comments in the named source and final `.proof` file.

| Program and promise | Lines of code (Blood / attachment) | Sites, checked separately | Nodes | Blood fuel | Lean fuel |
|---|---:|---|---:|---:|---:|
| [Lower bound](SLICES.md), limited length | 74 / 69 | `0.3.6` load | 42,451 | 1,340,937 | 1,431,431 |
| [Trial division](../examples/primes/trial.blood), mathematical oath | 14 / 6 | `0.5.2` multiply, `0.9.2` add | 25,350 | 913,695 | 1,026,501 |
| [Packed sieve](../examples/primes/packed.blood), mathematical oath | 21 / 7 | `0.7.13`, `0.14.17` loads | 40,979 | 2,235,877 | 2,504,497 |
| Sum of squares, direct summation, mathematical oath | 12 / 30 | `0.3.7` multiply, `0.3.9` add | 19,617 | 584,485 | 699,240 |
| [Tile border](../release-examples/border/frame.blood), mathematical oath | 7 / 11 | `0.0.2` add, `0.0.6`, `0.0.9` multiply, `0.0.10` subtract | 16,909 | 431,681 | 498,719 |
| Same border, [Blood reference](../release-examples/border/edges.blood) | 7 / 9 | `0.0.6` multiply, `0.0.10` subtract | 18,133 | 448,268 | 515,926 |
| [Exported search](../release-examples/search/export.blood), all represented inputs | 23 / 7 | `0.3.6` load | 38,188 | 1,010,297 | 1,073,612 |
| [Exported sieve](../release-examples/prime/prime_count_efficient.blood), Blood reference | 22 / 8 | `0.8.13`, `0.15.17` loads | 43,359 | 2,528,336 | 2,819,775 |

The first six rows are reference workloads from the earlier single-site
study. The sum-of-squares example is an external `i64 → i64` program
on `0..1,000,000`. Its proof covers that interval; requesting an
unrestricted export stops at `coverage`. The same restriction applies
to the length-limited lower-bound proof.

The [tile border reference](../release-examples/border/edges.blood) counts
`4 * (n + 1)` tiles. The implementation subtracts areas. The two
proofs share the same [arithmetic lemmas](../release-examples/border/areas.proof).
The [installed workflow](../integration/workflow_tests.blood) checks
both routes on the same function. The oath hashes and proofs differ.

### Linked libraries (O2)

The last two rows above cover every represented call, including denial
of `prime_count_efficient` inputs above 10,000,000. For each site and target,
we independently built the original using stock Blood 0.0.24 with
`--emit cdylib --opt 3`. We replaced the `@oath` marker with spaces,
preserving all source positions. Each stock library matched the
corresponding `baseline.so` or `baseline.wasm` byte for byte.

The [comparison](../release-examples/compare.mjs) and [inspection](../release-examples/inspect.mjs)
scripts use Node.js, Clang, LLD, `wasm-ld`, GNU `objdump` and WABT
(`wasm2wat`, `wasm-objdump`). We used Node.js 26.4.0, LLVM 21.1.8,
Binutils 2.46 and WABT 1.0.36. After a distribution build, run from
the repository root with a fresh output directory. Choose an available
logical CPU for `taskset`:

```sh
taskset -c 12 node release-examples/compare.mjs build/comparison --bench
node release-examples/inspect.mjs build/comparison
```

`compare.mjs` stores reports, binaries, both BIR pairs and the LLVM
shards. `inspect.mjs` checks their hashes and the exact `-O3 -flto=thin`
flags, optimizes both shards with Clang and inspects the final native
disassembly or both the WebAssembly text and binary instructions. It
expects the specific code shape produced here. The CLI itself reports
`backend_check_survives: "unknown"` and leaves instruction and runtime
deltas `null`. The observations below apply to these builds only.

| Export and site | Target | Origin | Release BIR offsets | File bytes, stock → edited (change) | Instructions, stock → edited (change) |
|---|---|---:|---|---:|---:|
| `binary_search` `0.3.6` | x86-64 | 19 | 825, 835 | 83,192 → 81,976 (−1,216) | 137 → 132 (−5) |
| `binary_search` `0.3.6` | wasm32 | 19 | 821, 831 | 2,788 → 2,710 (−78) | 115 → 103 (−12) |
| `prime_count_efficient` `0.8.13` | x86-64 | 29 | 1616, 1626 | 83,256 → 83,192 (−64) | 145 → 140 (−5) |
| `prime_count_efficient` `0.8.13` | wasm32 | 29 | 1612, 1622 | 2,905 → 2,877 (−28) | 168 → 158 (−10) |
| `prime_count_efficient` `0.15.17` | x86-64 | 70 | 2115, 2125 | 83,256 → 83,192 (−64) | 145 → 143 (−2) |
| `prime_count_efficient` `0.15.17` | wasm32 | 70 | 2111, 2121 | 2,905 → 2,876 (−29) | 168 → 158 (−10) |

Offsets are zero-based. The two bytes encode one load's ownership
and bounds fields. Instructions count the entire exported function,
including native NOPs inside the symbol or WebAssembly control opcodes,
excluding padding outside the symbol and local declarations.

- Search keeps the load, loop comparison and helper checks. The extra
  index comparison and its bounds failure disappear.
- The sieve keeps its entry condition, overflow check and the other
  indexed read's bounds check. Optimizing the outer read leaves the trap
  at origin 70. Optimizing the inner read leaves origin 29.
- All six optimized libraries are smaller than their stock builds. The two
  x86-64 sieve edits save 64 bytes each despite different instruction counts.
  Editing the [addition in `binary_search` at `0.6.2`](../integration/optimization_tests.blood#L382-L389)
  produced identical WebAssembly bytes, reported as `applied: false`.

### Runtime of the exported functions

The [native host](../release-examples/native.c) loads both libraries in
one process. The WebAssembly host uses separate instances and includes
the JavaScript calls. The timer covers the batch, including the loop,
key generation and result accumulation. Loading, initialization and
checking the result are outside it.

- **Search:** 262,144 queries over the sorted words `0..65535`. Query
  `i` uses the high 16 bits of `i * 2654435761` modulo `2^32`.
- **Prime count:** three calls at 10,000,000. Each must return 664,579.

On logical CPU 12 the comparison alternated stock-first and edited-first
order for four warm-up pairs and 20 measured pairs per row. Times are
medians in **nanoseconds per batch**. Change is the difference of the
medians divided by the stock median. The last column counts pairs in
which the edited batch finished sooner. The raw pairs are in
`build/comparison/SITE.json`.

| Site | Target | Stock ns | Edited ns | Change | Sooner / 20 |
|---|---|---:|---:|---:|---:|
| `0.3.6` | x86-64 | 21,629,194.5 | 22,024,526 | +1.83% | 2 |
| `0.3.6` | wasm32 | 13,132,780 | 12,947,011.5 | −1.41% | 20 |
| `0.8.13` | x86-64 | 29,444,768.5 | 28,291,063.5 | −3.92% | 20 |
| `0.8.13` | wasm32 | 32,470,358 | 31,578,211 | −2.75% | 20 |
| `0.15.17` | x86-64 | 30,419,495.5 | 28,404,402 | −6.62% | 20 |
| `0.15.17` | wasm32 | 33,345,146 | 33,229,937 | −0.35% | 10 |

Compare within each row. The stock sieve bytes were identical across
sites, but the measured times varied. Both edits reduced median native
sieve time in this run. The inner read on WebAssembly split the pairs
evenly. These single-site timings do not predict the combined effect
of all three project edits.

### Executable identities

These are SHA-256 digests of the linked files. The [independent BIR checks](../lean/README.md#checking-a-program-and-an-edit)
use the corresponding verification and release files. The [execution tests](PROGRESS.md#tested)
cover the exported functions.

| Export | Target | Build | SHA-256 |
|---|---|---|---|
| `binary_search` | x86-64 | stock | `07362fd5793ff1d29c498130eff985d13a060bbff74ba8fa1978ab1bd89266b0` |
| `binary_search` | x86-64 | `0.3.6` | `3fa7ec625db7e7317e429d3da8e42a8e17f17bf99a449792206362cbc9472707` |
| `binary_search` | wasm32 | stock | `bc8a113d23d797a5dd9323699e7e161eae5ba492f93295adddf035201c64d1b3` |
| `binary_search` | wasm32 | `0.3.6` | `9cca840e0220383bb9f9b2bd9369c8ddcc1d4d517faad6a23b9cf09e465ae660` |
| `prime_count_efficient` | x86-64 | stock | `20770fe96222badb111c432136158ffffcf4d0df3f6353a40420934918210ea9` |
| `prime_count_efficient` | x86-64 | `0.8.13` | `a1afaa98f5fcef607b153a8abd0df6dbcae0f6515d1bf77be542e5d2b6a03948` |
| `prime_count_efficient` | x86-64 | `0.15.17` | `b5783574070d07c05b0b4f15f40b39716959a75ec929bda6bf6df0dc543d419f` |
| `prime_count_efficient` | wasm32 | stock | `74fa897cd795a5036f25c079d984cabf43c2d843929ad3d93f59b19483028b2e` |
| `prime_count_efficient` | wasm32 | `0.8.13` | `aa336064c5d815d51b55219b51b40883a9e28b34f67344355bb9505d0adb4d01` |
| `prime_count_efficient` | wasm32 | `0.15.17` | `7bb8b03ad88da6e511b87a6cc0117098042737332414f5bdc26a2595a287ad8d` |

<a id="whole-process-replay"></a>

## Whole-process measurements

### Standalone Check and full source Replay

Standalone Check starts from an empty proof environment and checks
the statements and Certificate without running the Blood compiler.
Source Replay recompiles and links the program, reconstructs the
obligations, checks the Certificate and runs the admission witness.
The [independent Lean reference checker](../lean/Verify.lean) also
checked the same 24 module and 35 graph pairs.

We timed the release `blood-oath` on logical CPU 10. Every invocation
used `--json`, a fresh process, only `PATH=/nonexistent` in its
environment and no Evidence cache. A Python parent measured wall time
with `perf_counter_ns()` around `subprocess.run`, including startup,
output capture and exit. It checked the status and exact output bytes
outside the timer. One warm-up and seven measured rounds per command,
reversing command order each round, gave 413 timed standalone Checks
and 273 source Replays. Each number below is a median in milliseconds.

For the pinned sieve, start in a fresh copy of the [extracted archive](OFFLINE.md).
Review the reference first. Creating the lock is outside the timer.

```sh
bin/blood-oath pin release-examples/prime_count_reference.blood \
  --as example.prime_count_efficient --project release-examples/prime
p=proofs/prime-count
env -i PATH=/nonexistent bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --json
env -i PATH=/nonexistent bin/blood-oath replay release-examples/prime \
  example.prime_count_efficient "$p.ogp" --json
```

### Linked source Replay

The [archive commands](OFFLINE.md) with `--json` reproduced all 38
packaged reports byte for byte. `equiv --replay` links both implementations.
The two `guarded` rows, `prime-reference`, `prime-count`, `total` and
`export-search` include O1 validation at the [packaged sites](OFFLINE.md#inspect-a-proposed-optimization).
The extra `prime-count` row uses the lock and checks agreement without
requesting an edit. Both runs check the same proof graph. Each source
Replay below returned `PROVED` (exit 0).

| Certificate | Standalone Check ms | Source Replay ms | Source range ms |
|---|---:|---:|---:|
| prime-count.ogp (lock) | 11.422 | 317.114 | 309.962–321.187 |
| prime-count.ogp (explicit reference, O1) | 11.422 | 308.429 | 302.164–318.585 |
| prime-reference.ogp | 5.230 | 300.575 | 298.407–307.751 |
| midpoint.ocp | 1.371 | 176.957 | 172.443–189.487 |
| midpoint_u32.ocp | 1.381 | 178.513 | 175.997–188.884 |
| first.ocp | 1.514 | 176.509 | 174.824–183.141 |
| remaining.ocp | 1.563 | 168.079 | 167.021–173.759 |
| countdown.ocp | 2.196 | 167.823 | 164.005–172.803 |
| recede.ocp | 3.052 | 168.536 | 168.016–176.671 |
| double.ogp | 2.162 | 168.358 | 165.962–169.848 |
| repeated.ogp | 2.535 | 171.238 | 169.282–176.083 |
| equiv.ogp | 2.572 | 298.549 | 293.452–304.438 |
| bisect.ogp | 2.734 | 170.720 | 168.701–180.425 |
| split.ogp | 2.811 | 171.809 | 169.582–177.037 |
| bisect-split.ogp | 3.158 | 302.344 | 298.125–311.378 |
| trial.ogp | 4.838 | 172.258 | 168.836–179.933 |
| sieve.ogp | 5.553 | 200.727 | 199.272–206.773 |
| packed.ogp | 10.127 | 185.167 | 181.346–192.646 |
| trial-packed.ogp | 11.729 | 316.920 | 309.876–327.451 |
| direct-trial.ogp | 5.495 | 298.367 | 292.746–301.324 |
| direct-packed.ogp | 11.155 | 306.414 | 303.765–310.489 |
| guarded-trial.ogp | 5.221 | 304.311 | 300.683–312.914 |
| guarded-packed.ogp | 11.248 | 324.126 | 319.153–334.058 |
| lower.ogp | 7.148 | 190.082 | 188.637–195.953 |
| lower_alt.ogp | 7.026 | 188.622 | 187.726–196.678 |
| lower_swap.ogp | 7.330 | 334.863 | 334.018–349.642 |
| upper.ogp | 7.082 | 190.619 | 187.336–198.365 |
| upper_alt.ogp | 7.059 | 188.746 | 187.137–200.363 |
| upper_swap.ogp | 7.335 | 334.757 | 329.529–347.012 |
| first_diff.ogp | 5.808 | 185.907 | 183.000–192.475 |
| total.ogp | 5.727 | 185.229 | 180.277–193.808 |
| export-search.ogp | 5.700 | 172.962 | 171.538–177.767 |

Each Counterexample requires source Replay and a concrete observation
by Blood's evaluator. All seven returned `REFUTED` (exit 1).

| Counterexample | Source Replay ms | Source range ms |
|---|---:|---:|
| stride.ocv | 196.082 | 193.363–199.379 |
| mask.ocv | 185.502 | 183.206–196.119 |
| direct-mask.ocv | 315.225 | 310.764–317.750 |
| tie.ocv | 187.383 | 183.927–194.608 |
| bounds.ocv | 187.194 | 183.909–188.942 |
| adjacent.ocv | 189.211 | 186.385–193.872 |
| first_diff_bug.ocv | 185.818 | 182.991–191.895 |

The remaining pairs are pure mathematics. They have no linked Blood
function for source Replay.

| Module | Standalone Check ms | Graph | Standalone Check ms |
|---|---:|---|---:|
| access.ocp | 3.642 | combined.ogp | 5.467 |
| bridge.ocp | 1.309 | compute.ogp | 3.937 |
| counter_index.ocp | 4.974 | examples.ogp | 4.930 |
| counter_search.ocp | 4.130 | index.ogp | 4.872 |
| counter_sorts.ocp | 2.462 | mergesort.ogp | 1.715 |
| examples.ocp | 4.848 | primes.ogp | 2.764 |
| execution.ocp | 1.230 | transfer.ogp | 2.283 |
| flags.ocp | 0.470 | unsigned.ogp | 1.191 |
| foundations.ocp | 0.606 | views.ogp | 5.112 |
| halves.ocp | 0.749 | words.ogp | 2.655 |
| index.ocp | 4.777 | | |
| iteration.ocp | 1.464 | | |
| paths.ocp | 0.503 | | |
| probes.ocp | 3.738 | | |
| search.ocp | 3.001 | | |
| sorting.ocp | 2.249 | | |
| ties.ocp | 2.256 | | |
| unsigned.ocp | 1.118 | | |

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. This run allowed the compiler to use
multiple cores. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.441 | 1.334–1.955 | 8.64 |
| midpoint | source | 171.862 | 163.256–173.880 | 146.90 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.454 | 1.429–1.640 | 8.83 |
| midpoint_u32 | source | 171.138 | 163.428–188.975 | 146.37 |
| [first](goals/first.txt) | OCS | 1.546 | 1.507–1.669 | 8.68 |
| first | source | 174.824 | 168.356–184.201 | 146.39 |
| [index](../math/index.proof) | OCS | 5.410 | 4.977–9.178 | 9.18 |
| index | source | 7.514 | 6.849–28.074 | 12.09 |

OCS rows measure standalone Check. For `index`, the source row reconstructs
mathematical definitions and statements from `.proof` files, skipping
theorem bodies. The other three source rows measure full Replay against
Blood functions. For example:

```sh
bin=build/bin/blood-oath
p=build/bin/proofs/midpoint_u32
env -i PATH=/nonexistent "$bin" proof replay "$p.ocs" "$p.ocp" --json
env -i PATH=/nonexistent "$bin" replay examples example.midpoint_u32 "$p.ocp" --json
```

## Mathematical proof phases

The [phase runner](../integration/bench.blood) records **56 samples**.
`proof bench` reads the sources first. The timer for elaboration includes
parsing and construction of the term tables. Check starts an empty kernel.
Encode constructs the certificate and its integrity fields. The benchmark's
`replay_ns` phase decodes that certificate and checks it against the
in-memory specification in another empty kernel. These intervals exclude
process startup, file I/O and Blood source compilation.

| Module | Elaborate ms | Check ms | Encode ms | Decode and check ms | Heap MiB | Peak RSS MiB |
|---|---:|---:|---:|---:|---:|---:|
| foundations | 0.300 | 0.117 | 0.018 | 0.112 | 0.89 | 10.48 |
| paths | 0.135 | 0.041 | 0.009 | 0.037 | 0.37 | 9.61 |
| sorting | 2.792 | 1.497 | 0.136 | 1.623 | 10.49 | 11.93 |
| search | 4.216 | 2.179 | 0.165 | 2.372 | 12.90 | 12.47 |
| access | 4.620 | 2.771 | 0.196 | 2.957 | 17.07 | 12.78 |
| index | 6.570 | 3.784 | 0.263 | 4.102 | 22.02 | 13.66 |
| counter_index | 6.890 | 3.989 | 0.267 | 4.295 | 22.34 | 13.63 |
| primes | 3.416 | 1.879 | 0.157 | 2.065 | 13.00 | 12.88 |

Heap counts bytes allocated on the measuring thread during all four
phases, even if subsequently freed. RSS is the process high-water mark
sampled after the second check. It includes code, runtime, input and other resident
pages. Each row includes the import closure; the rows overlap.

## Attachment size and cost

We checked the same [binary search](../examples/slices/lower_short.proof),
[two-slice comparison](../examples/slices/first_diff_short.proof) and
[count](../examples/slices/count_lt_short.proof) with explicit signatures
and with `attach`. Each pair produced **identical `.ogs` and `.ogp` bytes**.
The [regression test](../integration/authoring_tests.blood) compares the
files and checking costs, then repeats the check via source Replay and a
zero-budget cache hit.

The columns show **explicit → short**. Lines of code and UTF-8 bytes include
imports, comments and blank lines in the final attachment. Helper files
and the specification stay fixed. The first three rows compare just
`entry` and `live`; the fourth retains the same explicit `swap` theorem
for [substitution](SLICES.md#substitute-a-helper).

| Attachment | Lines of code | Source bytes | Goal module fuel | Of which conversion | Whole attachment pass fuel |
|---|---:|---:|---:|---:|---:|
| `binary_search` | 42 → 10 | 2,020 → 318 | 68,487 → 66,296 | 67,959 → 65,948 | 209,051 → 206,860 |
| `first_diff` | 38 → 12 | 1,813 → 515 | 85,606 → 65,884 | 84,703 → 65,096 | 166,100 → 146,378 |
| `count_lt` | 39 → 13 | 1,882 → 541 | 145,221 → 114,651 | 144,021 → 113,779 | 256,612 → 226,042 |
| `binary_search` with `swap` | 69 → 38 | 3,499 → 1,798 | 211,509 → 209,318 | 209,701 → 207,690 | 352,073 → 349,882 |

For example, `count_lt` saves 30,570 ticks in the final module.
`entry` drops from 116,486 to 87,246 and `live` from 28,735 to 27,405.
The elaborator checks the leading lambda against the reconstructed
binders and checks its body once against the remaining goal. The short
module has 1,885,349 ticks and 31,947 table nodes left. The unchanged
[invariant and step proof](../examples/slices/count_inv.proof) still
costs 111,267 ticks to elaborate.

Checking includes the entire graph, even the supplied library and any
relocated scalar proof. The two forms share these figures:

| Graph | Nodes | Peak arena | Fuel | Of which conversion | Fuel left | Nodes left | OGP bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| `binary_search` | 41,519 | 14,283 | 1,221,641 | 1,085,691 | 14,778,359 | 220,625 | 88,764 |
| `first_diff` | 37,096 | 13,014 | 1,045,589 | 929,699 | 14,954,411 | 225,048 | 80,050 |
| `count_lt` | 36,782 | 12,825 | 1,108,274 | 986,088 | 14,891,726 | 225,362 | 79,660 |
| `binary_search` with `swap` | 42,451 | 15,461 | 1,340,937 | 1,200,953 | 14,659,063 | 219,693 | 89,856 |

The distributed `lower` graph includes `swap`. The shorter individual
search and `count_lt` are generated from source for this experiment.
Standalone Lean also checked all four pairs as mathematical graphs.
The [cost fields](PROOFS.md#inspect-proof-costs) count deterministic work.
Reducing attachment text does not reduce the consumer's replay obligation.

To reproduce from the repository root with `build/bin` on `PATH` (Bash,
`jq` for display):

```bash
(
  set -eu
  s=examples/slices
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  cp "$s"/*.proof "$d/"
  sed '/^theorem swap/,$d' "$s/lower.proof" > "$d/lower.proof"
  cp "$s/lower.proof" "$d/full.proof"
  { cat "$s/lower_short.proof"; echo; sed -n '/^theorem swap/,$p' "$s/lower.proof"; } > "$d/full_short.proof"
  blood-oath prove examples example.midpoint_u32 --out "$d/mid.ocp"
  lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
  diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
  count=cc04f940b0e87f9d2578962b0c13e5157ead280836235a5e8912e34d66d271d8
  compare() {
    local name=$1 source=$2 target=$3 manifest=$4 pin=$5
    shift 5
    for form in "$name" "${name}_short"; do
      wc -lc "$d/$form.proof"
      blood-oath prove "$source" "$target" --oath "$s/$manifest.oath" \
        --expect-oath "$pin" --proof "$d/$form.proof" --budget 0 "$@" \
        --out "$d/$form.ogp" --costs --json > "$d/$form.json"
      jq '.costs | .checking.work, (.elaboration[] | select(.phase == "attachment") |
          .work, .modules[-1])' "$d/$form.json"
    done
    for ext in ogs ogp; do cmp "$d/$name.$ext" "$d/${name}_short.$ext"; done
  }
  compare lower examples example.binary_search lower "$lower" --callee-proof "$d/mid.ocp"
  compare first_diff examples example.first_diff first_diff "$diff"
  compare count_lt "$s/count_lt.blood" audit.count_lt count_lt "$count"
  compare full examples example.binary_search lower "$lower" --callee-proof "$d/mid.ocp"
)
```

## Repeatable costs

Each standalone pair consists of ordered statements and definitions (OCS)
and a certificate (OCP). The first six rows are linked programs. The
other 18 are [pinned mathematical modules](../integration/proofs.sha256).
`midpoint` here names the byte function, distinct from the mathematical
`math/midpoint.proof` used in the search library.

Nodes count the statement, transparent definition and proof tables.
Peak counts live Blood checker nodes including scratch terms. The checker
discards opaque bodies after checking each declaration. The byte counts
include framing. Fuel measures deterministic work; the [independent Lean reference checker](../lean/Tests.lean#L138-L160)
has its own traversal and accounting.

| Module | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OCS B | OCP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| midpoint | 128 | 83 | 7,803 | 148,308 | 2,895 | 7,948 | 15,218 | 159,716 |
| midpoint_u32 | 128 | 83 | 7,947 | 151,092 | 2,951 | 8,298 | 15,362 | 162,836 |
| first | 150 | 95 | 9,140 | 168,307 | 3,586 | 9,457 | 17,731 | 180,806 |
| remaining | 127 | 82 | 8,243 | 195,673 | 3,696 | 8,329 | 16,771 | 215,708 |
| countdown | 221 | 158 | 15,499 | 297,590 | 5,268 | 14,750 | 31,584 | 318,988 |
| recede | 242 | 166 | 17,541 | 497,258 | 6,979 | 17,607 | 35,309 | 567,732 |
| bridge | 125 | 80 | 7,140 | 136,609 | 2,625 | 7,070 | 14,005 | 147,037 |
| iteration | 146 | 92 | 8,516 | 157,704 | 3,335 | 8,829 | 16,299 | 169,311 |
| flags | 4 | 3 | 142 | 1,373 | 333 | 296 | 198 | 1,467 |
| halves | 50 | 34 | 2,410 | 40,433 | 1,099 | 2,420 | 4,692 | 42,679 |
| unsigned | 82 | 54 | 4,846 | 109,121 | 2,250 | 4,481 | 9,913 | 118,376 |
| execution | 114 | 71 | 6,281 | 124,395 | 2,250 | 6,161 | 12,451 | 134,254 |
| foundations | 15 | 9 | 1,261 | 20,902 | 1,176 | 1,380 | 2,446 | 21,381 |
| paths | 5 | 3 | 445 | 6,388 | 603 | 573 | 799 | 6,567 |
| sorting | 143 | 89 | 13,904 | 328,602 | 5,533 | 13,181 | 31,029 | 337,465 |
| ties | 148 | 92 | 14,016 | 333,594 | 5,533 | 13,427 | 31,149 | 342,497 |
| search | 204 | 121 | 17,813 | 485,939 | 6,732 | 17,642 | 37,880 | 506,468 |
| access | 221 | 134 | 20,782 | 620,333 | 7,789 | 19,478 | 46,136 | 650,720 |
| probes | 228 | 139 | 20,964 | 646,154 | 7,917 | 19,863 | 46,355 | 676,577 |
| index | 282 | 169 | 28,595 | 861,564 | 11,615 | 27,160 | 64,474 | 895,940 |
| examples | 291 | 173 | 28,959 | 870,736 | 11,615 | 27,751 | 65,022 | 905,541 |
| counter_sorts | 180 | 105 | 14,945 | 361,734 | 5,579 | 15,507 | 32,130 | 371,245 |
| counter_search | 262 | 157 | 21,843 | 720,834 | 8,107 | 21,953 | 47,257 | 752,175 |
| counter_index | 289 | 171 | 28,811 | 894,219 | 15,163 | 27,617 | 64,704 | 928,867 |

### Graphs

OGS and OGP group the same kinds of tables by module. Shared dependencies
are checked once per graph. The first ten rows are [pinned mathematical
graphs](../integration/graphs.sha256). The last 25 are linked proofs or
comparisons. See [graph checks](../lean/README.md#graph-replay) for conversion
costs and checks with altered dependencies.

| Graph | Modules | Declarations | Proofs | Nodes | Blood fuel | Peak nodes | OGS B | OGP B | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| unsigned | 6 | 82 | 54 | 4,846 | 109,121 | 2,250 | 4,945 | 10,691 | 118,376 |
| mergesort | 8 | 107 | 63 | 9,137 | 214,233 | 4,839 | 10,017 | 20,458 | 219,544 |
| index | 22 | 282 | 169 | 28,595 | 861,564 | 11,615 | 28,864 | 67,230 | 895,940 |
| examples | 23 | 291 | 173 | 28,959 | 870,736 | 11,615 | 29,527 | 67,913 | 905,541 |
| combined | 27 | 365 | 219 | 33,502 | 961,066 | 11,615 | 34,587 | 77,168 | 1,003,600 |
| compute | 14 | 169 | 135 | 18,574 | 852,466 | 5,951 | 14,043 | 51,858 | 1,079,494 |
| transfer | 16 | 230 | 161 | 15,524 | 299,053 | 5,265 | 16,252 | 33,479 | 320,650 |
| views | 25 | 394 | 258 | 33,924 | 873,570 | 11,464 | 34,570 | 75,572 | 923,175 |
| primes | 15 | 235 | 174 | 17,610 | 437,839 | 5,277 | 16,320 | 39,785 | 475,342 |
| words | 15 | 235 | 172 | 17,272 | 380,525 | 5,552 | 16,366 | 38,700 | 407,692 |
| double | 4 | 210 | 155 | 14,785 | 301,762 | 4,686 | 13,594 | 31,561 | 333,995 |
| repeated | 6 | 236 | 166 | 16,867 | 366,407 | 5,830 | 16,497 | 35,579 | 402,754 |
| equiv | 8 | 239 | 169 | 17,409 | 379,502 | 5,830 | 17,338 | 36,943 | 417,621 |
| bisect | 8 | 265 | 176 | 18,633 | 406,394 | 6,644 | 19,823 | 37,889 | 444,367 |
| split | 8 | 267 | 176 | 18,653 | 422,157 | 6,680 | 20,097 | 37,647 | 458,461 |
| bisect-split | 11 | 280 | 182 | 20,317 | 498,173 | 7,421 | 23,268 | 40,845 | 539,899 |
| trial | 9 | 303 | 206 | 25,350 | 913,695 | 8,976 | 23,262 | 57,650 | 1,026,501 |
| sieve | 12 | 341 | 230 | 30,124 | 1,089,628 | 10,792 | 28,626 | 68,417 | 1,222,766 |
| packed | 17 | 415 | 286 | 40,979 | 2,235,877 | 16,608 | 37,601 | 96,901 | 2,504,497 |
| trial-packed | 21 | 442 | 297 | 45,252 | 2,583,224 | 17,766 | 44,681 | 105,935 | 2,873,547 |
| direct-trial | 8 | 300 | 205 | 25,272 | 1,131,444 | 9,008 | 22,529 | 58,069 | 1,250,664 |
| direct-packed | 19 | 441 | 294 | 42,841 | 2,482,550 | 16,993 | 39,364 | 100,870 | 2,761,830 |
| guarded-trial | 9 | 302 | 206 | 25,962 | 1,033,616 | 8,938 | 23,359 | 60,182 | 1,160,175 |
| guarded-packed | 21 | 447 | 296 | 44,158 | 2,486,418 | 17,539 | 41,138 | 104,500 | 2,765,716 |
| prime-reference | 8 | 300 | 205 | 25,463 | 1,045,880 | 8,867 | 22,622 | 58,824 | 1,171,372 |
| prime-count | 20 | 444 | 295 | 43,359 | 2,528,336 | 17,199 | 40,103 | 102,241 | 2,819,775 |
| lower | 10 | 440 | 284 | 42,451 | 1,340,937 | 15,461 | 46,735 | 89,856 | 1,431,431 |
| lower_alt | 10 | 440 | 284 | 42,275 | 1,334,933 | 15,461 | 46,400 | 89,574 | 1,425,064 |
| lower_swap | 13 | 447 | 290 | 44,159 | 1,387,621 | 16,167 | 51,446 | 91,742 | 1,480,384 |
| upper | 10 | 440 | 284 | 42,451 | 1,336,419 | 15,429 | 46,736 | 89,854 | 1,424,159 |
| upper_alt | 10 | 440 | 284 | 42,275 | 1,330,415 | 15,429 | 46,401 | 89,572 | 1,417,792 |
| upper_swap | 13 | 447 | 290 | 44,159 | 1,383,103 | 16,167 | 51,450 | 91,740 | 1,473,112 |
| first_diff | 6 | 415 | 269 | 37,096 | 1,045,589 | 13,014 | 36,982 | 80,050 | 1,117,087 |
| total | 8 | 418 | 272 | 38,188 | 1,010,297 | 12,630 | 39,175 | 81,893 | 1,073,612 |
| export-search | 8 | 418 | 272 | 38,188 | 1,010,297 | 12,630 | 39,175 | 81,893 | 1,073,612 |

To inspect these counts, run `proof bench` on mathematical sources,
read the linked JSON reports in the archive, or check a graph. The
optional `--costs` flag gives a [breakdown by declaration](PROOFS.md#inspect-proof-costs).

```sh
build/bin/blood-oath proof bench math/index.proof --json
build/bin/blood-oath proof bench math/combined.proof --dag --costs --json
build/bin/blood-oath proof replay build/bin/proofs/bisect-split.ogs \
  build/bin/proofs/bisect-split.ogp --dag --json
```

For `combined`, elaboration spent 801,346 ticks: 30,083 on synthesis,
763,028 on conversion and 8,235 on source traversal. Checking spent
961,066 ticks, including 867,436 on conversion. During checking,
`trace_linear` in module 18 spent the most on conversion (100,333 ticks).

For `lower_swap`, conversion accounts for 1,242,317 of 1,387,621 checking
ticks. The `swap_midpoint` declaration alone uses 115,262 of those
conversion ticks. To find the most expensive declaration with `jq`:

```sh
p=build/bin/proofs/lower_swap
build/bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --costs --json |
  jq '[.costs.checking.modules[] | .index as $m | .declarations[] |
       {module: $m, index, name, conversion: .work.conversion_fuel}] | max_by(.conversion)'
```

### Prime counting

The [worked example](OPTIMIZATION.md) uses the `u32` reference with an
entry contract. Its [18 proof files](../release-examples/prime/) contain
1,317 lines of code, including imports, comments and blanks. The first two
modules come from the verifier's library. Much of the checking work
in the eight-line attachment goes into matching the two compiled loops
to the imported agreement theorem.

| `prime-count` proof sources | Modules | Lines of code | Nodes | Blood fuel | Of which conversion |
|---|---|---:|---:|---:|---:|
| `machine` and `loops` | 0–1 | library | 14,939 | 282,164 | 247,296 |
| Factors, bounds and counting | 2–4 | 329 | 7,469 | 347,944 | 277,374 |
| Packed bits, multiples and odd candidates | 5–14 | 766 | 16,137 | 984,534 | 868,976 |
| [`agreement`](../release-examples/prime/agreement.proof) | 15 | 48 | 636 | 81,865 | 77,087 |
| Trial divisors and candidates | 16–17 | 140 | 2,349 | 124,857 | 114,083 |
| [`bounded`](../release-examples/prime/bounded.proof) | 18 | 26 | 370 | 81,963 | 78,633 |
| [`prime_count_efficient`](../release-examples/prime/prime_count_efficient.proof) | 19 | 8 | 1,459 | 625,009 | 604,721 |

`prime-reference` proves [`prime_count_reference`](../release-examples/prime_count_reference.blood)
terminates. `direct-trial` and
`direct-packed` use an `i64` [Blood reference](PRIMES.md) over the
same interval. The `guarded` versions return zero above the interval.
The [mathematical proof](../math/primes.proof) contributes 33 declarations,
3,848 nodes and 176,523 checking ticks to each positive counting proof.
The totals include all dependencies. The last two columns locate the
single declaration with the most conversion work, omitting the digest
suffix from generated names.

| Proof | Blood fuel | Of which conversion | Module | Declaration | Conversion ticks |
|---|---:|---:|---:|---|---:|
| `primes` | 437,839 | 383,781 | 14 | `find_witness` | 47,992 |
| `words` | 380,525 | 337,593 | 11 | `divmod_eq` | 21,301 |
| `trial` | 913,695 | 794,333 | 8 | `entry` | 107,302 |
| `sieve` | 1,089,628 | 945,380 | 11 | `entry` | 115,415 |
| `packed` | 2,235,877 | 1,985,605 | 16 | `entry` | 383,632 |
| `trial-packed` | 2,583,224 | 2,311,000 | 19 | `entry` | 383,632 |
| `direct-trial` | 1,131,444 | 1,000,974 | 7 | `entry` | 362,221 |
| `direct-packed` | 2,482,550 | 2,225,868 | 18 | `entry` | 641,052 |
| `guarded-trial` | 1,033,616 | 905,272 | 8 | `entry` | 226,211 |
| `guarded-packed` | 2,486,418 | 2,227,672 | 20 | `entry` | 522,023 |
| `prime-reference` | 1,045,880 | 919,170 | 7 | `entry` | 280,417 |
| `prime-count` | 2,528,336 | 2,268,170 | 19 | `entry` | 604,721 |

For the mathematical oath, the [trial](../examples/primes/trial.proof)
and [packed](../examples/primes/packed.proof) proofs share the full
interval. The [byte sieve](../examples/primes/sieve.proof) has a smaller
domain. Most of the argument lives in imported files.
The table splits the checking work by graph module, starting after
`machine`, the pinned specification and `loops` (modules 0–2). Lines of code
include imports, comments and blanks. Each proof uses the shared row once.

| Proof sources | Module indices | Lines of code | Nodes | Blood fuel | Of which conversion |
|---|---|---:|---:|---:|---:|
| All: `primes`, `bounds`, `counting` | 3–5 | 329 | 7,469 | 347,944 | 277,374 |
| Trial: `divisors`, `candidates` | 6–7 | 140 | 2,349 | 124,857 | 114,083 |
| Trial: `entry` and `live` | 8 | 6 | 491 | 158,094 | 155,110 |
| Byte sieve: `marks`, `scan`, `crossing`, `row`, `outer` | 6–10 | 315 | 6,353 | 272,491 | 241,669 |
| Byte sieve: `entry` and `live` | 11 | 6 | 1,265 | 186,417 | 178,587 |
| Packed: `words`, `odds`, `odd_count`, `coordinates` | 6–9 | 331 | 7,558 | 284,590 | 240,010 |
| Packed: `marks`, `packed_bits`, `crossing`, `packed_rows` | 10–13 | 252 | 5,289 | 199,494 | 182,364 |
| Packed: `strike`, `odd_loop` | 14–15 | 183 | 3,290 | 500,450 | 446,602 |
| Packed: `entry` and `live` | 16 | 7 | 2,332 | 620,599 | 591,489 |

In the [ordered comparison](PRIMES.md#check-the-full-domain-substitution),
the first six modules are shared. The three trial modules precede the
eleven packed modules. Module 20 proves equality in another 1,433 nodes
and 64,396 ticks, including 56,202 for conversion. To inspect each
declaration, including the conversion work on the reconstructed goals:

```sh
for name in words trial sieve packed trial-packed direct-packed prime-count; do
  p=build/bin/proofs/$name
  build/bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --costs --json |
    jq '.costs.checking.modules[] | .index as $i | .declarations[] |
        [$i, .name, .work.nodes, .work.fuel, .work.conversion_fuel]'
done
```

The [wrong stride](PRIMES.md#the-wrong-stride) gives a 42,444-byte
`OCV2` record and 2,635-byte BIR envelope. Its three-module graph
(206 declarations, 13,969 nodes) uses 397,929 Blood ticks, including
365,083 in conversion, and peaks at 24,626 arena nodes.
[Compiled Lean](../lean/Checks/PrimeTests.lean) checks that graph at
417,306 ticks, refuses it at 417,305 and separately reproduces the
return of 4 at input 6.

The [wrong mask](PRIMES.md#the-wrong-mask) gives a 56,604-byte `OCV2`
record and 2,684-byte BIR envelope. Its five-module graph (242 declarations,
18,338 nodes) uses 497,422 Blood ticks, including 440,190 in conversion,
and peaks at 7,989 arena nodes. Compiled Lean accepts the pointwise graph
at 537,609 ticks, refuses it at 537,608 and reproduces the return of 5
at input 9. The pointwise proof requires 4.

`direct-mask.ocv` reproduces the same error against the signed Blood
reference. Its 80,781 bytes include the entire `direct-trial` graph.
The candidate and reference BIR files occupy 2,684 and 2,110 bytes.
The verifier checks reference termination on the whole interval before
comparing the two actual results at 9.

### Slice counterexamples

Each [OCV3 record](../kernel/RULES.md#structured-counterexamples)
contains a five-module pointwise graph. The fuel columns cover that
graph. Independent validation also observes the failure on the supplied
BIR. The [search](../lean/Checks/SearchTests.lean) and [first-difference](../lean/Checks/DifferenceTests.lean)
tests check the exact Lean fuel and one tick less.

| Record | Nodes | Blood fuel | Lean fuel | OCV3 B | BIR B |
|---|---:|---:|---:|---:|---:|
| tie | 34,334 | 880,014 | 929,983 | 107,749 | 2,517 |
| bounds | 34,279 | 876,450 | 926,322 | 107,545 | 2,800 |
| adjacent | 34,289 | 878,681 | 928,605 | 107,584 | 1,882 |
| first_diff_bug | 34,354 | 884,700 | 934,870 | 107,814 | 1,193 |

<a id="kernel-replay"></a>

## Lean kernel reductions

The [default Lean run](../lean/README.md#certification-coverage) limits
its small checker examples to 4,608 ticks total (nine equations at 512).
The [refusal suite](../lean/Refusal.lean) reserves 512 steps, including
three for the guarded case and four for the opaque index. Ten literal
envelopes and the 31-byte [mixed stream](../lean/Checks/Multisite.lean)
use 7,751 bytes. The caps remain 512 steps and 8,192 bytes.
The [driver](../lean/Verify.lean)
starts each reduction unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

The measured `--external` run included the bounded reductions and all
compiled checks. `nanoda` checked 44 roots and 2,112 declarations with
`Classical.choice` excluded, then 385 roots and 10,024 declarations in
the aggregate. The optional `--full-artifacts` run adds 19 [kernel
reduction units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
The prime and slice programs receive compiled Lean validation in both modes.

## Failure boundaries

- The [core limits](../kernel/RULES.md#ordered-modules) allow 32,768 nodes
  and 2,000,000 checking ticks per module. The [graph limits](../kernel/RULES.md#checked-imports)
  also apply to the aggregate. `combined` exceeds the standalone node
  limit but fits as 27 modules. Each retains the individual allowance.
- The [phase gates](../integration/bench.blood#L19-L49) require at most
  940,000 Blood checking ticks and 16,000 peak nodes for `counter_index`,
  plus 800,000 ticks and 16,650 peak nodes for elaboration. The measured
  elaboration used 758,823 ticks and 15,847 peak nodes. The independent
  Lean gate is 976,000 ticks. For the flattened `primes` module, the
  gates allow 18,500 nodes, 306,000 elaboration ticks and 460,000
  checking ticks. The [linked tests](../integration/prime_tests.blood)
  also pin the exact cost and peak for the six mathematical oath results
  for prime counting, including the two refutations.
- The [whole-process gates](../integration/replay.blood#L12-L23) require
  at most 8,400 nodes, 159,000 ticks, 3,100 peak nodes, 8,800 statement
  bytes and 16,200 proof bytes for either midpoint. `first` and `index`
  have separate bounds. Source and standalone checks must agree on the
  regenerated certificates.
- The [Lean driver](../lean/Verify.lean) checks every distributed pair
  at zero fuel and refuses requests above the public limit. The [module](../lean/Tests.lean)
  and [graph](../lean/Checks/Graph.lean) suites require acceptance at
  the measured cost and refusal one tick below it. A resource refusal
  leaves the program's correctness open.

## Release build

The archive `blood-oath-0.7.0-blood-0.0.24-x86_64-unknown-linux-gnu.tar.gz`
contains 461 regular files and 26 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L502-L511).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three checksum lists.

All 163 files covered by the proof checksums matched the installed
files. All 38 source Replay reports matched the packaged JSON.
`std_store` records the row key for Blood's sealed standard library.
Use the archive checksum to compare the entire distribution.

### Build identities

The [CI workflow](../.github/workflows/verify.yml) pins the Linux x86-64
bootstrap archive. The [source build](../integration/build.blood#L6-L11)
checks the upstream source archive independently. The following SHA-256
values identify the inputs and this local build. Compare a downloaded
release with its own trusted checksum.

| File | SHA-256 |
|---|---|
| Blood Linux x86-64 binary archive | `e17a873659d8efbc8b772a50fdfda5d4caa34918f03d69b7bbc519028aceda94` |
| Blood v0.0.24 source archive | `d0b45f925c7cfda0a01e962b4dc43f0cb86ddc4f083b1c7a436238d7e17ceeab` |
| [Compiler patch](../integration/blood-0.0.24.patch) | `2117eb3156fd7f5f68671ed5dae10c0e0997b90ec81da4c2e60dca6f02bb9a79` |
| [Archive README](OFFLINE.md) | `4025acd1ecd9a592936737bc360affd8ee26504faa1bfadce37e4253630d3656` |
| Blood Oath archive (140,100,450 bytes) | `60bc06d8ddaafa180445cf7986f66d33c5eca5342ef5390153c06f8830a2af86` |
| `bin/blood-oath` (51,307,576 bytes) | `f8d9dd2b8abc274fa1806d4b5bd165aba7275fc6e772ab5b67803b24d0e70c20` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `fc7a08ebfba11e5ddb7a1c1cc2072afcf0da6eb9d22dfbacc65f503622aa1faf` |
| `proofs/LINKED.sha256` | `4f239cad36216730734e34c2c0121cd4c86381c7583fbebf9681aff7d11c2fe2` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and Replay](PROGRESS.md#build-history-and-replay)
for the cache policy.

| Report field | Value |
|---|---|
| `compiler` | `d7629ca9f6f6d7ac95d1b01a425837b353aa94d67f3e890dcd7a135ad0e3c0b5` |
| `compiler_image` | `727ddb7dbc6eba91ec4f3e33c0b261cbf55e205b03453a3deb6e3f1964cfd718` |
| `std_store` | `fe5e1a77eda321bc036505f5ab9aff24a6c9feee0ae7ef079d0757943cf7310d` |
| `store_vintage` | `e480e909ff3ee1f9b5d59b2ac315f2281f30f8afe0da5bac00010e0267188aee` |
