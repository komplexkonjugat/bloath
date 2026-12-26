# Blood Oath 0.7.0 measurements

The measurements and build identities below are the 0.6.0 baseline.
They cover the single-export examples. They do not measure project builds.

The [worked example](OPTIMIZATION.md) proves that a packed sieve agrees
with trial division for every input from 0 through 10,000,000. The
certificate is **102,241 bytes**. Standalone Check in Blood took
**12.85 ms**. Full source Replay took **1,866 ms**, including both links,
the proof, the admission witness and validation of the outer-loop edit.
These are [verification times](#whole-process-measurements) on one logical CPU.

The [executable measurements](#proof-directed-optimization) cover two
different reads in the sieve and one in binary search. The selected bounds
check disappeared from all six libraries. Removing the **outer** check
reduced median sieve time in both runs on both targets. Removing the
**inner** check made the native sieve slower in both runs.

See [attachment costs](#attachment-size-and-cost) for proof authoring,
[repeatable costs](#repeatable-costs) for checking work and
[build identities](#build-identities) for the measured archive.

## Reproduce the measurements

We measured local clean builds on Linux x86-64 with an AMD Ryzen 9
9950X3D (16 cores, 32 threads), Blood
0.0.23, Clang and LLD 21.1.8, and Lean 4.37.1. The release executable
was built with `BLOOD_JOBS=8` and `BLOOD_THREADS=8`. Blood and Lean
verification overlapped in separate checkouts. These are local results;
timing and resident memory depend on the machine and other work running
on it. For the source identity, in a clean checkout the 646 tracked
non-Markdown files gave `f2f326677fb67d3b86ca5a2bff842bfe2ac2bc0768c0683a6303125433ca2942`
with `git ls-files --stage -- ':!*.md' | sha256sum`. The distribution
also embeds the [offline guide](#build-identities).

GNU `time` measured the following commands. The first checkout ran the
full Blood workflow, including its own distribution build. The second
built the distribution separately and used the extracted proofs for Lean.
The [optional kernel measurements](#kernel-replay) used a separate clean Lean build.

| Checkout | Command | Elapsed (s) | Peak RSS (KiB) |
|---|---|---:|---:|
| Blood (before the example rename) | `blood run integration/verify.blood` | 695.93 | 9,739,804 |
| Lean | `blood run integration/build.blood -- --dist` | 149.29 | 10,063,008 |
| Lean | `lean --run Verify.lean --external` with proofs and Blood executable | 183.83 | 1,105,372 |

The default Lean run includes the clean build, audit, [bounded kernel examples](#kernel-replay),
compiled checks, BIR validation, differential tests and the [external kernel check](../lean/README.md#independent-kernel-check).
We also checked the extracted archive and the [tile border example](OATHS.md#direct-blood-reference-oaths).
An [offline run](OFFLINE.md#independent-checks) with the same proofs and
no Blood executable took 92.15 seconds, with a peak RSS of 1,094,572 KiB.
All commands exited 0. These timings exclude hosted runner setup and toolchain installation.

Follow the [reproduction steps](PROGRESS.md#reproduction) for the full run.
To repeat just the Blood measurements after a distribution build:

```sh
export BLOOD_JOBS=8 BLOOD_THREADS=8 BLOOD_NO_VERDICT_CACHE=1
blood run integration/bench.blood
blood run integration/replay.blood
```

The [workflow](../.github/workflows/verify.yml) saves `build/bench.jsonl`,
`build/replay.jsonl`, their Markdown summaries and the generated `build/goals/`.
Each workload gets one unrecorded warm-up and seven new processes. Each
column reports its own median. Fresh processes can benefit from the OS
file cache. The drivers enforce work and size limits; timings are descriptive.

## Proof-directed optimization

### Single-site edits (O1)

Each coordinate is `definition.block.instruction` in the original compiled
Blood IR (BIR). Each edit starts from that original. The [Blood validator](../oath/opt_wire.blood)
and [independent Lean reference checker](../lean/README.md#checking-a-program-and-an-edit)
both reconstructed the candidate bytes and checked the whole decoded
program. The fuel columns measure checking the proof of the original
program once. They include its imports. Lines count each named Blood
source file and its final `.proof` attachment, including blanks and comments.

| Program and promise | Blood / attachment lines | Sites, checked separately | Nodes | Blood fuel | Lean fuel |
|---|---:|---|---:|---:|---:|
| [Lower bound](SLICES.md), limited length | 74 / 69 | `0.3.6` load | 42,451 | 1,340,937 | 1,431,431 |
| [Trial division](../examples/primes/trial.blood), mathematical Oath | 14 / 6 | `0.5.2` multiply, `0.9.2` add | 25,350 | 913,695 | 1,026,501 |
| [Packed sieve](../examples/primes/packed.blood), mathematical Oath | 21 / 7 | `0.7.13`, `0.14.17` loads | 40,979 | 2,235,877 | 2,504,497 |
| Sum of squares, direct summation, mathematical Oath | 12 / 30 | `0.3.7` multiply, `0.3.9` add | 19,617 | 584,485 | 699,240 |
| [Tile border](../release-examples/border/frame.blood), mathematical Oath | 7 / 11 | `0.0.2` add, `0.0.6`, `0.0.9` multiply, `0.0.10` subtract | 16,909 | 431,681 | 498,719 |
| Same border, [Blood reference](../release-examples/border/edges.blood) | 7 / 9 | `0.0.6` multiply, `0.0.10` subtract | 18,133 | 448,268 | 515,926 |
| [Exported search](../release-examples/search/export.blood), all represented inputs | 23 / 7 | `0.3.6` load | 38,188 | 1,010,297 | 1,073,612 |
| [Exported sieve](../release-examples/prime/prime_count_efficient.blood), Blood reference | 22 / 8 | `0.8.13`, `0.15.17` loads | 43,359 | 2,528,336 | 2,819,775 |

For the first six rows we checked fresh proofs, source Replay and
zero-budget cache hits. Both checkers refused the unchanged original as
the proposed edit at each of the 13 sites. A damaged cached graph gave
`UNKNOWN`. The sum-of-squares example is an external `i64 → i64` program
on `0..1,000,000`. Its proof covers that interval; requesting an
unrestricted export stops at `coverage`. The same restriction applies
to the length-limited lower-bound proof.

We introduced the tile border after implementing the verifier. Its
[six-line reference](../release-examples/border/edges.blood) counts
`4 * (n + 1)` tiles. The implementation subtracts areas. The two
proofs use the same [38 lines of arithmetic lemmas](../release-examples/border/areas.proof).
The [independent workflow](../.github/workflows/lean.yml) checks both
routes on the same program without any example-specific Lean code.
Both change byte 391 and produce the same subtraction candidate,
SHA-256 `73f60645bc73cc06d7f5290e253ef2f00fa173b073cb00382aa726a1c4f898df`.
The Oath hashes and proof transactions differ.

### Linked libraries (O2)

The last two rows above cover every represented call, including denial
of `prime_count_efficient` inputs above 10,000,000. For each site and target,
we independently built the original using stock Blood 0.0.23 with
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
taskset -c 10 node release-examples/compare.mjs build/comparison --bench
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
| `binary_search` `0.3.6` | x86-64 | 19 | 825, 835 | 66,616 → 65,400 (−1,216) | 133 → 128 (−5) |
| `binary_search` `0.3.6` | wasm32 | 19 | 821, 831 | 2,788 → 2,710 (−78) | 115 → 103 (−12) |
| `prime_count_efficient` `0.8.13` | x86-64 | 29 | 1616, 1626 | 66,744 → 66,680 (−64) | 145 → 140 (−5) |
| `prime_count_efficient` `0.8.13` | wasm32 | 29 | 1612, 1622 | 2,905 → 2,877 (−28) | 168 → 158 (−10) |
| `prime_count_efficient` `0.15.17` | x86-64 | 70 | 2115, 2125 | 66,744 → 66,680 (−64) | 145 → 143 (−2) |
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

We ran the comparison twice in separate builds on CPU 10. Each run
alternated stock-first and edited-first order for four warm-up pairs
and 20 measured pairs per row. All 48 output files matched between
runs. Times are medians in **nanoseconds per batch**. Change is the
difference of the two medians, divided by the stock median for the
percentage. The last column counts pairs in which the edited batch
finished sooner. The raw pairs are in `build/comparison/SITE.json`.

| Run | Site | Target | Stock ns | Edited ns | Change ns | Change | Sooner / 20 |
|---|---|---|---:|---:|---:|---:|---:|
| 1 | `0.3.6` | x86-64 | 23,498,012 | 23,512,332 | +14,320 | +0.06% | 10 |
| 1 | `0.3.6` | wasm32 | 14,565,506 | 14,096,945.5 | −468,560.5 | −3.22% | 20 |
| 1 | `0.8.13` | x86-64 | 31,574,911 | 29,401,540 | −2,173,371 | −6.88% | 19 |
| 1 | `0.8.13` | wasm32 | 43,514,320.5 | 42,137,277.5 | −1,377,043 | −3.16% | 17 |
| 1 | `0.15.17` | x86-64 | 31,238,629 | 32,819,744.5 | +1,581,115.5 | +5.06% | 2 |
| 1 | `0.15.17` | wasm32 | 33,377,625.5 | 32,977,973.5 | −399,652 | −1.20% | 17 |
| 2 | `0.3.6` | x86-64 | 24,494,644 | 25,155,532.5 | +660,888.5 | +2.70% | 10 |
| 2 | `0.3.6` | wasm32 | 14,079,160.5 | 13,846,317.5 | −232,843 | −1.65% | 13 |
| 2 | `0.8.13` | x86-64 | 32,701,240.5 | 30,057,424 | −2,643,816.5 | −8.08% | 18 |
| 2 | `0.8.13` | wasm32 | 35,706,884 | 34,309,726.5 | −1,397,157.5 | −3.91% | 19 |
| 2 | `0.15.17` | x86-64 | 31,386,977.5 | 33,595,187.5 | +2,208,210 | +7.04% | 1 |
| 2 | `0.15.17` | wasm32 | 35,680,979.5 | 35,320,422.5 | −360,557 | −1.01% | 12 |

The stock sieve bytes were identical across sites. Their timings varied
while other verification work ran, especially on WebAssembly in the first
run. Compare within each row. The outer edit finished sooner in 73 of 80
paired batches across both targets and runs. The inner edit was slower
in 37 of 40 native pairs, despite reducing median time on WebAssembly.
The native search split the pairs evenly in both runs.

### Executable identities

These are SHA-256 digests of the linked files. The [independent BIR checks](../lean/README.md#checking-a-program-and-an-edit)
use the corresponding verification and release files. The [execution tests](PROGRESS.md#tested)
cover the exported functions.

| Export | Target | Build | SHA-256 |
|---|---|---|---|
| `binary_search` | x86-64 | stock | `062a4b18f25356e71284afbc8c84c7d3b355b379435b81cb7357dd2630ce2010` |
| `binary_search` | x86-64 | `0.3.6` | `182c45783d78e6aed43ef9bf42eeade2c33e8d37796734bed4d37e09126f781d` |
| `binary_search` | wasm32 | stock | `bc8a113d23d797a5dd9323699e7e161eae5ba492f93295adddf035201c64d1b3` |
| `binary_search` | wasm32 | `0.3.6` | `9cca840e0220383bb9f9b2bd9369c8ddcc1d4d517faad6a23b9cf09e465ae660` |
| `prime_count_efficient` | x86-64 | stock | `b96d430f9d249f76e1e52f667f75ddda052d1b38d780fda74fcc6301969d7512` |
| `prime_count_efficient` | x86-64 | `0.8.13` | `ada7477a6d707846e0a1771ad96e0daedfbf33e47d13653190b844341bb93c31` |
| `prime_count_efficient` | x86-64 | `0.15.17` | `af2a33aa06db64b4bc9acc76cb13a8a839766c326673f74c57351d30787de443` |
| `prime_count_efficient` | wasm32 | stock | `74fa897cd795a5036f25c079d984cabf43c2d843929ad3d93f59b19483028b2e` |
| `prime_count_efficient` | wasm32 | `0.8.13` | `aa336064c5d815d51b55219b51b40883a9e28b34f67344355bb9505d0adb4d01` |
| `prime_count_efficient` | wasm32 | `0.15.17` | `7bb8b03ad88da6e511b87a6cc0117098042737332414f5bdc26a2595a287ad8d` |

<a id="whole-process-replay"></a>

## Whole-process measurements

### Standalone Check and full source Replay

We ran the release `blood-oath` and our independent Lean reference checker
(`oath-replay`) on **identical** statement and certificate files from
the extracted archive. Each standalone Check starts from an empty proof
environment and checks the mathematics without invoking a compiler or
solver. Source Replay recompiles and links the Blood program, rebuilds
the obligations, checks the certificate and runs the admission witness.
Pure mathematical modules and graphs have no Blood program to link.
All timings include startup and exclude independent BIR validation,
Lean elaboration, Lean kernel reductions and `nanoda`.

After one warm-up, seven rounds gave 826 timed standalone processes. We
reversed the order of the commands each round. A small C parent timed
`posix_spawn` through `wait4` with `CLOCK_MONOTONIC`, redirecting stdout
to a file and giving each child only `PATH=/nonexistent`. We checked
status and byte-for-byte agreement with that command's warm-up outside
the timer. The tables give medians of wall time and standalone peak
resident memory separately. Peak RSS from `wait4` can include memory
inherited before `exec`. We pinned the parent and children to logical
CPU 10. Other verification jobs ran concurrently. We repeated the
`prime-reference` and `prime-count` measurements after naming the two
functions. The other rows use the same executables and byte-identical
inputs from the earlier run.

For example, after [verification](PROGRESS.md#reproduction), the two
command pairs are:

```sh
p=build/bin/proofs
env -i PATH=/nonexistent build/bin/blood-oath proof replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
env -i PATH=/nonexistent build/bin/blood-oath proof replay --dag "$p/lower.ogs" "$p/lower.ogp"
env -i PATH=/nonexistent lean/.lake/build/bin/oath-replay --dag "$p/lower.ogs" "$p/lower.ogp"
```

| OCS/OCP | Blood Check ms | Source Replay ms | Independent Lean reference checker ms | Blood MiB | Reference checker MiB |
|---|---:|---:|---:|---:|---:|
| midpoint | 1.671 | 973.186 | 26.837 | 8.77 | 72.92 |
| midpoint_u32 | 1.693 | 954.829 | 26.571 | 8.53 | 73.14 |
| first | 1.826 | 924.211 | 27.711 | 8.76 | 73.09 |
| remaining | 1.932 | 923.394 | 28.023 | 8.70 | 72.88 |
| countdown | 2.825 | 944.255 | 36.401 | 8.96 | 73.13 |
| recede | 3.580 | 959.167 | 39.900 | 8.77 | 73.57 |
| bridge | 1.629 | N/A | 26.261 | 8.55 | 73.04 |
| iteration | 2.336 | N/A | 26.531 | 8.66 | 72.96 |
| flags | 0.766 | N/A | 20.963 | 8.41 | 73.11 |
| halves | 1.143 | N/A | 23.974 | 8.53 | 72.78 |
| unsigned | 1.388 | N/A | 24.748 | 8.63 | 72.77 |
| execution | 1.527 | N/A | 34.235 | 8.73 | 73.19 |
| foundations | 1.076 | N/A | 21.724 | 8.63 | 73.29 |
| paths | 0.718 | N/A | 21.290 | 8.34 | 72.80 |
| sorting | 2.670 | N/A | 32.414 | 9.02 | 72.91 |
| ties | 3.742 | N/A | 32.753 | 8.89 | 72.88 |
| search | 3.607 | N/A | 37.661 | 8.89 | 72.97 |
| access | 4.234 | N/A | 42.421 | 9.23 | 75.23 |
| probes | 5.409 | N/A | 43.715 | 9.20 | 74.95 |
| index | 5.515 | N/A | 49.715 | 9.14 | 77.31 |
| examples | 8.089 | N/A | 50.774 | 9.09 | 77.11 |
| counter_sorts | 2.902 | N/A | 32.968 | 8.84 | 73.07 |
| counter_search | 4.947 | N/A | 44.778 | 9.05 | 75.05 |
| counter_index | 5.806 | N/A | 51.314 | 9.37 | 77.16 |

| OGS/OGP | Blood Check ms | Source Replay ms | Independent Lean reference checker ms | Blood MiB | Reference checker MiB |
|---|---:|---:|---:|---:|---:|
| unsigned | 1.463 | N/A | 25.350 | 9.08 | 73.27 |
| mergesort | 2.093 | N/A | 30.164 | 9.42 | 75.11 |
| index | 6.081 | N/A | 53.144 | 9.96 | 76.79 |
| examples | 5.947 | N/A | 53.318 | 9.80 | 77.29 |
| combined | 7.137 | N/A | 57.100 | 9.96 | 77.33 |
| compute | 4.802 | N/A | 54.305 | 9.43 | 77.07 |
| transfer | 2.701 | N/A | 34.916 | 9.30 | 75.09 |
| views | 6.226 | N/A | 58.038 | 10.00 | 77.33 |
| primes | 3.240 | N/A | 38.443 | 9.46 | 75.21 |
| words | 3.185 | N/A | 35.893 | 9.48 | 75.20 |
| double | 2.529 | 923.845 | 33.401 | 9.43 | 74.94 |
| repeated | 2.945 | 918.664 | 35.858 | 9.45 | 74.93 |
| equiv | 3.191 | 1726.545 | 37.204 | 9.47 | 75.08 |
| bisect | 3.193 | 922.804 | 39.028 | 9.70 | 75.08 |
| split | 3.380 | 936.435 | 39.691 | 9.73 | 75.57 |
| bisect-split | 3.865 | 1723.694 | 41.529 | 9.73 | 75.07 |
| trial | 5.631 | 984.061 | 57.456 | 9.93 | 76.92 |
| sieve | 6.408 | 1020.438 | 63.471 | 9.88 | 76.83 |
| packed | 11.538 | 993.657 | 98.545 | 10.30 | 77.29 |
| trial-packed | 19.040 | 1790.887 | 108.822 | 10.21 | 81.48 |
| direct-trial | 6.346 | 1782.655 | 62.143 | 9.94 | 77.25 |
| direct-packed | 18.735 | 1818.771 | 107.635 | 10.17 | 77.07 |
| guarded-trial | 5.937 | 1874.758 | 60.295 | 9.98 | 77.26 |
| guarded-packed | 18.506 | 1881.305 | 108.006 | 10.38 | 81.30 |
| prime-reference | 5.818 | 1915.901 | 65.487 | 10.23 | 74.63 |
| prime-count | 12.849 | 1866.220 | 114.564 | 10.64 | 74.95 |
| lower | 16.503 | 999.021 | 76.194 | 10.19 | 80.19 |
| lower_alt | 7.911 | 980.930 | 75.131 | 10.00 | 79.14 |
| lower_swap | 8.208 | 1853.199 | 75.273 | 9.82 | 80.99 |
| upper | 8.048 | 1011.240 | 73.097 | 10.21 | 79.09 |
| upper_alt | 8.108 | 1018.069 | 75.051 | 10.25 | 79.03 |
| upper_swap | 8.748 | 1857.983 | 75.106 | 10.27 | 81.22 |
| first_diff | 6.733 | 1014.447 | 63.257 | 9.87 | 77.26 |
| total | 6.605 | 1044.102 | 62.579 | 10.22 | 77.33 |
| export-search | 6.702 | 1000.780 | 64.919 | 10.12 | 77.05 |

### Linked source Replay

The same measurement method with the [archive commands](OFFLINE.md)
and `--json` gave 266 timed Blood processes. Every report matched the
packaged JSON byte for byte. `equiv --replay` links both implementations.
The two `guarded` rows, `prime-reference`, `prime-count`, `total` and
`export-search` include O1 validation at the [packaged sites](OFFLINE.md#inspect-a-proposed-optimization).
The last seven rows include the time to reproduce each counterexample in
Blood's evaluator (`blood.eval`) and require `REFUTED` (exit 1).
All other rows require `PROVED` (exit 0). No evidence cache was supplied.

| Report | Median ms | Range ms | Peak RSS MiB |
|---|---:|---:|---:|
| midpoint | 973.186 | 913.564–1279.314 | 256.48 |
| midpoint_u32 | 954.829 | 903.983–1273.281 | 256.16 |
| first | 924.211 | 901.122–1294.964 | 256.71 |
| remaining | 923.394 | 909.669–1254.096 | 255.80 |
| countdown | 944.255 | 896.007–1325.322 | 257.44 |
| recede | 959.167 | 908.349–1282.197 | 257.48 |
| double | 923.845 | 916.952–1237.223 | 256.32 |
| repeated | 918.664 | 908.705–1028.912 | 257.43 |
| equiv | 1726.545 | 1673.831–1875.090 | 273.75 |
| bisect | 922.804 | 905.886–1005.564 | 256.54 |
| split | 936.435 | 911.030–1031.942 | 257.67 |
| bisect-split | 1723.694 | 1684.555–1879.717 | 274.89 |
| trial | 984.061 | 908.648–1237.053 | 257.82 |
| sieve | 1020.438 | 947.228–1268.484 | 347.94 |
| packed | 993.657 | 929.804–1252.030 | 285.93 |
| trial-packed | 1790.887 | 1680.717–2393.381 | 272.03 |
| direct-trial | 1782.655 | 1727.507–2292.355 | 273.41 |
| direct-packed | 1818.771 | 1775.121–2288.700 | 273.47 |
| guarded-trial | 1874.758 | 1743.124–2274.424 | 272.72 |
| guarded-packed | 1881.305 | 1761.307–2241.734 | 272.45 |
| prime-reference | 1915.901 | 1778.205–2052.788 | 272.93 |
| prime-count | 1866.220 | 1786.794–2082.339 | 272.80 |
| lower | 999.021 | 964.920–1241.297 | 256.65 |
| lower_alt | 980.930 | 962.431–1251.512 | 256.76 |
| lower_swap | 1853.199 | 1793.315–2189.704 | 275.43 |
| upper | 1011.240 | 995.205–1246.552 | 256.63 |
| upper_alt | 1018.069 | 970.042–1231.909 | 256.67 |
| upper_swap | 1857.983 | 1783.125–2247.121 | 264.77 |
| first_diff | 1014.447 | 980.294–1252.362 | 256.69 |
| total | 1044.102 | 978.552–1208.657 | 256.76 |
| export-search | 1000.780 | 962.350–1270.286 | 257.62 |
| stride | 1017.039 | 1003.344–1280.720 | 347.45 |
| mask | 1066.498 | 984.581–1241.312 | 312.87 |
| direct-mask | 1869.486 | 1762.459–2499.936 | 273.50 |
| tie | 1009.011 | 970.042–1249.836 | 256.88 |
| bounds | 1055.845 | 950.070–1228.533 | 256.64 |
| adjacent | 1043.921 | 979.691–1239.865 | 256.82 |
| first_diff_bug | 1020.102 | 954.446–1236.536 | 256.71 |

### Blood regression samples

Separately, the [replay runner](../integration/replay.blood) recorded
**56 samples** during full verification. It measures the Blood CLI with
`--json` from the repository root, checks output against the warm-up
and enforces size and work limits. This run allowed the compiler to use
multiple cores. Proof generation, zero-budget cache
checks and goal comparisons are outside the timer.

| Module | Input | Median ms | Range ms | Peak RSS MiB |
|---|---|---:|---:|---:|
| [midpoint](goals/midpoint.txt) | OCS | 1.464 | 1.422–1.989 | 9.70 |
| midpoint | source | 413.376 | 406.815–428.154 | 368.09 |
| [midpoint_u32](goals/midpoint_u32.txt) | OCS | 1.455 | 1.402–1.514 | 9.57 |
| midpoint_u32 | source | 410.135 | 409.046–430.144 | 367.25 |
| [first](goals/first.txt) | OCS | 1.581 | 1.530–1.701 | 9.68 |
| first | source | 449.834 | 426.405–455.567 | 367.24 |
| [index](../math/index.proof) | OCS | 5.369 | 5.150–5.821 | 10.00 |
| index | source | 7.047 | 6.995–7.743 | 14.04 |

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
| foundations | 0.326 | 0.124 | 0.017 | 0.117 | 0.89 | 11.92 |
| paths | 0.154 | 0.041 | 0.011 | 0.038 | 0.37 | 11.02 |
| sorting | 3.140 | 1.591 | 0.138 | 1.742 | 10.49 | 13.73 |
| search | 4.326 | 2.360 | 0.182 | 2.503 | 12.90 | 14.05 |
| access | 5.328 | 2.941 | 0.210 | 3.142 | 17.07 | 14.57 |
| index | 7.175 | 4.092 | 0.281 | 4.354 | 22.02 | 15.17 |
| counter_index | 7.416 | 4.229 | 0.285 | 4.546 | 22.34 | 15.19 |
| primes | 3.700 | 2.019 | 0.168 | 2.205 | 13.00 | 14.15 |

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

The columns show **explicit → short**. Lines and UTF-8 bytes include
imports, comments and blank lines in the final attachment. Helper files
and the specification stay fixed. The first three rows compare just
`entry` and `live`; the fourth retains the same explicit `swap` theorem
for [substitution](SLICES.md#substitute-a-helper).

| Attachment | Lines | Source bytes | Goal module fuel | Of which conversion | Whole attachment pass fuel |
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
1,317 lines, including imports, comments and blanks. The first two
modules come from the verifier's library. Much of the checking work
in the eight-line attachment goes into matching the two compiled loops
to the imported agreement theorem.

| `prime-count` proof sources | Modules | Lines | Nodes | Blood fuel | Of which conversion |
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

For the mathematical Oath, the [trial](../examples/primes/trial.proof)
and [packed](../examples/primes/packed.proof) proofs share the full
interval. The [byte sieve](../examples/primes/sieve.proof) has a smaller
domain. Most of the argument lives in imported files.
The table splits the checking work by graph module, starting after
`machine`, the pinned specification and `loops` (modules 0–2). Lines
include imports, comments and blanks. Each proof uses the shared row once.

| Proof sources | Module indices | Lines | Nodes | Blood fuel | Of which conversion |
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
The [refusal suite](../lean/Refusal.lean) reserves 505 steps. Ten literal envelopes
use 7,720 bytes. The eight word cases use decoded programs; the optional
run also proves the corresponding byte equations. The separate caps are
512 steps and 8,192 bytes. `Refusal` used 1,105,372 KiB of peak RSS in
the default run. The [driver](../lean/Verify.lean)
starts each reduction unit in a fresh process with `-M 4096` and requires
measured peak RSS below **3,670,016 KiB**.

`--full-artifacts` adds 19 [kernel reduction units](../lean/README.md#real-proofs-by-lean-kernel-reduction).
The clean `lean --run Verify.lean --external --full-artifacts` run with
proofs and the Blood executable took **1,981.57 seconds**. All 20 metered
units passed. `CallContract` had the highest peak RSS at 3,542,132 KiB,
127,884 KiB below the limit. These are the individual peaks in the full run:

| Unit | Peak RSS (KiB) | Unit | Peak RSS (KiB) |
|---|---:|---|---:|
| `Refusal` | 1,111,412 | `CallContract` | 3,542,132 |
| `Replay` | 957,924 | `CallReplay` | 2,958,996 |
| `ChunkReplay` | 955,624 | `PairReplay` | 3,091,172 |
| `LinkReplay` | 957,060 | `CallSemantics` | 2,774,040 |
| `MachineReplay` | 3,144,020 | `CallFaults` | 3,021,556 |
| `KernelReplay` | 3,045,468 | `ViewPrefix` | 3,382,608 |
| `ScalarReplay` | 2,908,992 | `ViewTrace` | 2,597,248 |
| `LoopReplay` | 2,716,180 | `ViewAccess` | 2,680,408 |
| `LoopSemantics` | 2,289,560 | `ViewReplay` | 2,609,976 |
| `FaultReplay` | 2,548,712 | `WordReplay` | 618,120 |

`ViewReplay` checked three segments through declaration 394, leaving
1,076,825 of 2,000,000 ticks. `WordReplay` checked that the eight literal
word programs decode to the programs used by the refusal theorems.
`nanoda` checked **341 roots and 8,956 declarations** by default and
**428 roots and 10,165 declarations** with the optional proofs.

The distributed prime and slice programs receive compiled Lean validation. In a
separate 0.4.0 experiment, kernel reduction of `lower_swap` reached Lean's
memory limit at declaration 434, in the caller proof shared with `lower`.
This experiment is outside the optional suite.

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
  also pin the exact cost and peak for the six mathematical Oath results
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

The archive `blood-oath-0.6.0-blood-0.0.23-x86_64-unknown-linux-gnu.tar.gz`
contains 460 regular files and 26 directories. The build used GNU tar 1.35 and
gzip 1.14 with [normalized metadata](../integration/build.blood#L502-L511).
The [release checks](PROGRESS.md#reproduction) compare the extracted proofs
with the installed pairs and verify all three checksum lists.

The two clean checkouts produced byte-identical archives, including the
sealed store, 38 JSON reports and all 163 files covered by the proof
checksums. `std_store` records the
[row key](https://github.com/anomalyco/blood/blob/v0.0.23/compiler/drive/std_sysroot/model.blood#L212-L233)
for Blood's sealed standard library. Use the archive checksum to compare
the entire distribution.

### Build identities

The [CI workflow](../.github/workflows/verify.yml) pins the Linux x86-64
bootstrap archive. The [source build](../integration/build.blood#L6-L11)
checks the upstream source archive independently. The following SHA-256
values identify the inputs and this local build. Compare a downloaded
release with its own trusted checksum.

| File | SHA-256 |
|---|---|
| Blood Linux x86-64 binary archive | `22bc7b4896607dfc0d69dab91db54416b94367b81646e77d12054f682866ec9a` |
| Blood v0.0.23 source archive | `0c2fd699b09525d0cae2f31167295baea5dd85db3b13fd4337db675c0cb7272c` |
| [Compiler patch](../integration/blood-0.0.23.patch) | `53ea441d690f0473badf3c5b022f26ff2e762bc2811a276eef8f319efb8840fa` |
| [Archive README](OFFLINE.md) | `e2c16f5f4a4a7acacc0c9b099f0cf8f231766161b1927ee35ef01715cf38612b` |
| Blood Oath archive (133,941,831 bytes) | `dd937d9edd91c67f66c53a74353da6992b754097cf021108e82f3d544e759f45` |
| `bin/blood-oath` (48,371,168 bytes) | `6e2b48b1d9eae74343c517342a2e728373c5780a575aced19fee0effddb1ee29` |
| `proofs/SHA256SUMS` | `02a3b4a6c210d0b7f0dd3d8bdf9ec5cf9e746a426454dad38a6fa33758a146e3` |
| `proofs/GRAPHS.sha256` | `fc7a08ebfba11e5ddb7a1c1cc2072afcf0da6eb9d22dfbacc65f503622aa1faf` |
| `proofs/LINKED.sha256` | `3ca42880b183742cebdc7bfb8b208659a408f50e4d2c44c71f568e73592bce91` |
| `build/k0/manifest` (separate CI output) | `4caf2a9178c224a8202599279c246bcfdcf2a009db2bc177bcc588bd1932a585` |

Blood reports the following identities separately. The `compiler` field
describes the compiler stages. Linked subjects bind the actual image and
the matching standard library. See [build history and replay](PROGRESS.md#build-history-and-replay)
for the cross-version checks.

| Report field | Value |
|---|---|
| `compiler` | `9e238857304e1a33e64bae5a5cebf02b5e1a563d8b4be1e36ca285631c4c9cb6` |
| `compiler_image` | `cc0b8a3039b177b0c1eb2a382ef1557780d9c357b2ba6ca21dce580707ada669` |
| `std_store` | `4a7b4d10e8521a1153fdd27d471e458e166ef3b9e7f14ff9afb83fe6c1f795f0` |
| `store_vintage` | `ce5d0f3078a2b946379ae77c2bfd384cce7d0a61c42c5e5d435c86c9df102768` |
