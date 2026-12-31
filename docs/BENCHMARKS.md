# Bloath 0.9.0: benchmark history

The paired Standalone Check and Source Replay measurements below were collected
on Bloath 0.8.0 with Blood 0.0.28 and BIR v33 (retained here as historical
baseline until fresh 0.9.0 release-archive timings are captured).
See the [verification report](PROGRESS.md#tested) for current 0.9.0 checks.

<a id="repeatable-costs"></a>

**Standalone Check** verifies a Certificate against its statements from an
empty proof environment. **Source Replay** also compiles and links the Blood
source, reconstructs the obligations and runs the admission witness. For
the [pinned sieve](OPTIMIZATION.md), Replay includes both implementations.

| Program | Certificate bytes | Standalone Check | Source Replay | Independent Lean reference checker |
|---|---:|---:|---:|---|
| [Byte midpoint](../examples/midpoint.blood) | 15,218 | 1.918 ms | 132.171 ms | Accepted |
| [First true](../examples/first.blood) | 40,790 | 3.453 ms | 129.817 ms | Accepted |
| [Binary search](../release-examples/search/export.blood) | 81,893 | 6.857 ms | 133.374 ms | Accepted |
| [Trial division](../release-examples/prime_count_reference.blood) | 58,824 | 6.799 ms | 216.400 ms | Accepted |
| [Packed sieve with `oath.lock`](../release-examples/prime/prime_count_efficient.blood) | 102,241 | 13.088 ms | 221.507 ms | Accepted |

We timed the commands in the extracted **0.8.0** archive on logical CPU 10
with `taskset -c 10`. Other verification jobs ran on the same host.
Each time is the median wall time of seven fresh
processes after one warm-up, with only the unpacked `bin/` on `PATH`,
an otherwise empty environment, `--json` and
no evidence cache. We reversed the order of the ten commands on alternate
rounds. All 70 timed runs reproduced the JSON from their respective warm-ups.
The search and trial division Replays also validate one proposed edit each.
The [independent Lean reference checker](../lean/Verify.lean) accepted the
same 24 modules and 35 graphs. Its column reports the standalone verdict.

<a id="reproduce-the-measurements"></a>

To repeat the sieve checks, start in a fresh [extracted archive](OFFLINE.md).
Review the reference and pin it before timing either command:

```sh
bin/bloath pin release-examples/prime_count_reference.blood \
  --as example.prime_count_efficient --project release-examples/prime
p=proofs/prime-count
taskset -c 10 env -i PATH="$PWD/bin" bloath proof replay --dag "$p.ogs" "$p.ogp" --json
taskset -c 10 env -i PATH="$PWD/bin" bloath replay release-examples/prime \
  example.prime_count_efficient "$p.ogp" --json
```

For the other rows, use these files under `proofs/` and the corresponding
[Source Replay commands](OFFLINE.md). Use `--json` in place of `--dump`.

| Function | Standalone Check inputs | Source Replay |
|---|---|---|
| `midpoint` | `midpoint.ocs midpoint.ocp` | `example.midpoint` in `examples` |
| `first` | `first.ocs first.ocp` | `example.first` in `examples` |
| `binary_search` | `--dag export-search.ogs export-search.ogp` | `--opt 0.3.6` |
| `prime_count_reference` | `--dag prime-reference.ogs prime-reference.ogp` | `--opt 0.6.2` with the reviewed reference |

## Workspace linking, refutation and translation

The following measurements also used CPU 10, one warm-up and seven
fresh processes per command. The runs used a warm compiler query
database, with no evidence cache. Every run repeated the warm-up's
output byte for byte. Times include process startup.

| Selected function and operation | Median | Slowest | Result |
|---|---:|---:|---|
| [bloodgate `is_ws`](https://github.com/adonm/bloodgate/blob/38ebc8b/setup.blood#L188), `prove . --json` | 2.041 s | 2.069 s | `PROVED` |
| [Hemoglobin `is_accent`](https://github.com/G-man3207/Hemoglobin/blob/8b44978/engine/font/features.blood#L169), `prove engine --json` | 4.299 s | 4.400 s | Linked; `UNKNOWN` on the `ACCENTS` load |
| [blood-hunt `bounty`](https://github.com/nearbycoder/blood-hunt/blob/843b6cb/game/legends.blood#L36), `refute` with `--emit-bir` | 152.116 ms | 199.647 ms | `REFUTED`: multiplication overflow at `act = 536870912` |
| [blxl `tiny_min_u64`](https://github.com/Kyza/blxl/blob/429149e/jxl/encode/vardct.blood#L216), `oath-replay --wasm-ground` | 36.337 ms | 37.656 ms | `CHECKED`, LLVM `-O3`, WebAssembly |
| Same export, `oath-replay --native-ground` | 29.511 ms | 30.421 ms | `CHECKED`, LLVM `-O3`, Linux x86-64 ELF `ET_DYN` |

For the first two rows, we marked one function with `@oath` in each
workspace and used local Blood 0.0.28 packages for its dependencies.
The times include selecting and linking the function and its transitive
callees, analysis and reporting. Both commands finished within five
seconds on every timed run, including the inconclusive result.

We copied the other two function bodies unchanged into separate packages
and added `@oath`. For `bounty`, we ran `refute bounty.blood example.bounty
--out bounty.ocv --emit-bir --json`. The time includes deterministic
shrinking and writing the Counterexample and BIR. [Standalone `--ocv`](SUPPORT.md#replay-a-counterexample-in-lean)
confirmed the same point separately. The [live acceptance tests](../integration/acceptance_tests.blood)
also require warm linking below five seconds and automatic refutation
below two seconds for each tested family.

We made `tiny_min_u64` public and added `@export("tiny_min_u64")`.
Following the [two-target producer](../lean/Checks/AcceptanceGates.lean),
we used `compose`, two 64-bit arguments, `safety` and an empty edit
batch. The two target timings cover [fresh final-binary Replay](../lean/README.md#final-binary-replay)
of the pin and delivery. Compilation, installation and running the
export are separate. A second candidate,
[bzapfast `granted_fps`](https://github.com/Coobyk/bzapfast/blob/8101be4/blood/src/camera_capture.blood#L160),
returned `UNKNOWN` during Wasm capture with an ambiguous release type or
symbol relocation. It produced no checked Wasm delivery to time.

## Proof-directed optimization

The symbol sizes and single-site timings below come from the 0.7.0
measurements on Blood 0.0.24.

From `release-examples/` with the reviewed lock above, use a new directory
for each [comparison](OPTIMIZATION.md#compare-the-whole-build):

```sh
bloath build prime --release --compare dist-native --explain
bloath build prime --target wasm32-unknown-unknown --release --compare dist-wasm
bloath build search --release --compare dist-search --explain
```

Compare `baseline.so` with `optimized.so`, or `baseline.wasm` with
`optimized.wasm`. Both sides use the same source, target and compiler
settings. `--explain` reports edits in compiler IR. Check the linked
code and measure your workload separately.

- **`prime_count_efficient`.** Removing both read bounds checks and the
  overflow check on `count += 1` reduced the x86-64 symbol from 600 to
  548 bytes, instructions from 145 to 132, calls from 8 to 5 and conditional
  jumps from 16 to 13. The entry guard still rejects 10,000,001. In a
  separate [single-site run](OPTIMIZATION.md#compare-one-edit-at-a-time),
  removing only the outer read check reduced median time for three calls
  at 10,000,000 by 3.92% on x86-64 and 2.75% on WebAssembly.
- **`binary_search`.** The project build can remove the check on `xs[mid]`
  and the overflow check on `mid + 1`. Removing only the bounds check
  reduced the x86-64 instruction count from 137 to 132. A batch of 262,144
  searches took 1.83% longer on x86-64 and 1.41% less time on WebAssembly.
  Single-site timings do not predict the combined result.
- **[Mixed project](../integration/workflow_tests.blood).** With `@oath`
  on `mix.fill` and `mix.root`, bounds / overflow trap calls in LLVM IR
  fell from 3 / 1 to 1 / 0 in `mix.fill` and from 0 / 2 to 0 / 1 in the
  transitive helper `mix.leaf`. The unrelated `mix.run` kept all 4 / 1.
  With no markers or pins, all three kept their stock counts.

## Ecosystem hardening (0.7.3)

We drew **60 previously unseen functions and member declarations** from
**32 repositories** in six batches of ten. Each batch used Blood 0.0.25.
We marked the selected declaration with `@oath` and updated toolchain
pins and dependency locks as needed in isolated copies. Function bodies
stayed unchanged. We ran `prove` on each batch before and after its
own changes. Each subsequent batch started with the previous fixes.
The arrows show the change within each batch.

| Pull request | `PROVED` out of 10 | Open operations | What changed |
|---|---:|---:|---|
| [#65](https://github.com/komplexkonjugat/bloath/pull/65) | 1 → 2 | First recorded: 44 | `Tool.output_path` gained a proof for a borrowed enum match. `build_http_request` listed all nine open calls. |
| [#66](https://github.com/komplexkonjugat/bloath/pull/66) | 2 → 2 | 57 → 54 | The checker handled three integer-to-float conversions in `Profile.gun` and reported four SIMD spans in `pk_add_pair`. |
| [#67](https://github.com/komplexkonjugat/bloath/pull/67) | 1 → 2 | 37 → 36 | `srv_state` gained a proof for a fieldless `Copy` match. Two other functions reported four bounds in `stock_only`. |
| [#68](https://github.com/komplexkonjugat/bloath/pull/68) | 0 → 0 | 136 → 128 | Only `cos` stayed unmodeled in `goertzel_power`. A call in `build_response_object_json` exposed the bound on `b.completed_items[i]`. |
| [#69](https://github.com/komplexkonjugat/bloath/pull/69) | 1 → 2 | 103 → 61 | `dart_max` gained a proof. `block_cost` went from 77 open operations to 40, including three SIMD loads. |
| [#70](https://github.com/komplexkonjugat/bloath/pull/70) | 2 → 2 | 57 → 53 | `structs.total` gained a loop index proof but still needs two overflow proofs. `invoice.wrap` now reports the range of `text[para_start..i]`. |

**Seven functions had safety proofs before their batch and ten after.**
Nine of the ten were guard-free. In `jxl.jxt_icc_is_cmyk`, Bloath
independently proved four index bounds that Blood had already inferred.
No additional executable checks were removed. The other 50 results were
`UNKNOWN`, including six unsupported member declarations and one project
missing a dependency. The 120 `prove` and 80 `goals` invocations completed
with **zero crashes and zero timeouts**.

The first batch introduced [`open_sites`](SUPPORT.md#inspect-local-checks),
which lists each occurrence of an unmodeled operation. In the five batches
with counts on both sides, the total fell from **390 to 332**. In the
updated reports for all six batches, 372 of 376 occurrences had a file,
line, column and source expression. Four compiler-generated traps had no
source line.

An operation can appear in both `open_sites` and `remaining`. The latter
lists the checks that still need proofs. Its total rose from 40 to 46
across the 60 selections as the reports exposed four SIMD spans, one
index in an argument passed by place and one slice range.

## Ecosystem hardening and optimization (0.7.1)

### Unchanged function bodies

We drew 100 functions from 36 repositories in the Blood 0.0.24 ecosystem
and kept the draw fixed for four sweeps. We added only `@oath` to select
each function. Safety `PROVED` counts rose from **0 to 1 to 4 to 7**.
The final seven were all from third-party code:
`#015 ChannelRouter.new`, `#017 apply_edit`, `#020 xorshift_next`,
`#036 Decoder.set_box_buffer`, `#059 parse_version`, `#079 Shape.of`
and `#097 history_allowed`. The verifier silently missed six markers in
the first sweep and none in the last. Each unsupported placement now gets
an explicit diagnostic. Across 400 runs there were
**zero crashes** and nine timeouts, two in the final sweep.

Ten data and string operations went from at least one unmodeled report
to zero: `MakeEnum`, `ExtractEnumTag`, `ExtractEnumField`, `MakeStruct`,
`MakeTuple`, `ExtractField`, `StrConst`, `StrLen`, `StrEq` and `StrByte`.
`LoadConstDef` fell from 18 functions to one (`#008`), and `Const` from
15 to one (`#019`). These counts use the first 12 unmodeled names recorded
per function. See [local safety limits](SUPPORT.md#inspect-local-checks).

### Native execution on 20 selected workloads

We compared stock `blood build --release` on each original with
`bloath build --release` on the candidate. All 20 candidates received
`PROVED` in safety mode. The verifier independently confirmed **84**
reads already inferred by Blood and made **zero BIR edits**. These
measurements include source changes and build differences. Three pairs
kept the original body as a control (`#015`, `#020`, `#036`); their
ratios ranged from 0.999x to 1.028x.

The 17 rewrites passed **3,560,288 differential comparisons** on their
tested domains. For example, `#014 pinch_value` used finite floats.
Safety proofs cover the reported checks. The experiment establishes
no formal equivalence to a pinned reference.

We ran one binary at a time on logical CPU 2 with the machine otherwise
idle. Each binary had one warm-up and seven timed runs, alternating
between the two builds. Checksums matched in **280/280** measured runs.
Speedup is the original median time per call divided by the candidate
median. Across the 20 pairs the geometric mean
was **1.497x**, the median **1.121x** and the range **0.781x to 33.649x**.
Twelve were faster (at least 1.05x), six were flat (between 0.95x and
1.05x) and two were slower (at most 0.95x).

| Function | Source change | Original ns/call | Candidate ns/call | Speedup |
|---|---|---:|---:|---:|
| `#018 tok_class` | Replace two temporary vectors and 54 pushes with byte tests | 77.2141 | 2.2947 | 33.649x |
| `#080 starts_with_tag` | Scan ASCII without allocating strings | 21.5213 | 6.2840 | 3.425x |
| `#068 glyph_width` | Use a 512-entry lookup | 4.1371 | 1.6264 | 2.544x |
| `#013 RRect.inflate` | Specialize the radius clamp | 3.1175 | 1.3589 | 2.294x |
| `#017 apply_edit` | Avoid cloning fields that will be overwritten | 109.7493 | 65.6852 | 1.671x |
| `#016 tagged_origin` | Check the length once and construct the record directly | 0.7855 | 0.8830 | 0.890x |
| `#031 named` | Dispatch on UTF-8 byte length | 6.1761 | 7.9117 | 0.781x |

Three rewrites return fallback values on inputs where the original can trap:

- `#016 tagged_origin` returns a zeroed record for fewer than 16 bytes
  where the original traps.
- `#044 layout` returns six zeros if any argument is at least 2³⁰.
  The original can overflow or return valid offsets on those inputs.
- `#049` (a substring-search helper) returns `None` when adding a nonempty pattern's
  length to the start index would overflow. The original traps. Tests
  used a corrected forward scan for this case.

## Build identities

<a id="kernel-replay"></a>

Linux x86-64, AMD Ryzen 9 9950X3D, Blood 0.0.28
(`c3b7430d145ebedb7248e0b92a86780d14c8c211`), Clang and LLD 21.1.8,
Lean 4.37.1. The [verification report](PROGRESS.md#tested) describes
the independent checks and [reproduction steps](PROGRESS.md#reproduction).
The paired Check and Replay measurements used a local 0.8.0 build
from before the executable was renamed to `bin/bloath`. These hashes
identify the measured build. Use the `.sha256` file shipped with each
release to verify its archive.

```text
archive SHA-256         622e28b0e1ca81f8b84e13ea1d400a806bdd6a70259e0bdb2651ecba2cd81a49
executable SHA-256      da278083afb3c856e2d90dafbf22b4cd90c784e67559bb5c6fd5e9b3350b9094
compiler_image          b35107ea447267661616c6ca42fd73fe98b17db363cf24906401042ccdc987de
std_store               93a71bb638c57845faca8c900d32955386e4bb83e98f18bd42f35e7129e6d4fe
```
