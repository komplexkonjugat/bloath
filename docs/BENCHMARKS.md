# Blood Oath 0.7.2 measurements

<a id="repeatable-costs"></a>

**Standalone Check** verifies a Certificate against its statements from an
empty proof environment. **Source Replay** also compiles and links the Blood
source, reconstructs the obligations and runs the admission witness. For
the [pinned sieve](OPTIMIZATION.md), Replay includes both implementations.

| Program | Certificate bytes | Standalone Check | Source Replay | Independent Lean reference checker |
|---|---:|---:|---:|---|
| [Byte midpoint](../examples/midpoint.blood) | 15,218 | 1.628 ms | 166.524 ms | Accepted |
| [First true](../examples/first.blood) | 17,731 | 1.763 ms | 165.055 ms | Accepted |
| [Binary search](../release-examples/search/export.blood) | 81,893 | 5.861 ms | 162.849 ms | Accepted |
| [Trial division](../release-examples/prime_count_reference.blood) | 58,824 | 5.363 ms | 283.761 ms | Accepted |
| [Packed sieve with `oath.lock`](../release-examples/prime/prime_count_efficient.blood) | 102,241 | 11.489 ms | 298.430 ms | Accepted |

We timed the commands in the extracted **0.7.2** archive on logical CPU 10.
Each time is the median wall time of seven fresh processes after one
warm-up, with `env -i PATH=/nonexistent`, `--json` and no evidence cache. The
search and trial division Replays also validate one proposed edit. The
[independent Lean reference checker](../lean/Verify.lean) accepted the
same 24 modules and 35 graphs. Its column reports the standalone verdict.

<a id="reproduce-the-measurements"></a>

To repeat the sieve checks, start in a fresh [extracted archive](OFFLINE.md).
Review the reference and pin it before timing either command:

```sh
bin/blood-oath pin release-examples/prime_count_reference.blood \
  --as example.prime_count_efficient --project release-examples/prime
p=proofs/prime-count
env -i PATH=/nonexistent bin/blood-oath proof replay --dag "$p.ogs" "$p.ogp" --json
env -i PATH=/nonexistent bin/blood-oath replay release-examples/prime \
  example.prime_count_efficient "$p.ogp" --json
```

For the other rows, use these files under `proofs/` and the corresponding
[Source Replay commands](OFFLINE.md). Use `--json` in place of `--dump`.

| Function | Standalone Check inputs | Source Replay |
|---|---|---|
| `midpoint` | `midpoint.ocs midpoint.ocp` | `example.midpoint` in `examples` |
| `first` | `first.ocs first.ocp` | `example.first` in `examples` |
| `binary_search` | `--dag export-search.ogs export-search.ogp` | `--opt-site 0.3.6` |
| `prime_count_reference` | `--dag prime-reference.ogs prime-reference.ogp` | `--opt-site 0.6.2` with the reviewed reference |

## Proof-directed optimization

The symbol sizes and single-site timings below come from the 0.7.0
measurements on Blood 0.0.24.

From `release-examples/` with the reviewed lock above, use a new directory
for each [comparison](OPTIMIZATION.md#compare-the-whole-build):

```sh
blood-oath build prime --release --compare dist-native --explain
blood-oath build prime --target wasm32-unknown-unknown --release --compare dist-wasm
blood-oath build search --release --compare dist-search --explain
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
`blood-oath build --release` on the candidate. All 20 candidates received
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

Linux x86-64, AMD Ryzen 9 9950X3D, Blood 0.0.25
(`427981f4d5a53da52eaa1f70b75170bd23c2de46`), Clang and LLD 21.1.8,
Lean 4.37.1. The [verification report](PROGRESS.md#tested) describes
the independent checks and [reproduction steps](PROGRESS.md#reproduction).
The paired Check and Replay measurements used this local 0.7.2
executable and sealed standard library:

```text
archive SHA-256         327dda6e0388988d0fadb44ea3200e2dfb07f46159ba897dfd8e42619e12eac7
bin/blood-oath SHA-256  87b253b46d71668fd186927fe442b9b47b8315623c79c84f370da244ae0739e2
compiler_image          ed79bf5a85efca2164240ee4eacd20549c3263b515d6b73cf32bfee9ae076823
std_store               2b6ca6c0d7232d69755c9b90667f884a80fe026b55c63f33b4794d0910d0b762
```
