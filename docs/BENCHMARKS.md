# Blood Oath 0.7.1 measurements

<a id="repeatable-costs"></a>

**Standalone Check** verifies a Certificate against its statements from an
empty proof environment. **Source Replay** also compiles and links the Blood
source, reconstructs the obligations and runs the admission witness. For
the [pinned sieve](OPTIMIZATION.md), Replay includes both implementations.

| Program | Certificate bytes | Standalone Check | Source Replay | Independent Lean reference checker |
|---|---:|---:|---:|---|
| [Byte midpoint](../examples/midpoint.blood) | 15,218 | 1.371 ms | 176.957 ms | Accepted |
| [First true](../examples/first.blood) | 17,731 | 1.514 ms | 176.509 ms | Accepted |
| [Binary search](../release-examples/search/export.blood) | 81,893 | 5.700 ms | 172.962 ms | Accepted |
| [Trial division](../release-examples/prime_count_reference.blood) | 58,824 | 5.230 ms | 300.575 ms | Accepted |
| [Packed sieve with `oath.lock`](../release-examples/prime/prime_count_efficient.blood) | 102,241 | 11.422 ms | 317.114 ms | Accepted |

These are the latest local release measurements, from **0.7.0**. Each
time is the median of seven fresh processes after one warm-up, pinned to
logical CPU 10, with `--json` and no evidence cache. The search and trial
division Replays also validate one proposed edit. The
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

## Proof-directed optimization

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

## Build identities

<a id="kernel-replay"></a>

Linux x86-64, AMD Ryzen 9 9950X3D, Blood 0.0.24
(`41b020de0f8213cccfbd1d538d937ca0eb4b9c1a`), Clang and LLD 21.1.8,
Lean 4.37.1. The [verification report](PROGRESS.md#tested) describes
the independent checks and [reproduction steps](PROGRESS.md#reproduction).
The measured release used this executable and sealed standard library:

```text
bin/blood-oath SHA-256  f8d9dd2b8abc274fa1806d4b5bd165aba7275fc6e772ab5b67803b24d0e70c20
compiler_image          727ddb7dbc6eba91ec4f3e33c0b261cbf55e205b03453a3deb6e3f1964cfd718
std_store               fe5e1a77eda321bc036505f5ab9aff24a6c9feee0ae7ef079d0757943cf7310d
```
