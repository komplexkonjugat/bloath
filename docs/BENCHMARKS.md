# Bloath 2027.1.0: benchmarks

The [five ecosystem packages](../release-examples/ecosystem/) each contain
a Blood reference, a replacement, a pinned oath and a proof. Three costs
matter: checking the certificate, reconstructing the comparison from
source and running the compiled function. Measure them separately.

<a id="repeatable-costs"></a>

## Certificate size and proof work

Local run with Bloath 2027.1.0, Blood 0.0.30 and BIR v33 on Linux x86-64.
Each row uses the checked-in project with automatic mode selection.
All five returned `PROVED` with empty residuals on both `prove` and
source Replay. The table gives the final target job's `total` fields.
Ticks measure kernel work, independent of wall time.

| Package | Rows | Ticks | Statement bytes | Certificate bytes (`.okp`) |
|---|---:|---:|---:|---:|
| [`varint_len`](../release-examples/ecosystem/varint_len/) | 36,861 | 39,918 | 49,258 | 270,125 |
| [`slots_of`](../release-examples/ecosystem/slots_of/) | 157,671 | 182,727 | 397,411 | 1,225,467 |
| [`frame_samples`](../release-examples/ecosystem/frame_samples/) | 18,390 | 19,269 | 15,754 | 141,267 |
| [`value_size`](../release-examples/ecosystem/value_size/) | 29,195 | 29,776 | 10,385 | 216,020 |
| [`ilog`](../release-examples/ecosystem/ilog/) | 141,164 | 150,388 | 148,919 | 1,052,727 |

<a id="reproduce-the-measurements"></a>

Run from the repository root with the [matching tools](OFFLINE.md#prepare-the-tools).
Review the [pinned references](OATHS.md#review-the-oath) before measuring:

```sh
set -eu
out=$(mktemp -d)
for name in varint_len slots_of frame_samples value_size ilog; do
  d=release-examples/ecosystem/$name
  bloath prove "$d" --budget 0 --out "$out/$name.okp" --json > "$out/$name.json"
  bloath replay "$d" "$out/$name.okp" --budget 0 --json > "$out/$name-replay.json"
  jq '.targets[0] | {name, verdict, pinned, oath_hash, residual, total: .jobs[-1].total}' \
    "$out/$name.json" "$out/$name-replay.json"
  wc -c "$out/$name.okp"
done
```

Changing the selected mode or statement can change the graph and its
cost. Record the invocation along with each measurement.

## Standalone Check and source Replay

Standalone Check verifies a certificate against an independently selected
statement. Source Replay additionally selects the function, relinks the
program and reconstructs the obligations. For a pinned comparison this
includes the saved reference. See the [paired commands](OFFLINE.md#check-a-native-certificate).

For historical context, the 0.9.1 [index module](../math/index.proof)
measured **23.596 ms for standalone Check and 26.741 ms for source Replay**
on Blood 0.0.30. Each median covered seven fresh processes after one
warm-up, including startup, with verdict caching disabled and
`PATH=/nonexistent`. These are library measurements on the earlier graph.
The table above reports proof work for the current linked programs.

## Workspace linking, refutation and translation

For a source measurement, record whether the compiler database was warm
and whether the project included a lock. For a [varint refutation](SUPPORT.md#replay-a-counterexample-in-lean),
include the time to write the counterexample and linked image. Record
the failing input and confirm it with point Replay.

For [final-binary Replay](../lean/README.md#final-binary-replay), report
the target, route and digest of the installed bytes. Time the check of the
pin and delivery separately from compilation and execution. A refused
translation supplies no checked binary timing.

## Proof-directed optimization

The [execution measurements](../release-examples/ecosystem/README.md)
compare the original algorithms with their source rewrites, called from
Blood with Clang 23 at `-O3`. Speedup is reference time divided by
rewrite time. The proof covers agreement on the pinned domain. The
timings depend on the target and the compiler.

| Function | Reference ns/call | Rewrite ns/call | Speedup |
|---|---:|---:|---:|
| `pb_varint_len` | 5.99 | 1.47 | 4.08x |
| `slots_of` | 8.23 | 2.84 | 2.89x |
| `frame_samples` (earlier lookup layout) | 4.56 | 3.32 | 1.38x |
| `value_size` | 1.30 | 1.23 | 1.06x |
| `ilog` | 1.15 | 1.24 | 0.92x |

LLVM kept the seven-bit loop in `pb_varint_len`. It reduced the single-bit
loop in `ilog` to a leading-zero count, and the rewrite took longer.
The current packed layout for `frame_samples` shares overlapping rows
and has no separate timing.

To isolate the effect of removing runtime checks, hold the source fixed
and use fresh directories for each [build comparison](OPTIMIZATION.md#compare-the-whole-build):

```sh
d=release-examples/ecosystem/frame_samples
bloath build "$d" --release --compare dist-native --explain
bloath build "$d" --release --target wasm32-unknown-unknown --compare dist-wasm
```

Inspect `baseline.so` and `optimized.so`, or `baseline.wasm` and
`optimized.wasm`. The backend can produce identical binaries. The
[single-site check](OPTIMIZATION.md#compare-one-edit-at-a-time) illustrates
a shift that must stay in the inventory even after equivalence succeeds.

## Ecosystem hardening (0.7.3)

The historical Blood 0.0.25 survey covered 60 previously unseen functions
and member declarations from 32 repositories in six batches. With the
function bodies unchanged, seven had safety proofs before their respective
batches and ten after. The other 50 results were `UNKNOWN`. Across the
five batches with counts on both sides, reported open operations fell
from 390 to 332. See [local checks](SUPPORT.md#inspect-local-checks) for
the distinction between an open operation and a remaining proof obligation.

## Ecosystem hardening and optimization (0.7.1)

The historical Blood 0.0.24 survey used a fixed draw of 100 functions
from 36 repositories. Safety `PROVED` counts rose from 0 to 1 to 4 to 7
over four sweeps. The 400 runs included nine timeouts and no crashes.
These surveys measured coverage on different samples. Neither supplies
a success rate for the five selected rewrites.

## Build identities

<a id="kernel-replay"></a>

The local certificate measurements used compiler image
`3070f5e3f60448557bcc1afcdd53eab72b444c46dd5ee2d78defb8607da42c47`
and standard library store
`05003745425984bb0c65427455c0cf0b01b2fbf0060cbbd322a618d5732cf2cd`.
The pinned Blood revision is `c28f09053cb2fdabfd3bd6ee6aa8222ad3614309`.
Record `bloath --version` and the matching build inputs with new results.
Use the release's `.sha256` file to verify a distributed archive. See the
[verification report](PROGRESS.md#tested) for the scope of the checks and
[reproduction steps](PROGRESS.md#reproduction).
