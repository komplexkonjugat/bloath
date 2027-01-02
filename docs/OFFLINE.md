# Offline Check and Replay with Bloath 0.10.0

Keep the consumer's inputs separately from the producer's delivery. A
certificate can be perfectly valid for a different program or promise.
Choose the check according to the question you need to answer:

| Question | Inputs | Command |
|---|---|---|
| Does the certificate close this pinned graph? | Reviewed native `.oks` and matching `.okp` or `.okc` | `oath-replay --native-okp1` or `--native-okc1` |
| Is this still the obligation of the selected Blood source? | Source, entry, mode, any pinned inputs and the certificate | `bloath replay` |
| Do these two linked scalar entries agree on the reference interval? | Both BIR images, entries, interval, admission witness, oath hash and native pair | `oath-replay --native-okc1` with `--reference` |
| Does this input reproduce a violation? | Selected BIR, point, binding and `.ocv` | `oath-replay --native-ocv` |
| Does the delivered binary implement the selected export? | Target-specific public inputs and delivery | `bloath-e2ev` or an independent [Lean target check](#check-a-delivered-binary) |

**Check** accepts a certificate against the consumer's pinned inputs.
**Replay** reconstructs the relevant request from the selected source,
linked images or delivered artifact and repeats the checks. A successful
standalone Check alone cannot identify the intended source.

## Prepare the tools

For the project CLI, keep `bin/bloath`, its matching `bin/std-store-oath`
and the other files in the Blood distribution together. The distribution
also includes the pure-Blood `bin/bloath-e2ev`. An independent Lean build
provides `oath-replay`. Use matching versions for the formats below.

For a source checkout, prepare the dependencies **before disconnecting**.
The [bootstrap](../integration/build.blood) uses Blood 0.0.30 and installs
the pinned compiler and library sources. The [workspace](../workspace.blood)
also includes the native declarative compiler and math library. From the
repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
bloath --version
```

To build the independent checker with the pinned Lean toolchain:

```sh
(cd lean && lake build oath-replay)
export PATH="$PWD/lean/.lake/build/bin:$PATH"
```

The compiled checker reads the selected files directly. The broader
[independent soundness proofs and verification workflow](../lean/README.md)
have additional build and test dependencies.

## Check a native certificate

Use the [ordered midpoint](BRIDGE.md#ordered-mean-contract) in the source
checkout. Save the following headerless text as `mean.proof`:

```text
attach entry { finish by midpoint; }
```

Run from the repository root. `bloath check` reports the proof goals.
Each `bloath prove` invocation writes the file selected by its suffix:

```sh
set -eu
mkdir mean
src=examples/midpoint.blood
bloath check "$src" example.midpoint --mode midpoint --proof mean.proof --json > mean/report.json
for ext in oks okp okc; do
  bloath prove "$src" example.midpoint --mode midpoint --proof mean.proof --out "mean/entry.$ext"
done
```

Review the entry, domain, widened result and both interval bounds. The
`.oks` here is a candidate statement until the consumer has reconstructed
or approved it. Keep the approved copy under consumer control.

* **OKS1** describes the subject, public graph and final request. It can
  contain the linked images. Treat it as program data when distributing it.
* **OKP1** carries the graph streams. The verifier compares the expanded
  public bytes with the pin.
* **OKC1** packages a descriptor and compact streams. The consumer checks
  the descriptor against the pinned job and requires zero permission mask
  and zero residual obligations.

For the report above, take the fuel from the **target** job. A local
goal bill or the search cost measures a different operation.

```sh
ticks=$(jq -er '.targets[0].jobs[] | select(.role == "target") | .total.ticks' mean/report.json)
oath-replay --native-okp1 mean/entry.oks mean/entry.okp --fuel "$ticks"
oath-replay --native-okc1 mean/entry.oks mean/entry.okc --fuel "$ticks"
```

Both invocations check a closed graph. With no `--expect-oath`, Lean
derives the scalar identity from the supplied statement. In that case the
consumer must already trust the selection of `.oks`. To check an externally
approved native identity, append `--expect-oath HASH` **before** `--fuel`.
Use `--views --expect-oath HASH` or `--point --expect-oath HASH` for those
roles. The [identity functions](../lean/OathKernel/Replay/Pin.lean) encode
the role separately.

## Replay from source

```sh
bloath replay "$src" example.midpoint mean/entry.okc --mode midpoint --budget 0
bloath replay "$src" example.midpoint mean/entry.okp --mode midpoint --budget 0
```

Bloath relinks the selected definition and reconstructs the statement from
source. `--budget 0` disables proof search and retains the full certificate
check. Keep the `.okc` or `.okp` suffix so Bloath can select the reader.
If you also supply an attachment, Bloath checks every step in it. A
successful Replay prints `PROVED` and exits zero. Unsupported requests,
mismatched inputs, proof refusals and exhausted limits give `UNKNOWN` and
exit 2.

For the wider case, repeat generation and Replay with `example.midpoint_u32`
and a separate output directory. The goal files linked from the
[bridge](BRIDGE.md#both-linked-midpoints) are projections of the native
reports. To reproduce the fields shown there, run:

```sh
jq '{v, op, scope, targets: [.targets[] | {
  name, mode, roots, goals: [.goals[] | {
    id, vars, given, need, deps, blocked, witness,
    result: (.result | del(.certificate,.bill))
  }], residual, verdict, counterexample
}], exit}' mean/report.json
```

For the flag example, save the [scan attachment](BRIDGE.md#one-bounded-loop)
as `scan.proof` and run:

```sh
bloath check examples/first.blood example.first --mode first --proof scan.proof --json
```

The [singleton example](SUPPORT.md#discover-functions-with-oath) illustrates
an open goal. That check exits 2 and has no target certificate.

## Inspect a borrowed read and a string slice

Save this separate attachment as `exits.proof`:

```text
attach entry { finish by exits; }
```

The [storage tests](../oath/native_storage_tests.blood) compare a guarded
read with a branch that tests the complementary condition. For the `u32`
case, put this definition in `read.blood`:

```blood
namespace aac
@oath priv fn table_entry(table: [u32], index: u64) -> u32 {
    if index < table.len() { return table[index] }; 0
}
```

### Replay a safety certificate

For `read.blood`, the guard must exclude `index == table.len()` before
the read. Save the safety proof as a native `oath_kernel` certificate,
then replay it offline against the same source:

```sh
bloath prove read.blood aac.table_entry --safety --out read.okp
bloath replay read.blood aac.table_entry read.okp --safety --budget 0 --json
```

Use `read.okc` in both commands for the compact format. The consumer
reconstructs the selected entry, linked code, safety obligation and any
pinned oath hash. Replay checks the certificate with zero proof search.
A changed entry or a certificate for a different mode fails Replay.
`--assume` is for conditional inspection only. Bloath refuses to emit a
certificate with it.

To pass the same function to an external Lean tool, run:

```sh
bloath emit read.blood aac.table_entry --out read.bir --json
```

The [Lean decoder](../lean/Oath/BIR/Generic/Decode.lean) reads canonical
linked BIR v33. [Export](SUPPORT.md#export-linked-bir) also works before
the proof succeeds and outside the proof fragment. It runs no proof
search and returns `emitted` on success, with no `PROVED` verdict.

### Compare the two reads

In `branch.blood` keep the same namespace, marker and signature and use
`{ if index >= table.len() { 0 } else { table[index] } }` as the body.

```sh
bloath check branch.blood aac.table_entry --mode typed --reference read.blood --proof exits.proof --json
```

When `index == table.len()` both sides must return zero. Changing `<` to
`<=` makes an invalid read reachable. A string slice has another
requirement. Save this definition as `prefix.blood`:

```blood
namespace widgets
@oath fn rtl_prefix(single: str, end: u64) -> u64
    requires end < single.len() && (single.byte(end) & 192) != 128
{ single[0..end].len() }
```

```sh
bloath check prefix.blood widgets.rtl_prefix --mode contract --proof exits.proof --json
```

In `"é!"`, offset two begins `!`, but offset one points into `é`.
The second clause excludes that continuation byte. With only the length
test the function can fail the UTF-8 boundary check inside the body.

### Replace a byte cursor loop

The [packed-read comparison](../oath/native_packed_tests.blood) has two
results: a big-endian word and the next cursor. Put the loop in `loop.blood`:

```blood
namespace git
@oath fn be(d: [u8], at: u64) -> (u32,u64)
    requires at <= d.len() && d.len() - at >= 4
{
    let word: u32 = 0
    for i in 0..4u64 {
        word = (word << 8) | d[at + i].to_u32()
    }
    (word,at + 4)
}
```

In `packed.blood` keep the entire header including the `requires` clause
and replace the body with:

```blood
{
    let tail = d[at..d.len()]
    (std.bytes.load_u32_be(tail,0),at + 4)
}
```

```sh
bloath check packed.blood git.be --mode typed --reference loop.blood --proof exits.proof --json
```

The first guard makes the subtraction safe. The second justifies all four
reads and the updated cursor. A little-endian load can satisfy the same
span check and still return a different word.

## Check the native library exports

The [example tests](../native-math/example_libs_tests.blood)
write to `OATH_NATIVE_MATH_OUT` when it names an existing directory.
Force the test to run so a cached test result cannot skip the writes.

```sh
mkdir library
OATH_NATIVE_MATH_OUT="$PWD/library" BLOOD_NO_VERDICT_CACHE=1 \
  blood test native-math/example_libs_tests.blood --engine native --show-output
```

There are six exported names: `slices_replace`, `slices_interval`,
`slices_count_inv`, `oaths_bisection`, `oaths_induction` and `border_areas`.
Each includes the native statement and certificate, the fixed consumer
pin and both codec D streams. For example:

```sh
name=library/slices_interval
oath-replay --native-okc1 "$name.oks" "$name.okc"
oath-replay --okc "$name.okc"
```

`--okc` inspects the package on its own and reports frames, ticks,
residuals and compact lengths. To repeat the compact Check with exactly
the reported fuel, extract the tick count:

```sh
bill=$(oath-replay --okc "$name.okc")
ticks=$(printf '%s\n' "$bill" | sed -n 's/^CHECKED .* frames, \([0-9][0-9]*\) ticks, residual 0,.*/\1/p')
test -n "$ticks"
oath-replay --compact "$name.pin" "$name.1" "$name.2" --fuel "$ticks"
```

The expanded public stream must equal the independent `.pin`. Reducing
the fuel by one tick must cause refusal. Omitting `--fuel` uses the
16,000,000 tick cap. No budget can authorize an open residual. The
[prime library](PRIMES.md#check-the-full-domain-substitution) exports
the `.oks` and `.okc` pair through a separate test.

## Use Blood as the reference

For a project source snapshot use [`bloath pin` and `bloath replay`](OATHS.md#review-and-pin-a-snapshot).
For a native Lean comparison, the [reference test](../lean/Checks/NativeReplayGate.lean)
uses a `u8` input, two linked versions of `packet_channels`, the interval
`0:255` and admission witness `4`. With that test's certificate saved as
`proof.okc` and the consumer's native reference oath hash in `approved`,
the invocation is:

```sh
entry=oath_input:example.packet_channels
oath-replay --native-okc1 statements.oks proof.okc \
  --reference ref.bir impl.bir --reference-entry "$entry" --entry "$entry" \
  --domain 0:255 --witness 4 --expect-oath "$approved"
```

This route reads both linked images. The native reference oath hash also
binds the two entry names, admission witness and statement. A project
`oath.lock` alone cannot supply it.

## Replay a counterexample

The [native point reader](../lean/OathKernel/Replay/Counter.lean) checks a
specific observation on the selected image. Use `--native-ocv` and the
consumer's `--entry`, `--platform`, `--binding` and `--point`, followed
by the mode below. These are the inputs used by the native Replay tests:

| Format | Mode and point | Reproduced violation |
|---|---|---|
| OCV1 | `--point '[101]' --contract` | `run_start` violates its postcondition |
| OCV2 | `--point '[4]' --scalar 3` | `packet_channels` returns two |
| OCV3 | `--point '[[9,20,7],1]' --views 21` | `mod_u32_at` returns twenty |

See the [complete OCV1 command](SUPPORT.md#replay-a-counterexample-in-lean).
For a safety counterexample use `trap` in place of the expected scalar
or view value. The point and expected observation must come from the
intended claim. A successful point Replay confirms a violation; a
rejected file gives no verdict on the general claim.

## Check a delivered binary

### Native OKS1 delivery

This profile pins one linked export, with no BIR edits. Use separate
directories for the [consumer pin and the delivery](../e2ev/cli.blood).
Both inventories are exact:

| Directory | Required files |
|---|---|
| Consumer pin | `selection`, `optimized.bir`, `entry.sha256` (32 raw bytes), `statements.oks` |
| Delivery | `entry.wasm` or `entry.so`, plus exactly one of `proof.okp` and `proof.okc` |

`selection` has three lines with a final newline. The first is
`wasm-ground-oks1` or `native-ground-oks1`, the second `wasm` or `x64`
respectively, and the third the selected export symbol. The second line
can also be `bir33` on either target for a BIR-tagged subject. Use the
same choice that was approved in the statement.

With the directories assigned to the variables below, use the matching
target pair. The pure-Blood `--oks1` route checks LLVM output.

```sh
bloath-e2ev --wasm-ground "$wasm_pin" "$wasm_bundle" --oks1
oath-replay --native-wasm "$wasm_pin" "$wasm_bundle"
bloath-e2ev --native-ground "$native_pin" "$native_bundle" --oks1
oath-replay --native-x64 "$native_pin" "$native_bundle"
```

For a structural delivery the Lean modes take `--structural` after the
directories. Optional `--cached` comes next, then `--fuel N`. For Blood,
`--cached` precedes `--oks1`. Cached calls repeat the checks. Each
implementation has its own supported target profiles. Both the
[Blood validator](../e2ev/native_ground.blood) and the [Lean bridge](../lean/OathKernel/Replay/Ground.lean)
compute the delivered digest and reconstruct the final comparison.
Translation and installation checks remain necessary after graph Check.

The [Blood pool format](../e2ev/pool.blood) shares repeated frames for a
single architecture. Packing takes pin and bundle directories. Replay takes
the same ordered pins with **image files**:

```sh
bloath-e2ev --wasm-ground --pack-pool web.okb "$wasm_pin" "$wasm_bundle"
bloath-e2ev --wasm-ground --pool web.okb "$wasm_pin" "$wasm_bundle/entry.wasm"
```

### Full build delivery

The [required translation workflow](OPTIMIZATION.md#require-a-checked-translation)
uses the source and build records too. Use its own `*-ground-v1` directories
without `--oks1`. The delivery repeats the public files byte for byte:

* `selection`, `toolchain`, `installation`, numbered `source.0` and
  subsequent source files, `original.bir`, `edited.bir`, `batch`,
  `release.bir`, `optimized.bir` and the selected image. Wasm also needs
  `baseline.wasm`. A recorded declined image belongs to the structural route.
* Reference mode also pins `oath.lock`, `oath.hash`, `reference.bir` and
  `statements.oks`. The delivery adds `proof.okp`.
* Safety mode adds `safety.plan` and, where needed, `inferred.plan` to
  the delivery. Wasm deliveries also include `digests`.

```sh
bloath-e2ev --native-ground "$build_pin" "$build_bundle"
oath-replay --native-ground "$build_pin" "$build_bundle"
```

Use `--wasm-ground` for the Wasm build layout. Set `OATH_REPLAY` to the
chosen executable to override the builder's default `bloath-e2ev`.
An optional `--sidecar FILE` is a hint checked against fresh decoding.
Preserve the accepted target, route, installation assumptions and bytes.

### Direct BIR comparison

If the consumer already trusts the selected BIR and symbol, the
[pure-Blood CLI](../e2ev/main.blood) also accepts:

```sh
bloath-e2ev wasm32 "$symbol" optimized.bir entry.wasm
bloath-e2ev x86_64 "$symbol" optimized.bir entry.so
```

Use the BIR for the chosen target. This checks the selected translation
only. Source selection, the oath, any edits and the choice of release
image must be established separately. A refused translation leaves
end-to-end verification `UNKNOWN`.
