# Offline Check and Replay with Bloath 2027.1.0

Keep the consumer's inputs separately from the producer's delivery.
**Check** accepts a certificate against the consumer's pinned inputs.
**Replay** reconstructs the request from the selected source, linked
images or delivered artifact and repeats the checks.

| Question | Inputs | Command |
|---|---|---|
| Does this certificate close the selected graph? | Reviewed `.oks` and matching `.okp` or `.okc` | `oath-replay --okp1` or `--okc1` |
| Does the selected source still generate this obligation? | Source, entry, mode, pinned inputs and certificate | `bloath replay` |
| Does this input reproduce a violation? | Selected BIR, point, binding and `.ocv` | `oath-replay --ocv` |
| Does the binary implement the selected export? | Target-specific public inputs and delivery | `bloath-e2ev` or an independent [Lean target check](#check-a-delivered-binary) |

## Prepare the tools

Keep `bin/bloath`, its matching `bin/std-store-oath` and the other files
in the Blood distribution together. The distribution includes the pure-Blood
`bin/bloath-e2ev`. An independent Lean build provides `oath-replay`.
Use the 2027.1.0 versions of both distributions.

For a source checkout, prepare the dependencies **before disconnecting**.
The [bootstrap](../integration/build.blood) uses Blood 0.0.30 and installs
the pinned compiler and library sources. From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
bloath --version
(cd lean && lake build oath-replay)
export PATH="$PWD/lean/.lake/build/bin:$PATH"
```

The compiled checker reads the selected files directly. The broader
[independent soundness proofs and verification workflow](../lean/README.md)
have additional build and test dependencies.

## Check a native certificate

The [varint package](../release-examples/ecosystem/varint_len/) contains
a reference loop, a rewrite, their proof inputs and a project lock.
Review the reference and [oath hash](OATHS.md#what-identifies-the-result)
before using this value. From the repository root:

```sh
d=release-examples/ecosystem/varint_len
fn=example.pb_varint_len
approved=32341e1ef7900e8e16235e481dbf9e4bb7a0afb9df91d8ee55ebd6fef62539d2
mkdir varint
for ext in oks okp okc; do
  bloath prove "$d" "$fn" --mode u64 --budget 0 --expect-oath "$approved" \
    --out "varint/entry.$ext" || exit 1
done
```

The suffix selects the output. The `.oks` contains the statement. The
`.okp` and `.okc` are alternative encodings of the certificate. For an
independent Check, reconstruct or approve the statement separately. A
producer can supply a perfectly valid proof of a different obligation.

```sh
oath-replay --okp1 varint/entry.oks varint/entry.okp
oath-replay --okc1 varint/entry.oks varint/entry.okc
```

Both should report `CHECKED` with `residual 0`. The [standalone checker](../lean/README.md#checking-a-program-and-an-edit)
can also take `--fuel N`. A lower limit can cause refusal even when a
certificate is valid at its full cost.

## Replay from source

Use the same `d`, `fn` and `approved` values. Keep `oath.lock` with the
package and pass the certificate to the source consumer:

```sh
bloath replay "$d" "$fn" varint/entry.okp --mode u64 --expect-oath "$approved" --budget 0
bloath replay "$d" "$fn" varint/entry.okc --mode u64 --expect-oath "$approved" --budget 0
```

Bloath reconstructs the two linked entries and the [loop comparison](BRIDGE.md#one-bounded-loop).
`--budget 0` disables search. A fresh proof check still runs. For a JSON
receipt, append `--json` and inspect the target name, `pinned`, `oath_hash`,
`verdict` and `residual`. A different pin or an altered body can invalidate
the certificate.

## Inspect a borrowed read and a string slice

For a borrowed read, inspect the element width, base, index and length.
For a string slice also check both UTF-8 boundaries. The [view rules](BRIDGE.md#immutable-library-entries)
describe these extra obligations. The five [ecosystem packages](../release-examples/ecosystem/)
have scalar inputs. Their certificates establish no view or ownership facts.

### Replay a safety certificate

For the varint rewrite, ask only whether its operations are safe on
admitted inputs. Keep this certificate separate from the comparison:

```sh
src=release-examples/ecosystem/varint_len/varint_len.blood
bloath prove "$src" example.pb_varint_len --safety --out safe.okp
bloath replay "$src" example.pb_varint_len safe.okp --safety --budget 0 --json
bloath emit "$src" example.pb_varint_len --out varint.bir --json
```

The safety check alone leaves the byte count unspecified. [Exporting BIR](SUPPORT.md#export-linked-bir)
runs no proof search. Review any proposed check removal separately against
the selected original and the [exact edit](OPTIMIZATION.md#6-check-the-batch).

## Check the native library exports

For a mathematical result independent of a Blood function, use
[`foundations.proof`](../math/foundations.proof). Generate the statement
and certificate from the reviewed library:

```sh
mkdir library
bloath prove math/foundations.proof --budget 0 --out library/foundations.oks
bloath prove math/foundations.proof --budget 0 --out library/foundations.okc
oath-replay --okc1 library/foundations.oks library/foundations.okc
```

An accepted library theorem still needs a proof connecting it to the
actual implementation before it can justify an edit.

## Use Blood as the reference

For a project source snapshot use [`bloath pin` and `bloath replay`](OATHS.md#review-and-pin-a-snapshot).
For a native Lean scalar comparison, supply both BIR images and the two
qualified entries. The [packet decoder](../release-examples/ecosystem/frame_samples/)
has the byte domain `0:255`. Given a separately prepared native comparison
for that domain and admission witness 4, the command has this form:

```sh
oath-replay --okc1 statements.oks proof.okc \
  --reference ref.bir impl.bir --reference-entry "$ref_entry" --entry "$impl_entry" \
  --domain 0:255 --witness 4 --expect-oath "$native_hash"
```

The native reference oath hash binds the entries, admission witness,
reference image and statement. This route needs its own [native request](../lean/OathKernel/Replay/Pin.lean).
The project's typed comparison and `oath.lock` cannot supply it.

## Replay a counterexample

The [varint counterexample walkthrough](SUPPORT.md#replay-a-counterexample-in-lean)
changes the divisor and reproduces the trap at zero. From its temporary
directory, replay the same point against source:

```sh
bloath replay length.blood example.pb_varint_len zero.ocv --budget 0 --json
```

Expect exit 1 for `REFUTED`. The [native point reader](../lean/OathKernel/Replay/Counter.lean)
also supports scalar and view observations. The consumer fixes the point,
binding and expected observation. A rejected file gives no verdict on the
general claim.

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
oath-replay --wasm "$wasm_pin" "$wasm_bundle"
bloath-e2ev --native-ground "$native_pin" "$native_bundle" --oks1
oath-replay --x64 "$native_pin" "$native_bundle"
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
