# Proof-directed optimization in Bloath 2027.1.0

Replacing a loop with a different algorithm is **proof-backed rewriting**.
Removing a runtime check whose guard is proved wherever it executes is
**proof-directed optimization**. Both may be useful for the same program.
Checking that the delivered binary implements the selected program is a
third decision: **end-to-end verification**.

## 1. Choose the reference

The [Opus packet reference](../release-examples/ecosystem/frame_samples/reference.blood)
decodes the frame duration from a header byte and returns the sample count
at 48 kHz. The [replacement](../release-examples/ecosystem/frame_samples/frame_samples.blood)
uses packed tables. All 256 input bytes matter, including the headers
that select the longest duration of 2,880 samples.

## 2. Review and pin the oath

Start at the repository root. Inspect the reference without changing
the checked-in lock:

```sh
d=release-examples/ecosystem/frame_samples
fn=example.frame_samples
bloath pin "$d/reference.blood" "$fn" --witness 24 --hash-only --json
```

Header 24 selects 2,880 samples. Check the `u8` domain, `u64` result
and saved reference. Keep the approved oath hash separately. The
[pinning guide](OATHS.md#review-and-pin-a-snapshot) explains how to
create a new lock in a working copy.

## 3. Prove the replacement

Check the [attachment](../release-examples/ecosystem/frame_samples/frame_samples.proof)
against both linked entries. A wrong table constant can give a wrong
answer even when every shift count is in range.

```sh
approved=878fb2d11d6734c77ecffe13601e1ffb1bb5b56f98ae850271126b55584153ea
bloath prove "$d" "$fn" --mode typed --budget 0 --expect-oath "$approved" --out packet.okp
bloath replay "$d" "$fn" packet.okp --mode typed --budget 0 --expect-oath "$approved"
```

## 4. Inspect the original program

To inspect the compiler's input to optimization, export the canonical
linked BIR v33. `bloath emit` works even when the proof is still open or
the program falls outside the supported fragment. It runs no proof search.
Only the separate `prove` command below can return `PROVED`.

```sh
bloath emit "$d" "$fn" --out packet.bir --json
bloath prove "$d" "$fn" --expect-oath "$approved" --explain-opt --json > inventory.json
jq '{verdict, oath_hash, optimization}' inventory.json
```

Require `PROVED` for the intended oath. Inspect the scope, original digest,
locations, operations, proposed replacements and reasons for retaining
checks. A failure at this stage leaves the corresponding edits unauthorized.
The project interface also supports `--explain-opt` on source Replay.

For a supported entry, `bloath prove [PATH] FUNCTION --safety --out FILE.okc`
saves a [replayable safety certificate](OFFLINE.md#replay-a-safety-certificate).
Conditional bounds supplied with `--assume` cannot authorize an edit or
produce a certificate. Even after successful safety Replay, validate each
requested edit against the original program.

## 5. Select the checks

`--opt 0.BLOCK.PC` selects a definition, basic block and instruction in
the current linked program. Use decimal coordinates from the current
inventory. The [site reader](../oath/opt_wire.blood) resolves each site
against the original program. A new compilation may assign different
coordinates even when the arithmetic looks identical.

### Which edits qualify?

| Explicit edit profile | Examples of eligible changes | Necessary proof |
|---|---|---|
| Scalar arithmetic | Checked `i64` addition, subtraction or multiplication to `NoWrap`; checked remainder to `NonZero`; library `u64` subtraction to `NoWrap` | The operation is safe at the selected point on every reaching path |
| Owned byte array | Checked indexed `u8` load or store to a proved access | The index is in range and the access and ownership information match |
| Read-only view | Checked `u32` load or addition to a proved access or `NoWrap` | Read bound or arithmetic bound, with the same source, destination and path |

The explicit inventory retains wrapping operations, already inferred
facts and disabled edits such as division and shifts. A compiler fact
can itself need justification. The set of operations that can be modeled
is larger than the set eligible for this editing interface.

## 6. Check the batch

Repeat `--opt` for distinct sites. Each must match its original operation,
types, operands, source location and ownership data. All selected edits
are then checked together against the original. `--candidate FILE.bir`
supplies an image to compare with the reconstructed edit. Altering other
instructions, redirecting a load or dropping a guard elsewhere changes
the candidate.

The [report](../oath/opt_report.blood) binds the ordered requests, original
and candidate digests and the source proof to the transaction. Inspect
`optimization.o1`, `stage` and `reason`. A validated BIR edit establishes
the selected transformation at the intermediate representation. A public
export also needs coverage for all calls permitted by its interface.

For instance, the [`slots_of` reference](../release-examples/ecosystem/slots_of/reference.blood)
admits `n <= 3 * 2^60`. Both implementations reject larger inputs before
any affected operation. Dropping that guard could leave agreement on the
interval intact while exposing an uncovered path through the export.

## 7. Emit the library

```sh
bloath build "$d" --release --explain -o packet.so
bloath build "$d" --target wasm32-unknown-unknown --release -o packet.wasm
```

### Which functions can the build change?

The [builder](../oath/build_check.blood) selects pinned and reachable
`@oath` entries and follows their calls. A helper in this closure can have
its own proved edits. Unrelated code remains untouched. A complete proof
for one entry cannot be used to remove a check in a different entry.
Unresolved or conditional local checks stay in place.

### Compare the whole build

Use a new directory for each comparison. `--compare` takes the place of
`-o`. Both builds use the same target and compilation flags.

```sh
bloath build "$d" --release --compare dist-native
bloath build "$d" --release --target wasm32-unknown-unknown --compare dist-wasm
```

Compare `baseline.so` with `optimized.so`, or `baseline.wasm` with
`optimized.wasm`. The backend may already remove the same check. Identical
bytes are a valid outcome of a successful build.

### Compare one edit at a time

Inspect the packet decoder's second shift. In the Blood 0.0.30 inventory
the operation is `ShrChecked` at `0.0.25` with reason `shift disabled`.
This is a refusal control. Confirm the location before asking for the edit:

```sh
jq '.optimization.checks[] | select(.operation.before == "ShrChecked")' inventory.json
bloath prove "$d" "$fn" --expect-oath "$approved" --opt 0.0.25 --json > shift.json
jq '{verdict, edit: .optimization.o1, reason: .optimization.reason}' shift.json
```

Expect exit 2: the proof is `PROVED` and the edit is `refused`.
For an eligible site, `--opt-out` writes `original.bir` and `candidate.bir` on successful
publication. For a selected export it also requests the linked comparison.
`--release PATH`, `--symbol EXPORT` and `--target TRIPLE` override the
release choices. Keep the exact files and hashes with the report.

### Require an optimized build in CI

If CI requires a changed executable, check both the command status and
the optimization result. For an eligible request with `--opt-out native`
and a report saved as `edit.json`, test the independently approved oath
hash and the exact installed bytes. The refused shift cannot pass this gate.

```sh
set -eu
jq -e --arg pin "$approved" '
  .verdict == "PROVED" and .oath_hash == $pin and
  .optimization.stage == "complete" and .optimization.applied == true and
  .optimization.release.target == "x86_64-unknown-linux-gnu" and
  .optimization.release.binary_changed == true and
  .optimization.release.optimized.file == "optimized.so"
' edit.json
digest=$(jq -er '.optimization.release.optimized.sha256' edit.json)
printf '%s  native/optimized.so\n' "$digest" | sha256sum -c -
```

`applied` becomes true only after successful publication of different
linked binaries. A digest difference alone says nothing about runtime
or which machine instructions survived. Measure the selected binaries
on the intended workload separately.

## Require a checked translation

An ordinary build stops at the checked program and its build outputs.
`--compare NEW_DIR --release --translation --lto off` additionally captures
the inputs and linked bytes of a supported closed release library. The
capture includes source files. Its translation status is `UNKNOWN`.

For a required final-binary check, prepare each target's reviewed public
inputs and independent delivery. Run in the selected single-export package,
using fresh `checked` output and the four directory paths below:

```sh
bloath build . -o checked --json \
  --require-translation x86_64 "$native_pin" "$native_bundle" \
  --require-translation wasm32 "$wasm_pin" "$wasm_bundle" > result.json
jq -e '.verdict == "BUILT" and .translation.status == "VALIDATED" and
       (.translation.targets | length) == 2 and
       all(.translation.targets[]; .status == "VALIDATED")' result.json
```

Both targets must select the same opted-in export. Omit either request for
a single target and adjust the count. The [build procedure](../oath/ground_build.blood)
uses release optimization with ThinLTO for x86-64 and no LTO for Wasm32.
It checks the source, authority, edits, link and exact installation bytes.
Only after all requested targets succeed does it publish the artifacts
and receipts together. A required translation refusal exits 2.

Keep the route, ABI, artifact hashes and translation receipts. Structural
x86-64 uses `blood_entry`. A structural alternative needs its own successful
check against the same approved inputs. See [offline Replay](OFFLINE.md)
for the pure-Blood `bloath-e2ev` and independent Lean entry points.

## Faulty bitmask

In [`value_size`](../release-examples/ecosystem/value_size/value_size.blood),
changing the mask from `0x10042108421` to `0x10042108420` drops bit zero.
With input `1` the [reference](../release-examples/ecosystem/value_size/reference.blood)
counts one bit and returns two. The altered expression returns zero.
The [comparison tests](../oath/native_showcase_tests.blood) exercise all
256 low bytes with high bits set and reject the changed mask.

Keep the counterexample, selected image and expected result together.
Reproduce the point before calling the result `REFUTED`. If a proof method
only runs out of work or a certificate fails Check, the result is `UNKNOWN`.
