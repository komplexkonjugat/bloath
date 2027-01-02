# Proof-directed optimization in Bloath 2027.1.0

Replacing a loop with a different algorithm is **proof-backed rewriting**.
Removing a runtime check whose guard is proved wherever it executes is
**proof-directed optimization**. Both may be useful for the same program.
Checking that the delivered binary implements the selected program is a
third decision: **end-to-end verification**.

## 1. Choose the reference

The [prime-counting reference](../release-examples/prime_count_reference.blood)
tests candidate divisors. The [replacement](../release-examples/prime/prime_count_efficient.blood)
marks composite odd numbers in a packed array. Both take `n: u32` and
require `n <= 10_000_000`. The promised result counts primes **through**
`n`, including `n` itself if prime. The endpoint and result type matter
to the proof and to the caller.

## 2. Review and pin the oath

Work in a separate copy of [the release examples](../release-examples/).
Run these project commands there. Inspect the first result before writing
the lock with the second command:

```sh
bloath pin prime_count_reference.blood --witness 6 --hash-only --json
bloath pin prime_count_reference.blood --witness 6 \
  --as example.prime_count_efficient --project prime
```

At six the reference must return three. Keep the approved oath hash
outside the producer's output and review `prime/oath.lock` independently.
The [pinning guide](OATHS.md) explains what is covered by the hash.

## 3. Prove the replacement

Before removing any checks, establish agreement on the entire pinned
domain. A local array-bounds proof alone would admit a wrong update mask.
The [prime guide](PRIMES.md) describes the mathematical obligations and
the boundary between reusable lemmas and executable comparisons.

For a smaller runnable native comparison, use
[the varint example](PROOFS.md#attaching-a-proof-to-a-blood-function).
Its `summarize` step proves a recurrence about the selected reference loop;
the final `lanes` step proves the same result for the candidate. A summary
alone never authorizes a rewrite.

## 4. Inspect the original program

To inspect the compiler's input to optimization, export the canonical
linked BIR v33. `bloath emit` works even when the proof is still open or
the program falls outside the supported fragment. It runs no proof search.
Only the separate `prove` command below can return `PROVED`.

```sh
bloath emit prime example.prime_count_efficient --out prime.bir --json
bloath prove prime --explain-opt --json > inventory.json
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
| Scalar arithmetic | Checked `i64` addition, subtraction or multiplication to `NoWrap`; checked remainder to `NonZero` | The operation is safe at the selected point on every reaching path |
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

For instance, an interval proof with upper bound ten million is sufficient
only where that bound holds. An exported function can enforce the same
entry restriction, preserving rejection before any affected instruction.
Dropping the entry guard can leave the interval theorem true and the
export uncovered. In that case expect a coverage refusal.

## 7. Emit the library

```sh
bloath build prime --release --explain -o prime.so
bloath build prime --target wasm32-unknown-unknown --release -o prime.wasm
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
bloath build prime --release --compare dist-native
bloath build prime --release --target wasm32-unknown-unknown --compare dist-wasm
```

Compare `baseline.so` with `optimized.so`, or `baseline.wasm` with
`optimized.wasm`. The backend may already remove the same check. Identical
bytes are a valid outcome of a successful build.

### Compare one edit at a time

For an inventory identifying the outer candidate read as `0.8.13`:

```sh
bloath prove prime --opt 0.8.13 --opt-out outer-native --json > outer.json
jq '.optimization | {stage, reason, applied, checks, release}' outer.json
```

`--opt-out` writes `original.bir` and `candidate.bir` on successful
publication. For a selected export it also requests the linked comparison.
`--release PATH`, `--symbol EXPORT` and `--target TRIPLE` override the
release choices. Keep the exact files and hashes with the report.

### Require an optimized build in CI

The exit code of `prove` describes the proof. If CI requires a changed
executable, also test the optimization result. For the preceding example,
set `approved` to the independently reviewed reference oath hash:

```sh
set -eu
jq -e --arg pin "$approved" '
  .verdict == "PROVED" and .oath_hash == $pin and
  .optimization.stage == "complete" and .optimization.applied == true and
  .optimization.release.target == "x86_64-unknown-linux-gnu" and
  .optimization.release.binary_changed == true and
  .optimization.release.optimized.file == "optimized.so"
' outer.json
digest=$(jq -er '.optimization.release.optimized.sha256' outer.json)
printf '%s  outer-native/optimized.so\n' "$digest" | sha256sum -c -
```

`applied` becomes true only after successful publication of different
linked binaries. A digest difference alone says nothing about runtime
or which machine instructions survived. Measure the selected binaries
on the intended workload separately.

### Binary search

For [the search export](../release-examples/search/export.blood) inspect
the read of `xs[mid]` and the separate `mid + 1` update. The caller needs
`mid < hi <= xs.len` and room for the increment. These bounds hold
independently of sortedness. A [sorted insertion-position proof](SLICES.md#separate-safety-from-sortedness)
has a different domain. Use the all-input safety argument for the export.

```sh
bloath build search --release --explain --compare dist-search
```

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

The [wrong-mask implementation](../examples/primes/mask.blood) demonstrates
why agreement comes first. At `n = 9`, the write should mark nine. Using
the bit for three instead leaves nine unmarked. The allowed input therefore
returns five instead of four. Both bit positions fit in the byte.

Keep the counterexample, selected image and expected result together.
Reproduce the point before calling the result `REFUTED`. If a proof method
only runs out of work or a certificate fails Check, the result is `UNKNOWN`.
