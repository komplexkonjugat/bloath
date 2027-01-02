# Checking a rewrite against a pinned oath

An inline `requires` or `ensures` clause travels with the Blood function.
An **oath** keeps the promise outside the code being changed. The consumer
reviews the reference, the permitted inputs and the required result. The
producer can then change the implementation and proof without changing
what the consumer will accept.

## Direct Blood-reference oaths

How many slots should a hash table allocate for `n` entries? The
[`slots_of` reference](../release-examples/ecosystem/slots_of/reference.blood)
starts at 64 and doubles until the load is at most three quarters:

```blood
@oath
pub fn slots_of(n: u64) -> u64 requires n <= 3_458_764_513_820_540_928 {
    let size: u64 = 64
    while size * 3 < n * 4 { size *= 2 }
    size
}
```

At 48 entries the initial allocation suffices. At 49 it doubles to 128.
The [rewrite](../release-examples/ecosystem/slots_of/slots_of.blood)
returns early through 48. Above 48 it computes `n + (n - 1) / 3`, sets
all bits below the highest set bit and adds one. The intermediate sum
equals `ceil(4*n/3) - 1`. Subtracting one before rounding matters when
the required size is already a power of two.

### Review and pin a snapshot

Run from the repository root. Read the source and inspect its linked Blood
intermediate representation (BIR). `emit` runs no proof search. `--hash-only`
lets you review the oath hash without writing a lock.

```sh
d=release-examples/ecosystem/slots_of
fn=example.slots_of
bloath emit "$d/reference.blood" "$fn" --out slots-ref.bir --json
bloath pin "$d/reference.blood" "$fn" --witness 49 --hash-only --json
```

Check `inputs`, `result`, `domain`, `witness`, `value` and `oath_hash`.
The **admission witness** 49 must return 128. It shows a permitted input
exists. Agreement at 49 alone leaves all other inputs open.

The package already includes a reviewed `oath.lock`. To create a separate
lock from scratch, copy the sources and attachment into a fresh directory.
The package descriptor excludes `reference.blood` from the candidate build.

```sh
project=$(mktemp -d)
cp "$d/"*.blood "$d/slots_of.proof" "$project/"
bloath pin "$d/reference.blood" "$fn" --as "$fn" --project "$project" --witness 49
```

`--as` selects the candidate name and `--project` selects the lock's
directory. A later `pin` can change the baseline. Keep the approved oath
hash separately. The [lock reader](../oath/lock.blood) restores the saved
inputs and checks their integrity. Approval remains a consumer decision.

### What the interval covers

The [unary reference reader](../oath/reference_domain.blood) checks a word
input, a compatible result and inclusive bounds against the linked entry
branches. A signed reference in this profile needs a nonnegative lower
bound. The admission witness defaults to the lower endpoint. Empty
intervals, unsupported predicates and out-of-range witnesses are refused.

Here the upper endpoint is `3 * 2^60`. The final capacity is `2^62`, and
both products in the loop comparison fit in a `u64`. Agreement on that
interval gives no permission to change what an unrestricted caller sees
above it. Both versions keep the same entry guard. See
[export coverage](OPTIMIZATION.md#which-edits-qualify).

## Review the oath

For a project pin, review the saved reference and its source closure.
For a mathematical **oath manifest** (`.oath`), review the selected
definitions and their imports. Ask the same questions in either case:

1. **Domain:** which inputs must work? Can the replacement reject any of them?
2. **Observation:** must it return the exact value, preserve a failure or
   leave an owner unchanged?
3. **Representation:** do intermediate operations and the result fit?
4. **Admission:** which permitted input and result did the consumer check?

## Read the native proofs

Each [ecosystem package](../release-examples/ecosystem/) has an attachment
for the selected entry. A theorem from the [math library](../math/) can
justify a step only when it applies to the reconstructed obligation.

| Attachment | What to look for |
|---|---|
| [`slots_of`](../release-examples/ecosystem/slots_of/slots_of.proof) | The early return and every doubling threshold, including the last permitted allocation |
| [`varint_len`](../release-examples/ecosystem/varint_len/varint_len.proof) | The reference shifts seven bits per iteration and starts at one byte |
| [`ilog`](../release-examples/ecosystem/ilog/ilog.proof) | The reference shifts one bit and returns zero for zero |
| [`frame_samples`](../release-examples/ecosystem/frame_samples/frame_samples.proof) | Equal exits for the branch and lookup implementations over every byte |
| [`value_size`](../release-examples/ecosystem/value_size/value_size.proof) | Twice the count of low-byte bits, independent of every higher bit |

## Check a substitution

After reviewing the capacity reference, use the expected hash for that
snapshot. The following commands select the checked-in project. Substitute
`"$project"` for `"$d"` to check your separately created lock.

```sh
d=release-examples/ecosystem/slots_of
approved=04422eea327ccf0d187207719be8ac53f1eb6459359018d5175d0fd74b300f2e
bloath prove "$d" example.slots_of --mode typed --budget 0 \
  --expect-oath "$approved" --out slots.okp
bloath replay "$d" example.slots_of slots.okp --mode typed \
  --expect-oath "$approved" --budget 0
```

Source Replay reconstructs the comparison and checks the certificate.
A [safety certificate](OFFLINE.md#replay-a-safety-certificate) alone cannot
establish agreement. For a different comparison, follow the
[varint loop](BRIDGE.md#one-bounded-loop) and its [offline Replay](OFFLINE.md#replay-from-source).

## What identifies the result

| Identity | What to keep |
|---|---|
| Project reference oath hash | The model, interface, inclusive interval and exact reference BIR. The admission witness is checked separately. |
| Scalar oath manifest hash | Input and result types, checked domain and result definitions, including relevant dependencies. |
| Native standalone pin | The exact subject, public graph and final request in the consumer's `.oks`. The native role determines how a supplied oath hash is checked. |
| Native Lean reference request | Both entry names, the admission witness, reference image and native statement, bound by the [reference hash](../lean/OathKernel/Replay/Pin.lean). |
| Certificate and program | Keep the exact proof bytes, source closures, linked images and any selected edits or final binaries with the corresponding consumer inputs. |

These identities serve different checks. A project reference digest cannot
stand in for a native Lean reference request hash. Missing inputs or a
refused proof leave `UNKNOWN`.
