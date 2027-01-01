# Verifying read-only slices

What should a search for `1` in `[1,1]` return? A lower bound gives `0`.
An upper bound gives `2`. Both positions are safe, and the difference
between the [two loops](../examples/binary_search.blood) is one `=`.
This example checks **which** position each function returns, then
replaces the midpoint helper without changing either answer.

Run the Bash examples from the repository root after
[building](../README.md#get-started). Put `build/bin` on `PATH`. For
ready-made certificates see the [offline guide](OFFLINE.md#search-and-compare-immutable-slices).

## Separate safety from sortedness

An **oath** pins the search specification outside the implementation.
The [lower-bound oath manifest](../examples/slices/lower.oath) selects an entry,
an optional scalar callee, a typed admission witness and four independently reviewed
definitions in [search.proof](../examples/slices/search.proof):

```json
{
  "version": 2, "mode": "slices", "model": "oath-bir-v4",
  "target": "example.binary_search", "callee": "example.midpoint_u32",
  "inputs": ["[u32]", "u32"], "result": "u32", "witness": [[1,1],1],
  "spec": "search.proof", "domain": "Domain", "limit": "Limit",
  "condition": "Sorted", "function": "Lower"
}
```

| Selection | Type | Promise in this example |
|---|---|---|
| `domain` | `Bool` | On every represented input with `xs.len < 2³²`, terminate normally, with every read, call and arithmetic operation justified. |
| `limit` | `Nat` | Throughout that domain, return `r ≤ xs.len`. |
| `condition` | `Bool` | When `xs` is nondecreasing, also require exact agreement with the reference. |
| `function` | `Nat` | Count the initial elements `< key` for `Lower`, or `≤ key` for `Upper`. |

`live` requires one input meeting **both** the domain and the condition,
with a normal return. This prevents a vacuous exactness guarantee. On
unsorted input only safety and the bound apply. For example, on
`[4294967295,0,1]` with key `1` both linear counts are zero, while
binary search returns `2` and `3` respectively.

The strict [oath manifest reader](../oath/view_inputs.blood) takes UTF-8 JSON
up to 16 KiB, with exactly the fields above. Use one to 64 arguments,
including at least one `[u32]` or `[u32;N]`. Other inputs and the single
result can be `u32` or `u64`. Each definition takes the inputs in order:
`List<Nat>` for a view, `Nat` for a word. The consumer adds representation
checks for every element, each `u64` length, each static dimension and
each scalar width. An admission witness is a JSON argument list, with one nested
array per view. Choose a small input: each element adds a constructor
to the quoted list, which must fit the [term limits](../kernel/RULES.md).
These limits apply to that concrete input. The proof still quantifies
over every represented input in the domain.

```bash
s=examples/slices
bloath oath "$s/lower.oath" --json
bloath oath "$s/upper.oath" --json
lower=e2f97561d8973c6952f9a20692ecd5ca0c33c71eb5010f6ee27210aa027b186a
upper=ca544049c2e974f3fc559341e556e00c30a035a77e95c250be79cf557eac3fc0
```

Review the candidate oath hashes before keeping them in your own policy.
The [oath hash](../oath/view_oath.blood) binds the model, representation,
observation rules, library pin, input and result types, and the transparent
dependencies of all four definitions. The target and callee belong to
the implementation. The certificate binds the admission witness separately.

## Reuse a scalar proof

First prove the `u32` midpoint once. Generate the caller template and
inspect the scalar obligations separately:

```bash
bloath prove examples example.midpoint_u32 --out build/midpoint_u32.okp
search=(prove examples example.binary_search --oath "$s/lower.oath" --expect-oath "$lower")
bloath "${search[@]}" --dump-obligations
bloath "${search[@]}" --dump-obligations --dump-callee
bloath "${search[@]}" --proof "$s/lower.proof" --callee-proof build/midpoint_u32.okp \
  --budget 0 --emit-bir --out build/lower.okp --cache build/cache
bloath replay examples example.binary_search build/lower.okp \
  --oath "$s/lower.oath" --expect-oath "$lower"
bloath "${search[@]}" --cache build/cache --budget 0 --json
bloath prove examples example.upper_bound --oath "$s/upper.oath" --expect-oath "$upper" \
  --proof "$s/upper.proof" --callee-proof build/midpoint_u32.okp \
  --budget 0 --emit-bir --out build/upper.okp
```

`--callee-proof` accepts the scalar `.okp` with its sibling `.oks`, or a
portable `.proof` attachment. With no supplied leaf proof, fresh generation
needs enough search budget to construct one. A closed graph already
carries the scalar declarations, proof terms and exact run. Replay
relinks the real definition, reconstructs all statements and rechecks the
graph, including on a cache hit.

The [lower](../examples/slices/lower.proof) and [upper](../examples/slices/upper.proof)
attachments prove `entry` and `live` for any scalar run satisfying the
full [midpoint contract](BRIDGE.md#both-linked-midpoints). A caller proof
must establish `lo < hi` and both word bounds at each invocation. The
[interval proof](../examples/slices/interval.proof) maintains
`lo ≤ hi ≤ xs.len` and decreases `hi - lo`. The midpoint is in `[lo,hi)`,
so the read is valid and `mid + 1` fits. On sorted input the
[partition lemmas](../examples/slices/ranges.proof) keep the linear
position between `lo` and `hi`, inclusive. When they meet, that is the
only remaining answer.

## Prove safety for every represented length

The insertion-position oath limits `xs.len` to `2³²−1`. A native caller
can pass a longer slice. For the [unrestricted export](OPTIMIZATION.md#binary-search)
we need a separate proof. The search starts with `hi = xs.len.to_u32()`.
Even when that conversion drops high bits, `hi ≤ xs.len`. The
[safety proof](../examples/slices/safety.proof) uses this inequality and
the same decreasing interval as the insertion-position proof.

```sh
bloath prove examples example.binary_search --proof "$s/total.proof" \
  --callee-proof build/midpoint_u32.okp --budget 0 --out build/total.okp
bloath replay examples example.binary_search build/total.okp --json
```

This proves normal termination and safe reads for all represented inputs.
The insertion-position guarantee retains the length and sortedness
conditions of the original oath. To check an edit, use the
[`@oath` export](../release-examples/search/export.blood) and its
[sibling attachment](../release-examples/search/binary_search.proof):

```sh
bloath prove release-examples/search --opt 0.3.6 --out build/export-search.okp
bloath replay release-examples/search example.binary_search build/export-search.okp \
  --opt 0.3.6 --json
```

The edit preserves the original result, including on unsorted inputs.
To emit the library, add `--opt-out NEW_DIR` to the `prove` command.

## Substitute a helper

The [alternative midpoint](../examples/binary_search.blood#L27-L29)
adds `lo` on the right. Its [proof](../examples/slices/midpoint_alt.proof)
uses commutativity to establish the same widened average. Reuse the
caller attachment unchanged:

```bash
bloath prove examples example.binary_search_alt --oath "$s/lower_alt.oath" \
  --expect-oath "$lower" --proof "$s/lower.proof" --callee-proof "$s/midpoint_alt.proof" \
  --budget 0 --emit-bir --out build/lower_alt.okp
swap=(equiv examples example.binary_search examples example.binary_search_alt
      --oath "$s/lower.oath" --right-oath "$s/lower_alt.oath" --expect-oath "$lower")
bloath "${swap[@]}" --left-proof build/lower.okp --right-proof build/lower_alt.okp \
  --budget 0 --out build/lower_swap.okp --cache build/cache
bloath "${swap[@]}" --replay build/lower_swap.okp
bloath "${swap[@]}" --cache build/cache --budget 0 --json
```

Slice `equiv` currently compares the same caller with one scalar leaf on
each side. It requires the same caller frame after definition and type
relocation. The two closed proofs by themselves allow different results
on unsorted input. The additional `swap` theorem proves `EqualRuns`
throughout the **safety domain**. The [replacement proof](../examples/slices/replace.proof)
uses the unique midpoint at each successful call and induction over
finite visits. The final graph binds the two implementations in order.

## Compare two slices

[`first_diff`](../examples/first_diff.blood) returns the first unequal
index, or the shorter length when the two slices agree that far. The
[oath manifest](../examples/slices/first_diff.oath) sets `"callee": ""`.
Only the **shorter** length has to fit `u32`. The
[specification](../examples/slices/prefix.proof) compares list heads
recursively. The [proof](../examples/slices/suffix.proof) relates the
loop counter `i` to the remaining common prefix:

```text
i ≤ min(length(a), length(b))
i + common(drop(i,a), drop(i,b)) = common(a,b)
```

Each continuing visit consumes one matching pair, strictly decreasing
the remaining prefix length. Both subscript guards are checked separately.

```bash
diff=c001adb20b1ff99760ffd1dd9e62c77f3f16b05cb16c5654c4ddcca2c663dabe
bloath prove examples example.first_diff --oath "$s/first_diff.oath" \
  --expect-oath "$diff" --proof "$s/first_diff.proof" --budget 0 \
  --emit-bir --out build/first_diff.okp
bloath replay examples example.first_diff build/first_diff.okp \
  --oath "$s/first_diff.oath" --expect-oath "$diff"
```

## Count matches in arbitrary order

[`audit.count_lt`](../examples/slices/count_lt.blood) visits **every**
element, including those after the first failed comparison. For any key
and length fitting `u32`, its [reference](../examples/slices/tally.proof)
is `length(filter(x => x < key, xs))`. The exactness condition is always
true. The [invariant](../examples/slices/count_inv.proof) maintains
`hits ≤ i ≤ xs.len` and `hits + CountLT(drop(i,xs),key) = CountLT(xs,key)`.
The length of the unexamined suffix decreases on both paths.

```bash
s=examples/slices
count=7a8258e0a9b111db0fd5d595e34868de49f19aafd1c4086604ad71e54cccf402
bloath prove "$s/count_lt.blood" audit.count_lt --oath "$s/count_lt.oath" \
  --expect-oath "$count" --proof "$s/count_lt_short.proof" --budget 0 \
  --out build/count_lt.okp --costs --json > build/count_lt.json
bloath replay "$s/count_lt.blood" audit.count_lt build/count_lt.okp \
  --oath "$s/count_lt.oath" --expect-oath "$count"
```

Compare the [13-line attachment](../examples/slices/count_lt_short.proof)
with the [explicit statements](../examples/slices/count_lt.proof). Use
[`--costs`](PROOFS.md#inspect-proof-costs) to compare the checking work.
The [Blood source](../examples/slices/count_lt.blood) also contains a
`<=` variant. This command exits 1: the
[pointwise proof](../examples/slices/count_lt_bug.proof) establishes
`1`, while the loop returns `3`.

```bash
bloath prove "$s/count_lt.blood" audit.count_lt_bug --oath "$s/count_lt_bug.oath" \
  --expect-oath "$count" --proof "$s/count_lt_bug.proof" --budget 0 \
  --counterexample '[[2,1,2],2]:1' --out build/count_lt_bug.ocv
```

## Refute a slice implementation

The point syntax is a JSON argument list followed by `:EXPECTED` or
`:trap`. Quote it to protect the brackets from the shell. These two
commands each print `REFUTED` and exit **1**:

```bash
bloath prove examples example.first_diff_bug --oath "$s/first_diff_bug.oath" \
  --expect-oath "$diff" --counterexample '[[1,3],[1,2]]:1' \
  --proof "$s/first_diff_bug.proof" --emit-bir --out build/first_diff_bug.ocv
bloath replay examples example.first_diff_bug build/first_diff_bug.ocv \
  --oath "$s/first_diff_bug.oath" --expect-oath "$diff" --json
```

The bug tests `<` in place of `!=` and returns `2` after missing `3 > 2`.
The [pointwise proof](../examples/slices/first_diff_bug.proof) establishes
the safety domain, exactness condition and expected value `1`. For a trap,
prove just the safety domain. The model and `blood.eval` must agree on
the outcome. The [OCV3 record](../kernel/RULES.md)
preserves the argument types, boundaries and order. In JSON, inspect
`structured.inputs` and `structured.values`.

| Selected oath manifest and attachment | Target | Point | Observation |
|---|---|---|---|
| [tie](../examples/slices/tie.oath) · [proof](../examples/slices/tie.proof) | `example.upper_bound` | `[[1,1],1]:0` | Returns `2` under the lower-bound oath |
| [bounds](../examples/slices/bounds.oath) · [proof](../examples/slices/bounds.proof) | `example.missing_bounds` | `[[],0]:trap` | `xs[0]` on an empty slice |
| [adjacent](../examples/slices/adjacent.oath) · [proof](../examples/slices/adjacent.proof) | `example.binary_search_adjacent` | `[[1,1],1]:trap` | First call `(0,2)` violates `hi - lo == 1` |

All three use `--expect-oath "$lower"`. Recheck these OCV3 records with
`bloath replay` as above. A failed attempt at a positive proof is `UNKNOWN`
until an actual violation is confirmed. See the
[BIR bridge](BRIDGE.md#immutable-library-entries) for the supported
operations and the [Lean checks](../lean/README.md#immutable-views-and-calls)
for independent validation of positive proofs.

## Write another slice proof

For a small example without a loop, see [`pick`](../lean/Checks/views/mixed.blood).
It takes a fixed array, a `u64` index, a slice and a fallback word.
Its [proof](../lean/Checks/views/mixed.proof) uses the array dimension to
justify `a[0]` and `a[1]`. It needs `i < b.len` only on the branch that
reads `b[i]`. On the other branch the result is the low 32 bits of `i`.

1. Put the [oath manifest](../lean/Checks/views/mixed.oath) next to the
   [specification](../lean/Checks/views/pick.proof). Start the specification
   with `import views`. Review all four selections and pin the oath hash.
   Here `Safe` is both the domain and the exactness condition, and
   `Ref` is both the upper bound and the exact result.
2. Run `prove` with the function name, `--oath`, `--expect-oath` and
   `--dump-obligations`. Save the output as a separate `.proof` file.
   Keep `import spec` first. Put private lemmas in additional imports.
3. Fill in `entry` and `live` or supply their [complete terms](PROOFS.md#short-attachments).
   For a caller with a midpoint helper the
   template also includes `swap`. Keep that theorem on the left side of
   a substitution; you can omit it for an individual proof.
4. Replace `--dump-obligations` with `--proof FILE.proof --out FILE.okp`.
   Replay with the same oath manifest and approved oath hash. For a counterexample,
   add `--counterexample 'ARGS:EXPECTED'` or `--counterexample 'ARGS:trap'`
   to the template command to get `domain` and, for a mismatch, `expected`.

To compare the generated obligations with the finished `pick` proof:

```bash
v=lean/Checks/views
pick=3b21e8dd4f8db51e98d6837180b5c97ece4d6792b2d201f86763e0bc6fd5b5ac
args=(prove "$v/mixed.blood" probe.pick --oath "$v/mixed.oath" --expect-oath "$pick")
bloath "${args[@]}" --dump-obligations
bloath "${args[@]}" --proof "$v/mixed.proof" --budget 0 --out build/pick.okp
bloath replay "$v/mixed.blood" probe.pick build/pick.okp \
  --oath "$v/mixed.oath" --expect-oath "$pick"
```
