# Verifying read-only slices

For `xs = [1, 3, 3, 5]` and `key = 3`, the first position with a word
at least three is `1`. The first position with a word strictly greater
than three is `3`. Both answers are in range. A bounds proof cannot tell
which answer the caller wanted.

## Separate safety from sortedness

The two [search loops](../examples/binary_search.blood) differ at the
comparison. This is the lower-bound version:

```blood
fn binary_search(xs: [u32], key: u32) -> u32 {
    let lo = 0u32
    let hi = xs.len.to_u32()
    while lo < hi {
        let mid = midpoint_u32(lo,hi)
        if xs[mid.to_u64()] < key { lo = mid + 1 } else { hi = mid }
    }
    lo
}
```

The upper-bound version uses `<=`. The [lower](../examples/slices/lower.oath)
and [upper](../examples/slices/upper.oath) oath manifests both use
`[[1,1],1]` as the admission witness. The two requested answers are
zero and two.

The [native search library](../native-math/slices/search.proof) lifts each
word to a record with its key in the first component. `link`, `size` and
`suffix` connect the records to the original slice. The definitions
separate four questions:

| Definition | Obligation |
|---|---|
| `Domain` | The length fits in `u32`. |
| `Limit` | The returned index is at most the length. The end position is allowed. |
| `Sorted` | The words occur in nondecreasing order. |
| `Lower` or `Upper` | On sorted inputs return the corresponding insertion position, defined by a linear search. |

On an unsorted input the search still owes safety, progress and the result
bound. In [the interval proof](../native-math/slices/interval.proof),
`Inside` bounds the endpoints and `Between` encloses the reference cut.
`Position` keeps the bound unconditional and asks for equality to the cut
under the ordering condition. `finish_search` also requires the length
bound, the downward-closure property of the comparison and the midpoint
facts for the visited pairs.

## Reuse a scalar proof

On a loop visit `lo < hi`, the helper has to return
`lo <= mid < hi` with the value of the widened floor average. In
particular, `mid + 1 <= hi`. This justifies both the read and the
increment. Either new interval, `[lo,mid)` or `[mid+1,hi)`, is strictly
shorter. An empty interval needs no read.

Save this attachment as `mean.proof` and run [Bloath](OFFLINE.md#prepare-the-tools)
from the repository root:

```text
attach entry { finish by midpoint; }
```

```sh
bloath check examples/midpoint.blood example.midpoint_u32 --mode midpoint --proof mean.proof --json
```

Inspect [the reported goal](goals/midpoint_u32.txt). A helper result is
useful to a caller only after checking the actual callee, argument flow,
precondition and continuation. A successful scalar Check alone gives no
verdict on the search loop.

## Prove safety for every represented length

The [exported search](../release-examples/search/export.blood) starts with
`hi = xs.len.to_u32()`. When the length exceeds `u32.MAX`, narrowing can
change it. For instance, `2^32` narrows to zero. Returning immediately
then makes no invalid read, but the result can miss the insertion
position in the full slice.

The [safety proof](../native-math/slices/safety.proof) bounds the narrowed
endpoint by both the original length and the word maximum. `initial`
establishes the bound, `advance` preserves it, `progress` shortens the
remaining distance and `stop` handles exit. This is the distinction to
check before [optimizing an export](OPTIMIZATION.md#binary-search).

```sh
bloath goals release-examples/search/export.blood example.binary_search --safety --json
```

Inspect the read and the increment separately. A conditional site needs
its assumption discharged before removing a check. `missing_bounds` in
the [search examples](../examples/binary_search.blood) reads `xs[0]`
before the loop. The empty slice exposes the missing guard.

## Substitute a helper

`midpoint_alt` evaluates `(hi - lo) / 2 + lo`. Its declared `requires`
alone leaves the return value unconstrained. The [alternative midpoint
proof](../native-math/slices/midpoint_alt.proof) relates the checked
arithmetic to the widened average and accounts for rejected inputs.

The [replacement laws](../native-math/slices/replace.proof) compare
the normal-return flag and numeric result at the actual argument pair.
`replace_call` and `exchange_visits` lift agreement through the calls.
`interval.exchange` requires the midpoint observations on both sides
up to the supplied fuel and a normal run of the first search. It has
no sortedness premise. Thus two implementations can agree on the result
for an unsorted slice without assigning it a sorted insertion position.

Try the contract of `adjacent` instead. It accepts only `hi - lo == 1`.
On `[1,1]` the first call uses `(0,2)` and fails the precondition.
A helper's rejection here is a failed obligation for its caller. The
[bridge](BRIDGE.md#typed-entry-and-exits) explains the distinction from
rejection at the outer entry.

## Compare two slices

[`first_diff`](../examples/first_diff.blood) returns the length of the
common prefix. Only the shorter length needs to fit the index. On a
continuing visit the cursor is below both lengths, the two reads are
valid and every earlier pair is equal. A mismatch returns the current
index; reaching either end returns the shorter length.

* [Prefix](../native-math/slices/prefix.proof) defines `Shorter`,
  `FitsIndex` and `FirstDiff` and relates an indexed read to a suffix.
* [Suffix](../native-math/slices/suffix.proof) maintains `Matched`, proves
  progress on equal heads and covers mismatch and both end cases.

On `[[1,3],[1,2]]`, a one-sided `<` test misses the mismatch at index
one. `first_diff_bug` returns two. An input bound alone permits both
results.

## Count matches in arbitrary order

[`count_lt`](../examples/slices/count_lt.blood) must keep counting after
a miss. Its [native invariant](../native-math/slices/count_inv.proof) says
that `hits <= i <= length` and the hits already counted plus the count
in the remaining suffix equal the count in the original slice:

```text
fn Cursor(i,hits) = fork(i,hits);
fn Remaining(xs,s) = sequences.length(prefix.drop(left(s),xs));
fn total(slot,xs,key,i,hits) = addition.add(hits,CountLT(slot,prefix.drop(i,xs),key));
pred Counting(slot,xs,key,s) = order.Le(right(s),left(s)) && order.Le(left(s),sequences.length(xs)) &&
    total(slot,xs,key,left(s),right(s)) == CountLT(slot,xs,key);
```

`pop_word` exposes the next word. `consume` accounts for it,
`count_progress` decreases the remaining length and `done` yields the
result. On `[2,1,2]` with key two the strict count is one. The changed
`<=` comparison counts three.

## Check the library and the linked entry separately

The [library tests](../native-math/example_libs_tests.blood) check every
declaration, then export `slices_replace`, `slices_interval` and
`slices_count_inv` for independent Check. The [offline guide](OFFLINE.md)
shows both the `.oks` and `.okc` pair and the compact streams. These
certificates establish laws about the modeled runs. A source comparison
must still reconstruct the selected code and bind the observations.

The read-only `S` profile also handles borrowed byte views, UTF-8 string
boundaries and unaligned endian loads. For a linked example that changes
a byte cursor loop into a single packed read, see
[the offline walkthrough](OFFLINE.md#inspect-a-borrowed-read-and-a-string-slice).
Unsupported paths or an unfinished derivation give `UNKNOWN`.
