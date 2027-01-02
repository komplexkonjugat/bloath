# From linked Blood code to a native obligation

Start with a question about a particular program. Is its inline contract
safe on the permitted inputs? Does its replacement return the same value,
raise the same declared failure and leave the same owner state? The answer
determines which obligation Bloath builds from the linked Blood intermediate
representation (BIR).

## What Replay establishes

The [native driver](../oath/native_entry.blood) reads the selected source and
links a marked function. In typed mode it can resolve a marked method through
its concrete instance. The [selector](../oath/native_method.blood) retains
the chosen operation and its outgoing links. A helper may lose its call
site through inlining. A retained definition with the same identity must
keep its nominal signature.

The consumer records the target, linked images in order, entry, domain and
observation. For the native linked modes below there are no edits and the
candidate is also the release image. A separate optimization or binary check
must bind its own edits and release. See [the job boundary](../DESIGN.md#from-source-to-a-consumer-job).

### Domain, safety and result

| Native driver mode | Required observation | How the proof addresses it |
|---|---|---|
| `contract` | Safety, valid outputs and contract checks on admitted executions | `finish by exits;` |
| `typed` | Safety of both executions, equal exits and final owner state | `finish by exits;` |
| `midpoint` | Normal return in the half-open interval equal to the widened average | `finish by midpoint;` |
| `first` | First true flag, or the input count if none is true | Prove the loop recurrence, then `finish by scan using [visit];` |
| `u64`, `positive` | Supported unsigned comparisons on the selected domain | For a recognized shift loop, prove the shift summary and use it in `lanes` |

The [linked request](../declarative/linked.blood) quantifies the arguments
of the `entry` role. It fixes the public graph before the attachment is
read. A successful derivation must pass a fresh Check against that graph.
On source Replay, [the consumer](../oath/native_verify.blood) reconstructs
it again from the selected images. A proof script cannot substitute a
weaker predicate, another role or an altered trace.

## Typed entry and exits

[Signature recovery](../oath/native_types.blood) uses the concrete type
structure, nominal origin and closed instance, including nested arguments.
Row numbers are local to each link. Equal layouts alone do not identify
two error types. The result of a function with `fails` retains the ordered
variants and payload types.

The [path walker](../oath/native_paths.blood) follows block edges, register
values, slots, call continuations and cleanup blocks. Consider a `requires`
check in a helper. The entry may have admitted the input before the call.
The caller now owes the helper's precondition. Treating that failure as
entry rejection would remove just the input on which the caller is wrong.

| Event | Consumer interpretation |
|---|---|
| Invalid incoming value for a declared invariant | Outside the typed input domain |
| Authenticated rejection at the entry's `requires` prefix | An outer rejection, distinguishable from a return |
| Rejection in a helper, failed assertion, failed `ensures`, or unsafe arithmetic | Safety obligation fails on that path |
| Normal return | Check the return type, contract inventory, value and outgoing invariants |
| Declared failure | Retain its own tag, ordered error index and payload |
| Mutable owner at exit | Check its invariant and include the written state in the observation |
| Unfinished continuation | No successful exit; the proof must exclude this path |

The two `exits` goals differ. For a contract the requested safety bit must
be true. For a comparison both safety bits must hold and the complete tagged
observations must agree. Changing a return to a failure, even with identical
payload bytes, changes the observation. So does changing which inputs an
entry rejects. See [typed exit tests](../oath/native_exit_tests.blood) and
[calls](../oath/native_call_tests.blood).

## Control flow and arithmetic

### Fixed-width words

Guards are attached to the path that reaches the operation. For example,
`at <= bytes.len && bytes.len - at >= 4` needs a safe subtraction only on
the true edge of the first comparison. Testing `at + 4 <= bytes.len` also
requires proving that the addition cannot overflow. The latter obligation
exists before the comparison can justify a read.

The walker checks stacked `requires` clauses in source order. It matches the
origin, tested register and trap site and checks the path prefix. A branch
from the body to a denial block cannot create another entry restriction.
Short-circuit operations preserve the branch on which each operand runs.
[Guard tests](../oath/native_guard_tests.blood) cover signed division,
remainder, absolute value, shifts and early returns.

For `@invariant`, the predicate belongs to the nominal type. An incoming
value can restrict the domain. A bad value constructed inside the function
creates an obligation. The supported mutable owner is one invariant-bearing
entry struct; framing includes the fields that were meant to stay unchanged.
See [invariant checks](../oath/native_invariant_tests.blood).

## Ordered mean contract

In [`example.midpoint`](../examples/midpoint.blood), the consumer requires
`lo < hi`. For `lo = 200` and `hi = 250` the expected result is `225`.
The sum `450` would overflow `u8`. Computing `lo + (hi - lo) / 2` avoids
that intermediate overflow. The second postcondition independently widens
each operand before adding.

```text
attach entry { finish by midpoint; }
```

[Reconstruction](../oath/native_midpoint.blood) requires two equal-width
unsigned arguments of width 8, 16 or 32, the actual entry rejection edge,
the lower and upper comparisons on the returned value and the final
widened equality. It collects the guards and tested branches on the success
path. It must see division by two and both independently extended inputs.
Replacing the entry restriction with a conditional inside the body changes
the domain.

### Both linked midpoints

Compare [the byte goal](goals/midpoint.txt), [the wider goal](goals/midpoint_u32.txt)
and [the adjacent-input case](goals/singleton.txt). The last function admits
only adjacent endpoints. The ordered-mean bridge cannot use that narrower
contract as a proof for all ordered pairs.

## One bounded loop

[`example.first`](../examples/first.blood) scans eight flags. The result
bound alone would allow an implementation that always returned `8`.
The native `first` obligation also requires the first true position.

```text
attach entry {
    summarize impl.loop `while i < 8 && !xs[i]` as visit by recurrence;
    finish by scan using [visit];
}
```

[Scan reconstruction](../oath/native_scan.blood) checks the initial zero,
the carried index, the limit against the number of inputs, the guarded
read from the flags, the branch polarity, the unit increment and both exits.
At each continuing visit the skipped prefix is false and one fewer flag
remains. If a flag is true, the current index is returned. At exhaustion
the index is the input count. The method checks the recurrence and its use
separately. Inspect [the goal report](goals/first.txt) and the
[changed-polarity control](../oath/native_tests.blood).

## Scalar loops

In the typed path, each repeated block or recursive call records a cut with
the actual state. The [continuation fold](../declarative/progress.blood)
stores a choice to continue and the outcome if stopping. Continuing consumes
one cell of the remaining right spine. Stopping retains the safety bit and
the whole exit. An empty spine cannot return successfully.

The walker marks a path pending at depth 192 and limits traversal work.
A proof may exclude an unreachable pending arm. It cannot turn a reachable
unfinished computation into success. [Bit reversal](../oath/native_progress_tests.blood)
compares a multi-argument loop with a state-based implementation and checks
a recursive helper against an iterative implementation.

For a reusable induction argument, [the doubling library](../native-math/oaths/induction.proof)
checks both arithmetic guards at each update.

## Direct recursion

The walker identifies recursion through live callers. A return must resume
the suspended caller at the instruction following the call and supply the
right result. Sibling calls can therefore consume different arguments and
return different values. In the mathematical library,
[bisection](../native-math/oaths/bisection.proof)
allows each child call only at a checked smaller rank. A proof of these
mathematical recurrences needs a separate link to the chosen Blood body.

## Immutable library entries

An immutable input keeps its backing storage, base and length. Every subview
shares that storage. `xs[i]` checks `i < length` and reads the cell at
`base + i`. A half-open subview must satisfy `lo <= hi <= length`, even
when empty. String slicing additionally checks both UTF-8 boundaries.

[Packed reads](../oath/native_storage.blood) require the whole byte span.
`LoadLe` accepts unaligned four- and eight-byte reads. The standard library
implements the corresponding big-endian reads using byte swaps and 16-bit
loads using scalar reads. [Span arithmetic](../oath/native_spans.blood)
tracks the additions and differences; the path still has to justify them.
[Cursor tests](../oath/native_packed_tests.blood) compare a byte loop with
a packed read from the same tail.

For [binary search](SLICES.md), the caller must establish the helper's
domain, the read bound and the bound on the next index. It can reuse
agreement of two midpoint helpers on those calls without assuming sorted
input. The stronger insertion-position result needs a separate sortedness
argument.

### Owned byte arrays

The flag scan constructs a local array from the arguments and reads it
without changing it. A sieve that updates a byte needs an additional proof:
the addressed element changes as intended and other elements retain their
values. [Prime counting](PRIMES.md) separates this requirement from the
arithmetic definitions. An immutable view proof grants no permission to
write through the view.

## Independent scalar validation

The Lean [contract checker](../lean/OathKernel/Adequacy/Contract.lean)
recovers the entry and checks the admission witness against the precondition.
Its executable Cartesian product covers at most 16 input bits in total.
`checked_contract_on` can take a separately established cover. This bound
belongs to that particular check; the native word derivation of the wider
midpoint uses symbolic operands.

## Translator faults

A correct derivation of the wrong obligation would be useless to the
consumer. Review the following checks separately:

* [Linked negative controls](../oath/native_tests.blood) change the entry
  restriction, average or scan branch. The consumer reconstructs from the
  changed body. A cached certificate for the old body cannot approve it.
* [Native boundary controls](../oath/native_boundary_tests.blood) change a
  bit shift or forwarded field, alter a certificate byte and reduce the
  budget by one tick. A failure to prove a changed program is `UNKNOWN`.
* [Independent soundness proofs](../lean/OathKernel/Adequacy/Refusal.lean)
  give refusal and preservation results for their formal requests.
  [Ranked and view proofs](../lean/OathKernel/LoopsAdequacy/) require the
  actual start, step, coverage and observation hypotheses. A bare certificate
  Check supplies only the graph result.

See [supported programs](SUPPORT.md) for the refusal boundary and
[offline checks](OFFLINE.md) for concrete commands.
