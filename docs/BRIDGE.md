# From linked Blood code to a native obligation

Start with a question about a particular program. Is its inline contract
safe on the permitted inputs? Does its replacement return the same value,
raise the same declared failure and leave the same owner state? The answer
determines which obligation Bloath builds from the linked Blood intermediate
representation (BIR).

## What Replay establishes

[`bloath replay`](../oath/author_input.blood) reads the selected source and
links a marked or pinned function. In typed mode it can resolve a marked method through
its concrete instance. The [selector](../oath/native_method.blood) retains
the chosen operation and its outgoing links. A helper may lose its call
site through inlining. A retained definition with the same identity must
keep its nominal signature.

The consumer records the target, linked images in order, entry, domain and
observation. For the native linked modes below there are no edits and the
candidate is also the release image. A separate optimization or binary check
must bind its own edits and release. See [the job boundary](../DESIGN.md#from-source-to-a-consumer-job).

### Domain, safety and result

| `bloath` mode | Required observation | How the proof addresses it |
|---|---|---|
| `contract` | Safety, valid outputs and contract checks on admitted executions | `finish by exits;` |
| `typed` | Safety of both executions, equal exits and final owner state | `finish by exits;` |
| `u64` | Supported unsigned comparisons on the selected domain | For a recognized shift loop, prove the shift summary and use it in `lanes` |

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

Guards are attached to the path that reaches the operation. In
[`slots_of`](../release-examples/ecosystem/slots_of/slots_of.blood),
the function returns `64` for `n <= 48`. The path reaching `n - 1`
therefore has `n > 48`. The upper bound in `requires` matters separately
when proving that `n + (n - 1) / 3` fits in a `u64`.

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

### Two computed shifts

The [packet reference](../release-examples/ecosystem/frame_samples/reference.blood)
branches on the header byte. Its [replacement](../release-examples/ecosystem/frame_samples/frame_samples.blood)
uses two table lookups. The top three bits select a shift from 0 to 28
in steps of four. The selected nibble is 0, 2 or 4. Adding the two-bit
column gives a slot from 0 to 7, so the second shift is at most 35.
Those bounds justify the shifts. The [attachment](../release-examples/ecosystem/frame_samples/frame_samples.proof)
also requires the decoded sample count to agree for all 256 headers.

## One bounded loop

The [varint reference](../release-examples/ecosystem/varint_len/reference.blood)
starts at one byte. Each iteration discards seven bits and counts another
byte. A `u64` can cross at most nine thresholds, from `2^7` through `2^63`.
The [attachment](../release-examples/ecosystem/varint_len/varint_len.proof)
names the loop in the pinned reference:

```text
attach entry {
    summarize ref.loop `while x >= 128u64` as length
        by shift_count { stride: 7, steps: 6, samples: 9 };
    finish by lanes using [length];
}
```

The [rewrite](../release-examples/ecosystem/varint_len/varint_len.blood)
uses six shift-and-OR steps to set every bit below the highest set bit.
It selects one bit per threshold and reduces modulo 127. Each selected
power of 128 is one modulo 127. The sum of the nine indicators is below
127, so the remainder counts exactly the crossed thresholds. Adding one
gives one byte for 127, two for 128 and ten for the largest `u64`.

## Scalar loops

In the typed path, each repeated block or recursive call records a cut with
the actual state. The [continuation fold](../declarative/progress.blood)
stores a choice to continue and the outcome if stopping. Continuing consumes
one cell of the remaining right spine. Stopping retains the safety bit and
the whole exit. An empty spine cannot return successfully.

The walker marks a path pending at depth 192 and limits traversal work.
A proof may exclude an unreachable pending arm. It cannot turn a reachable
unfinished computation into success. The [format scan](../release-examples/ecosystem/value_size/)
has eight visits even when the input has no set bits. Its replacement
must ignore the high 56 bits and return twice the low byte's population count.

## Direct recursion

The walker identifies recursion through live callers. A return must resume
the suspended caller at the instruction following the call and supply the
right result. Sibling calls can therefore consume different arguments and
return different values. A proof about a mathematical recurrence needs a
separate link to the chosen Blood body.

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

### Owned byte arrays

For a write, the proof must establish that the addressed element changes
as intended and other elements retain their values. An immutable view
proof grants no permission to write through the view.

## Independent scalar validation

The Lean [contract checker](../lean/OathKernel/Adequacy/Contract.lean)
recovers the entry and checks the admission witness against the precondition.
Its executable Cartesian product covers at most 16 input bits in total.
`checked_contract_on` can take a separately established cover. This bound
belongs to that particular check. The native word derivation for
[`ilog`](../release-examples/ecosystem/ilog/) uses symbolic operands.

## Translator faults

A correct derivation of the wrong obligation would be useless to the
consumer. Review the following checks separately:

* [Linked negative controls](../oath/native_showcase_tests.blood) change
  the packet table or capacity shift. The consumer reconstructs from the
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
