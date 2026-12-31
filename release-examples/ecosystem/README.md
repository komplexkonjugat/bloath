# Rewriting functions from Blood projects

Each linked example pins the original `reference.blood` in `oath.lock` before
replacing the function. Its `.proof` shows that both versions return normally
and agree on every input in the pinned domain. To try one, run these commands
in its directory:

```sh
blood-oath prove . --budget 0
blood-oath check .
```

## What did the compiler already do?

Once a rewrite is proved equivalent, is it worth keeping? We inspected
the disassembly and measured calls from Blood with Clang 23 at `-O3`.
Speedup is the reference time divided by the rewrite time. A value below
1 means the original won.

| Function | Project | Reference | Rewrite | Speedup |
| --- | --- | ---: | ---: | ---: |
| `pb_varint_len` | `adonm/bloodgate` | 5.99 ns | 1.47 ns | 4.08x |
| `slots_of` | `nicosuave/iceblood` | 8.23 ns | 2.84 ns | 2.89x |
| [`frame_samples`](frame_samples/) | `gustavominions/libopus-blood` | 4.56 ns | 3.32 ns | 1.38x |
| [`value_size`](value_size/) | `mattmartinez/Murmur` | 1.30 ns | 1.23 ns | 1.06x |
| [`ilog`](ilog/) | `Coobyk/bzapfast` | 1.15 ns | 1.24 ns | 0.92x |

- **`varint_len`** counts the bytes needed to encode an unsigned integer.
  LLVM kept the `pb_varint_len` loop `while x >= 128 { x >>= 7; n += 1 }`.
  It did not turn the seven-bit steps into a leading-zero count (`lzcnt`).
- **`slots_of`** starts at 64 slots. LLVM kept the loop
  `while size * 3 < n * 4 { size *= 2 }`. The rewrite rounds the required
  capacity up to a power of two using shifts and ORs.
- **`frame_samples`** decodes an Opus packet header. A branchless, two-stage
  lookup in packed integers replaces the nested tests and divisions by 400
  and 100. The timing is for an earlier lookup layout. The linked example
  shares overlapping rows to fit eight entries and proves the result for
  all 256 headers. That compact layout was not timed separately.
- **`value_size`** counts the set bits in the low byte and doubles the
  count. LLVM unrolled the eight iterations and used `popcnt`, leaving
  little room for the multiply, mask and remainder rewrite to improve on it.
  The proof covers every `u64`, including inputs with high bits set.
- **`ilog`** counts significant bits. LLVM reduced `while v > 0 { v >>= 1; bits += 1 }`
  to a single `lzcnt` for the count. The shift-and-mask rewrite took longer.

`varint_len` and `slots_of` are timing comparisons only in this set.
The `ilog` result illustrates why we checked the generated instructions:
equivalence guarantees the same answer, while the timings tell us which
version to keep on this target.
