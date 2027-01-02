# Counting primes through an inclusive bound

At `n = 9` the primes are `2, 3, 5, 7`. Trial division must try the
divisor three even though its square is exactly nine. A packed sieve must
mark nine before counting it. These are two ways to establish the same
answer, four, with different arithmetic and storage obligations.

## Pin trial division

The [reference](../examples/primes/reference.blood) takes `n: i64` with
`0 <= n && n <= 10_000_000`. Its inner loop is:

```blood
let d = 2i64
while d * d <= t && t % d != 0 { d += 1 }
if d * d > t { count += 1 }
```

Inspect the proposed reference using the project CLI from the repository
root. The admission witness `6` must give `3`.

```sh
p=examples/primes
bloath pin "$p/reference.blood" direct.trial --witness 6 --hash-only --json
```

Check the signature, both endpoints and the linked body before approving
the oath hash. The [release example](OPTIMIZATION.md#1-choose-the-reference)
has a `u32` argument and a different entry. A reference pin for one
interface cannot authorize the other.

## What counts as prime?

The [native arithmetic library](../native-math/primes.proof) specifies
compositeness by searching for two factors. It can therefore justify a
test based on division without relying on the division loop as its
definition of primality. These declarations keep the cofactor explicit:

```text
pred Divisor(slot,t,d,q) = order.Le(two,d) && order.Le(d,q) && product.mul(slot,d,q) == t;
pred Composite(slot,t,d,q) = Divisor(slot,addition.add(t,nil),d,q);
```

`Divisor` requires `2 <= d <= q` and `d*q = t`. The addition in `Composite`
normalizes the tree representing `t`. `sorted_factors` recovers an ordered
factorization from the search. `prime_false` rules out a prime result given
such a factorization. The lower bound of two excludes zero and one even
when no pair exists.

The count uses the original node and the recursive result for its right
child in a [paramorphic fold](../DESIGN.md#values-predicates-and-sequents):

```text
fn bump(c,n) = select(c,n,fork(nil,n));
fn prime_count(slot,inner,outer,frame,n) = fold(n,nil,t,bump(prime(slot,inner,outer,left(t)),right(right(t))));
```

`prime_step` relates the count at `t` to the count at its predecessor.
`count_start` gives zero below two, `count_prime` increments at a prime
and `count_composite` leaves the count unchanged at a composite.
`count_bound` proves that the count is at most the input. The code must
separately establish that all intermediate products fit.

## Why trial division can stop

Suppose `t = d*q` with `2 <= d <= q`. Then `d*d <= d*q = t` by
`factor_square`. Once `p*p > t`, the smaller factor would already have
been tried. The loop must maintain the fact that **every** divisor in
`[2,p)` was ruled out. An early exit on a zero remainder instead supplies
a factor. `exact_factor` and `factor_exact` relate the remainder test and
factorization; `factor_passed` justifies the stopping argument.

For the implementation also check `d != 0`, the square at the final
failed test, the increments of `d`, `t` and `count`, and termination of
both loops. For example, a bound only on the squares that passed the loop
guard misses the last evaluation of `d * d`.

## What each bit means

[The packed implementation](../examples/primes/packed.blood) counts two
separately. For each odd `p` starting at three it tests:

```blood
if (a[p.to_u64() / 16] & (1u8 << ((p.to_u64() / 2) % 8).to_u8())) == 0 {
    count += 1
    let m = p * p
    while m <= n {
        a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << ((m.to_u64() / 2) % 8).to_u8())
        m += 2 * p
    }
}
```

Each byte holds the eight odd candidates in a block of sixteen. For an
odd index `m`, `byte = m / 16` and `bit = (m / 2) % 8` with integer
division. Recover `m` as `16*byte + 2*bit + 1`.

| Candidate | Byte | Bit |
|---:|---:|---:|
| 3 | 0 | 1 |
| 9 | 0 | 4 |
| 15 | 0 | 7 |
| 17 | 1 | 0 |
| 9,999,999 | 624,999 | 7 |

The largest odd candidate is one below the even upper endpoint. This
explains why `625000` bytes suffice. The [word library](../native-math/words.proof)
supplies `test_bit` and `set_bit`. An array proof must also establish that
the update reaches the right byte and preserves every other byte.

At a candidate `p`, previously processed primes have marked the odd
composites whose smallest prime factor is smaller than `p`. If the bit
is clear, count `p` and mark from its square in steps of `2*p`. Smaller
odd multiples already have a smaller factor. A proof must cover the
last increment past `n` and computing `p*p` even when no write follows.

## Check the full-domain substitution

Use the [project comparison](OATHS.md#check-a-substitution) for the actual
implementation. In a separate working copy, with `p=examples/primes` and
`approved` set to the independently reviewed reference oath hash:

```sh
bloath pin "$p/reference.blood" direct.trial --as demo.packed --witness 6
bloath emit "$p/packed.blood" demo.packed --out packed.bir
bloath prove "$p/packed.blood" demo.packed --expect-oath "$approved" --out packed.okp
bloath replay "$p/packed.blood" demo.packed packed.okp --expect-oath "$approved"
```

Require agreement on every input in the pinned interval. An equality for
the smaller domain of the byte sieve below would leave most of this
interval uncovered. Review export coverage separately before
[removing checks](OPTIMIZATION.md#which-edits-qualify).

For a **library** Check, the [native arithmetic tests](../native-math/batch_b_tests.blood)
export `primes.oks` and `primes.okc`. With the [offline setup](OFFLINE.md)
and a fresh output directory:

```sh
mkdir prime-artifacts
OATH_NATIVE_MATH_OUT="$PWD/prime-artifacts" BLOOD_NO_VERDICT_CACHE=1 \
  blood test native-math/batch_b_tests.blood --engine native --show-output
oath-replay --native-okc1 prime-artifacts/primes.oks prime-artifacts/primes.okc
```

This checks the arithmetic graph. The library has no attachment to the
packed store or to the trial loop. To conclude that a particular linked
pair agrees, require its own reconstructed job and successful Replay.

## The wrong mask

[This variant](../examples/primes/mask.blood) writes bit `m % 8`. At
`m = 9` this is bit one, which belongs to three. Reading nine still tests
bit four. The program returns five instead of four at `n = 9`. Neither
the byte index nor the shift amount is out of bounds.

## The wrong stride

[The byte sieve](../examples/primes/sieve.blood) uses one byte per integer
through one million, including index `1_000_000`. Its inner loop starts at
`p*p` and advances by `p`. [The changed loop](../examples/primes/stride.blood)
advances by `p + 1`. At six, the first write marks four and the next index
is seven. Six is counted, so the result is four instead of three.

These are concrete inputs to reproduce against the selected implementation.
Preserve the expected answer and the actual observation with the
[counterexample](SUPPORT.md#replay-a-counterexample-in-lean). Failure to
close a general proof alone gives `UNKNOWN`.
