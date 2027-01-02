# Checking a rewrite against a pinned oath

An inline `requires` or `ensures` clause travels with the Blood function.
An **oath** keeps the promise outside the code being changed. The consumer
reviews the reference, the permitted inputs and the required result. The
producer can then change the implementation and proof without changing
what the consumer will accept.

## Direct Blood-reference oaths

Consider a one-tile border around an `n` by `n` square. Count four edges,
assigning one corner to each. The [reference](../release-examples/border/edges.blood)
is short enough to review directly:

```blood
namespace tiles

@oath
pub fn edges(n: i64) -> i64 requires 0 <= n && n <= 1_000_000 {
    4 * (n + 1)
}
```

The [replacement](../release-examples/border/frame.blood) subtracts the
area of the inner square from the outer square:

```blood
namespace tiles

@oath
pub fn frame(n: i64) -> i64 {
    let side = n + 2
    side * side - n * n
}
```

At `n = 5` the answers are `4 * 6 = 24` and `49 - 25 = 24`. This is a
useful **admission witness**: a real permitted input on which the reference
returns normally. The proof still has to cover the inclusive range from
zero through one million. In particular it must justify both products
before the subtraction, even though the simplified answer is linear.

### Review and pin a snapshot

Run from the repository root. `bloath emit` lets you inspect the linked
Blood intermediate representation (BIR v33) before proving anything.
It runs no proof search and never reports `PROVED`. The second command
computes the candidate oath hash without changing `oath.lock`.

```sh
d=release-examples/border
bloath emit "$d/edges.blood" tiles.edges --out edges.bir --json
bloath pin "$d/edges.blood" tiles.edges --witness 5 --hash-only --json
```

Review the linked definition, its argument and result types, both interval
endpoints, the admission witness and the reported oath hash. When ready to
record the decision, run the following in a working copy:

```sh
bloath pin "$d/edges.blood" tiles.edges --as tiles.frame --witness 5
bloath prove "$d/frame.blood" tiles.frame --out border.okp
bloath replay "$d/frame.blood" tiles.frame border.okp
```

`--as` binds the reviewed baseline to the name used by the candidate.
For a separate candidate project, pass `--project DIR` when writing the
pin. `--hash-only` cannot be combined with either option. Keep the resulting
lock under independent review. Running `pin` again changes the baseline.

For a separate safety check, `bloath prove [PATH] FUNCTION --safety --out FILE.okp`
binds a certificate to the current implementation and any selected pin.
It establishes safety on admitted inputs. Agreement with the reference
still needs the comparison above. See [offline safety Replay](OFFLINE.md#replay-a-safety-certificate).

The [lock reader](../oath/lock.blood) restores the saved source and proof
inputs, recompiles the snapshot and recovers the signature. The lock
checksum detects damage. Approval comes from the reviewed snapshot or a
separately approved oath hash. When specifying a reference directly, use
`--reference PATH --reference-fn FUNCTION --expect-oath HASH` and supply
the agreed `--witness N` where needed. An explicit reference cannot silently
override a different saved baseline.

### What the interval covers

The [unary reference reader](../oath/reference_domain.blood) checks a word
input, a compatible result and inclusive bounds written against the
argument. The endpoints must agree with the actual linked branches and
entry rejections. An unsigned input can use the full range. A signed
reference in this profile needs a nonnegative lower bound. If omitted,
the admission witness defaults to the lower endpoint. Empty intervals,
unsupported predicates and out-of-range witnesses are refused.

On the reference interval both functions must return normally with the
same value. This alone gives no permission to optimize an unrestricted
export outside the interval. `tiles.frame` illustrates why: its source
does not reject inputs larger than one million. See
[export coverage](OPTIMIZATION.md#which-edits-qualify).

## Review the oath

An **oath manifest** (`.oath`) can select mathematical definitions instead
of a reference implementation. The [tile oath manifest](../release-examples/border/frame.oath)
names the domain and perimeter function, the target, the argument and
result types and the admission witness. Inspect it with:

```sh
bloath oath release-examples/border/frame.oath --json
```

Check the definitions and their imports before approving the candidate
oath hash. Review the following points whenever an implementation changes:

1. **Domain:** which values or input combinations must work? In particular,
   could an implementation reject inputs the oath requires it to handle?
2. **Observation:** must it return the exact value, stay within a bound,
   preserve a particular failure or leave an owner unchanged?
3. **Representation:** do values fit at every intermediate operation and
   at the published return type?
4. **Admission:** can the consumer exhibit a permitted input? A proof of an
   implication alone cannot establish that its premise is possible.

[Slice oaths](SLICES.md) additionally distinguish the safety domain, result
bound and condition for an exact answer. For example, `Sorted` can be a
condition for the insertion position while all admitted reads still have
to be safe on unsorted inputs.

## Read the native proofs

The native standard library is in [`native-math/`](../native-math/).
The following are library definitions and laws. An attachment for a
selected function must prove the consumer's independently reconstructed
obligation. Copying a mathematical definition into a proof does not bind it
to the implementation.

### Tile border

[Areas](../native-math/border/areas.proof) defines the two calculations:

```text
let four = words.plus(words.two,words.two);
fn square(slot,n) = product.mul(slot,n,n);
fn outer(n) = words.plus(n,words.two);
fn perimeter(slot,n) = product.mul(slot,four,words.plus(n,words.one));
fn area(slot,n) = unsigned.sub(square(slot,outer(n)),square(slot,n));
```

`difference` proves the arithmetic identity. `border_fits` bounds the
intermediate calculations. [Edges](../native-math/border/edges.proof)
checks the guarded edge count. [Frame](../native-math/border/frame.proof)
uses `entry`, `equal_runs` and `live` to relate the guarded computations
and exhibit admission at five.

### Doubling a bounded input

For `0 <= x <= 1_000_000`, compare four ways to return `2*x`:

| Blood implementation | Native proof and the important intermediate fact |
|---|---|
| [Addition](../examples/oaths/double.blood) | [Specification](../native-math/oaths/spec.proof) and [bounds](../native-math/oaths/bounds.proof): the doubled value fits |
| [Loop](../examples/oaths/repeated.blood) | [Induction](../native-math/oaths/induction.proof): after `i` visits, `i <= x` and the total is `i+i`. Both updates fit and `x-i` decreases. |
| [Two recursive calls](../examples/oaths/bisect.blood) | [Bisection](../native-math/oaths/bisection.proof): both `n/2` and `n-n/2` are smaller on the recursive arm, including for odd `n` |
| [Recursive pair](../examples/oaths/split.blood) | [Parts](../native-math/oaths/parts.proof): reconstruct the input from the child's doubled component and the remainder, then return the correct projection |

[Division](../native-math/oaths/divide.proof) supplies the common quotient,
remainder and guarded final addition. The recursive proofs only use results
from a checked prefix of smaller ranks. A missing child result cannot be
treated as a successful return.

## Check a substitution

Choose the comparison that matches the required observation:

* **Same typed interface and exits.** `bloath check --mode typed`
  compares two marked definitions of the same name. Save
  `attach entry { finish by exits; }` as `exits.proof`. For two files
  defining `macos.carbon_mods` as in the
  [modifier example](../oath/native_boundary_tests.blood), run:

  ```sh
  bloath check candidate.blood macos.carbon_mods --mode typed \
    --reference reference.blood --proof exits.proof --json
  ```

  This comparison includes entry rejection, failures and owner state. A
  narrower precondition on one side can therefore break equivalence.
* **Direct reference interval.** Use `bloath equiv` with both source
  operands, their function names, the approved reference oath hash and
  the agreed admission witness. The proof must cover both computations on
  the reference interval. For the tile example, with `approved` set by
  the reviewer:

  ```sh
  bloath equiv "$d/edges.blood" tiles.edges "$d/frame.blood" tiles.frame \
    --expect-oath "$approved" --witness 5 --out pair.okp
  ```

* **Common mathematical result.** The [comparison interface](../oath/equiv_cli.blood)
  accepts `--oath FILE.oath` and optionally `--right-oath FILE.oath`.
  Require one approved `--expect-oath HASH`, check both sides, then check
  the equality on the common domain. `--left-proof` and `--right-proof`
  select the two inputs. `--replay FILE.okp` checks a saved comparison.

For an example with a different loop on each side of the comparison
boundary, follow the [varint attachment](PROOFS.md#attaching-a-proof-to-a-blood-function).
For a caller that reuses a helper, see [midpoint replacement](SLICES.md#substitute-a-helper).

## What identifies the result

| Identity | What to keep |
|---|---|
| Project reference oath hash | The model, interface, inclusive interval and exact reference BIR. The admission witness is checked separately. |
| Scalar oath manifest hash | The input and result types and checked domain and result definitions, including relevant dependencies. File paths alone do not identify their meaning. |
| Native standalone pin | The exact subject, public graph and final request in the consumer's `.oks`. The native role determines how a supplied oath hash is checked. |
| Native Lean reference request | Both entry names, the admission witness, reference image and native statement, bound by the [reference hash](../lean/OathKernel/Replay/Pin.lean) |
| Certificate and program | Keep the exact proof bytes, source closures, linked images and any selected edits or final binaries with the corresponding consumer inputs. |

These identities serve different checks. In particular, do not pass a
project reference digest as the native Lean reference request hash.
Use [standalone Check](OFFLINE.md) for a certificate against the approved
pin, and source Replay to check that the implementation still gives rise
to that obligation. Missing inputs or a refused proof leave `UNKNOWN`.
