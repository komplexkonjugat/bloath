<div align="center">

# Blood Oath

**Every promise has a proof, written in Blood.**

[Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Report](docs/PROGRESS.md)

**Review the simple version. Optimize it beyond recognition. Keep the original guarantee.**

</div>

> [!WARNING]
> **Experimental, unaudited pre-alpha software.** Blood Oath `0.7.0` targets [Blood 0.0.24](https://github.com/anomalyco/blood/tree/v0.0.24). Proofs cover compiled Blood IR. Source lowering and LLVM/WebAssembly code generation remain [outside the proof](docs/PROGRESS.md#still-trusted).

Blood Oath is a formal verifier for [Blood](https://github.com/anomalyco/blood). Tests check examples. Blood Oath checks that a function finishes safely and returns the promised result **on every permitted input**.

Write the simple, slow version and mark it `@oath`. Pin its behavior as an [Oath](docs/OATHS.md) in `oath.lock`. Keep that file under separate review. You or a coding agent can rewrite the algorithm and the proofs. Blood Oath checks the new proof from scratch against the pinned Oath and refuses a weaker guarantee.

The [Proof Kernel](kernel/core/) uses dependent type theory. It runs in pure Blood without a solver or Lean. Its logic has [independent soundness proofs](lean/README.md) in Lean 4.

*Does all this dependent type theory talk confuse you because you just wanted an auth library? You're probably looking for [baronunread/blood-oath](https://github.com/baronunread/blood-oath).*

## Why Blood?

[Ownership](https://github.com/anomalyco/blood/blob/v0.0.24/docs/guide/ownership.md) makes mutation and sharing explicit. [Typed effects](https://github.com/anomalyco/blood/blob/v0.0.24/docs/guide/effects.md) declare the operations a function needs and the ways it can fail. Blood enforces contracts at runtime and preserves checks in its [typed intermediate representation](https://github.com/anomalyco/blood/tree/v0.0.24/compiler/bir).

## Why Oath?

A rewrite can pass the type checker and the test suite while changing the answer on an untested input. A pinned Oath lets you check agreement across the whole domain. During a build, Blood Oath can also remove individual runtime checks it proves redundant.

## A worked example

[Get started](#get-started), then work in a copy of [`release-examples/`](release-examples/). The examples below show selected lines of output. The [walkthrough](docs/OPTIMIZATION.md) includes the source and proofs.

[`prime_count_reference`](release-examples/prime_count_reference.blood) counts primes by trial division. Review the loop and the `requires n <= 10_000_000` contract, then pin it:

```sh
blood-oath pin prime_count_reference.blood \
  --as example.prime_count_efficient --project prime
```

`--as` names the replacement. `prime/oath.lock` now holds the reference source, signature and Oath hash. Review and commit the lock before accepting changes to the implementation.

[`prime_count_efficient`](release-examples/prime/prime_count_efficient.blood) uses one bit per odd number and crosses out multiples of each prime starting at its square. Both functions must finish normally and return the same count throughout the pinned interval. The [sibling proof](release-examples/prime/prime_count_efficient.proof) uses [lemmas about loops and bits](docs/OPTIMIZATION.md#5-write-the-sibling-proofs).

```sh
blood-oath goals prime
blood-oath prove prime
blood-oath check prime
```

```text
PROVED  example.prime_count_efficient
  proof       both return normally and agree on 0..10000000; admission at [0]
```

Blood Oath checks the proof and runs both functions on an admission witness. With Clang and LLD installed, build the [library](release-examples/prime/package.blood):

```sh
cd prime
blood-oath build . --cdylib --release --explain -o prime.so
```

The build removes the bounds checks on both sieve reads and the overflow check on `count += 1`. It keeps the entry check for callers outside the pinned interval. [Inspect the emitted code](docs/BENCHMARKS.md#proof-directed-optimization).

### When something goes wrong

Edit only the [write mask](docs/OPTIMIZATION.md#faulty-bitmask) in `prime_count_efficient.blood`. Replace `((m.to_u64() / 2) % 8)` with `(m.to_u64() % 8)`. The sieve now counts 9 as prime.

```sh
blood-oath refute . example.prime_count_efficient --out mask.ocv
blood-oath replay . example.prime_count_efficient mask.ocv
```

```text
REFUTED  example.prime_count_efficient
  input       n = 9
  expected    4 (checked)
  observed    5
```

A damaged lock, a hole in the proof or an empty reference domain gives `UNKNOWN`. The [failure cases](docs/OPTIMIZATION.md#8-when-something-goes-wrong) also show why removing the entry contract can prevent an optimization.

## Get started

Use the Linux x86-64 archive from [GitHub Releases](https://github.com/komplexkonjugat/blood-oath/releases) and put its `bin/` on `PATH` ([offline guide](docs/OFFLINE.md)). Or install [Blood 0.0.24](https://github.com/anomalyco/blood/tree/v0.0.24#get-started), its native build tools, Git, curl, tar and gzip. From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

## Guarantees and trust boundary

| Verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | 0 | The proof covers the stated obligations. A local safety result covers only the listed checks. |
| `REFUTED` | 1 | Blood's evaluator reproduced a concrete violation. |
| `UNKNOWN` or `CONDITIONAL` | 2 | A proof is missing, invalid or [unsupported](docs/SUPPORT.md), or listed conditions remain open. |

Lean 4 and `nanoda` check [independent soundness proofs](docs/PROGRESS.md#formal-rules-proved-sound) for the formal rules of compiled Blood IR. We [test emitted programs](docs/PROGRESS.md#tested) and [trust](DESIGN.md#trust-boundaries) source lowering, BIR translation, the Blood Proof Kernel binary, the evaluator and LLVM/WebAssembly code generation.

## Roadmap

- **Next:** grounded source-to-BIR, WebAssembly and core x86-64 binary translation validation, plus ecosystem hardening across real Blood packages.
- **Later:** algebraic data types, byte views, `char`, `fails`, full signed arithmetic, exclusive borrowing, collection contracts and first-order effects.
