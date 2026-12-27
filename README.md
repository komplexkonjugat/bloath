<div align="center">

# Blood Oath

**Every promise has a proof, written in Blood.**

[Why Oath](#why-oath) · [Worked example](#a-worked-example) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Report](docs/PROGRESS.md)

**Review the simple version. Optimize it beyond recognition. Keep the original guarantee.**

</div>

> [!WARNING]
> **Experimental, unaudited pre-alpha software.** Blood Oath `0.7.0` targets [Blood 0.0.24](https://github.com/anomalyco/blood/tree/v0.0.24). Proofs cover compiled Blood IR. Source lowering and LLVM/WebAssembly code generation remain [outside the proof](docs/PROGRESS.md#still-trusted).

Blood Oath is a formal verifier for [Blood](https://github.com/anomalyco/blood). Tests check examples. Blood Oath checks that a function finishes safely and returns the promised result **on every permitted input**.

Write the simple, slow version and mark it `@oath`. Pin its behavior as an [oath](docs/OATHS.md) in `oath.lock`. Keep that file under separate review. You or a coding agent can rewrite the algorithm and the proofs. Blood Oath checks the new proof from scratch against the pinned oath and refuses a weaker guarantee.

The [Proof Kernel](kernel/core/) uses dependent type theory. It runs in pure Blood without a solver or Lean. Separate [Lean 4 proofs](lean/README.md) establish the soundness of its logic.

*Does all this dependent type theory talk confuse you because you just wanted an auth library? You're probably looking for [baronunread/blood-oath](https://github.com/baronunread/blood-oath).*

## Why Blood?

Blood gives a verifier strong foundations across both its source language and its compiler:

- **[Ownership](https://github.com/anomalyco/blood/blob/v0.0.24/docs/guide/ownership.md#call-sites):** shared borrows, exclusive `mut` and `move` make aliasing and mutation explicit at every call site.
- **[Typed effects](https://github.com/anomalyco/blood/blob/v0.0.24/docs/guide/effects.md#signatures):** `needs` and `fails` declare every side effect and error in function signatures.
- **[Executable contracts](https://github.com/anomalyco/blood/blob/v0.0.24/docs/guide/language.md#functions-failures-closures):** `requires` and `ensures` clauses state preconditions and postconditions that callers can read and stock Blood enforces at runtime.
- **[Typed intermediate representation (BIR)](https://github.com/anomalyco/blood/tree/v0.0.24/compiler/bir):** contracts, bounds checks and arithmetic checks stay explicit in the compiled IR for verification and optimization.

## Why Oath?

Types, ownership and effects rule out whole classes of crashes and unmanaged side effects, while unit tests sample individual inputs. Neither proves that an optimized implementation preserves the behavior of a simple reference across its entire input domain.

Blood Oath lets you review a simple reference once, pin it as an oath, and let humans or coding agents optimize it beyond recognition. It checks a formal proof that the new implementation agrees with your pinned oath for every permitted input, and automatically strips proven-redundant runtime checks from native and WebAssembly builds.

## Automatic safety proofs

For ordinary Blood projects, `blood-oath build` proves and removes redundant bounds and arithmetic checks automatically, with no `@oath` markers or `.proof` files required:

```blood
namespace demo

fn fill_pairs(pick: u64) -> u8 {
    let table = [0u8; 64]
    let i = 0i64
    while i < 16 {
        let j = (i << 1).to_u64() + 1
        table[j] = i.to_u8()
        table[j + 1] = table[j + 2]
        i += 1
    }
    table[pick]
}
```

```sh
blood-oath build --release --explain -o app
```

```text
  kept LoadPlace check at main.blood:12:5 in demo.fill_pairs: table[pick]: index < length
SAFETY  demo.fill_pairs (3 checks proved, 1 kept)
  removed arithmetic check from BIR at main.blood:7:17 in demo.fill_pairs: (i << 1).to_u64() + 1
  removed bounds check from BIR at main.blood:8:9 in demo.fill_pairs: table[j] = i.to_u8()
  removed bounds check from BIR at main.blood:9:24 in demo.fill_pairs: table[j + 2]
0 verified, 1 optimized in LLVM IR, 0 attached copies updated
built app (x86_64-unknown-linux-gnu)
```

Blood Oath's built-in analyzer proves each removable loop check through `oath.core` and strips it from the compiled IR, while keeping the unproved `table[pick]` check so out-of-bounds callers still trap. Unmodeled features elsewhere in the project stay intact instead of blocking the build.

## A worked example

[Get started](#get-started), then run these commands from [`release-examples/`](release-examples/). The [full walkthrough](docs/OPTIMIZATION.md) includes every file, the build steps and a CI check.

### Review and pin the reference

Write [`prime_count_reference.blood`](release-examples/prime_count_reference.blood) using trial division, a well-known, easy-to-understand, but inefficient algorithm: for each candidate `t`, test divisors up to its square root and count `t` if none divides it.

```blood
namespace direct

@oath
pub fn prime_count_reference(n: u32) -> i64 requires n <= 10_000_000 {
    let count = 0i64
    let t = 2i64
    while t <= n.to_i64() {
        let d = 2i64
        while d * d <= t && t % d != 0 { d += 1 }
        if d * d > t { count += 1 }
        t += 1
    }
    count
}
```

`@oath` marks the function for automatic discovery. Its `u32` argument and `requires` clause give the range from 0 through 10,000,000. Review the reference, then pin it:

```sh
blood-oath pin prime_count_reference.blood \
  --as example.prime_count_efficient --project prime
```

`prime/oath.lock` records the execution model, function signature, input range, reference source and oath hash. Commit the reviewed lock under separate review and keep it protected when checking a submission.

### Write the efficient implementation

You or a coding agent write the package and proofs. Blood requires [`prime/package.blood`](release-examples/prime/package.blood) to build a shared or WebAssembly library:

```blood
Package {
    name: "example"
    toolchain: "0.0.24"
    ffi: Ffi { symbols: ["prime_count_efficient"] }
}
```

In [`prime/prime_count_efficient.blood`](release-examples/prime/prime_count_efficient.blood), replace trial division with a more efficient algorithm such as a bit-packed odd sieve: count 2 separately, store one bit per odd number, and for each unmarked `p`, cross out its odd multiples starting at `p * p`.

```blood
namespace example

@oath
@export("prime_count_efficient")
pub fn prime_count_efficient(n: u32) -> i64 requires n <= 10_000_000 {
    if n < 2 { return 0 }
    let a = [0u8; 625000]
    let count = 1i64
    let p = 3i64
    while p <= n.to_i64() {
        if (a[p.to_u64() / 16] & (1u8 << ((p.to_u64() / 2) % 8).to_u8())) == 0 {
            count += 1
            let m = p * p
            while m <= n.to_i64() {
                a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << ((m.to_u64() / 2) % 8).to_u8())
                m += 2 * p
            }
        }
        p += 2
    }
    count
}
```

### Write the proof

Ask Blood Oath for the exact goal:

```sh
blood-oath goals prime
```

Both functions must terminate normally and return the same `i64` on every permitted input. Blood Oath proves many bounds, overflow and contract checks automatically, while deeper algorithmic rewrites like this sieve take an explicit argument written by you or an agent in [Blood Oath's proof language](docs/PROOFS.md).

Write [`prime/prime_count_efficient.proof`](release-examples/prime/prime_count_efficient.proof) beside `prime_count_efficient.blood`. `attach entry` takes its goal from the two compiled functions:

```text
import loops
import bounded

attach entry := fn(n,h) =>
    let hi = both_right(le(0,n),le(n,10000000),h);
    let fit: Holds(le(n,capacity(32))) =
        le_trans(n,10000000,capacity(32),hi,bound_fits(32,10000000,num_bound(10000000,32)));
    rw(fit,hi,same_refl(625000),bounded_agreement(n,hi))
```

[`loops`](math/loops.proof) comes with Blood Oath. [`bounded.proof`](release-examples/prime/bounded.proof) and its [sibling proofs](docs/OPTIMIZATION.md#5-write-the-sibling-proofs) show that the sieve marks exactly the odd composites, stays in bounds, terminates and agrees with trial division. All proof files are untrusted.

### Verify the proof and inspect removable runtime checks

```sh
blood-oath prove prime --explain-opt
```

Blood Oath verifies the pinned oath in `prime/oath.lock`, discovers `prime_count_efficient.proof`, checks the proof from scratch in `oath.core`, and runs both functions on an **admission witness** (`n = 0`) to confirm the domain is non-empty. With `--explain-opt`, it also lists the runtime bounds and overflow checks that the proof rules out on every visit:

```text
PROVED  example.prime_count_efficient
  proof       both return normally and agree on 0..10000000; admission at [0]
  O1          available checks (select one with --opt-site)
  scope       u32 0..10000000 inclusive; same normal result, equal to direct.prime_count_reference
  outside     same entry requires violation
  0.8.13  LoadPlace.Checked -> LoadPlace.Proved: index < length (a[p.to_u64() / 16])
  0.11.2  IntAddChecked -> IntAddNoWrap: sum fits (count += 1)
  0.15.17  LoadPlace.Checked -> LoadPlace.Proved: index < length (a[m.to_u64() / 16])
```

### Build with proven-redundant checks removed

`blood-oath build` applies every validated optimization in the project automatically and also proves and removes redundant bounds and overflow checks in unmarked functions (requires Clang and LLD, plus `wasm-ld` for WebAssembly):

```sh
(cd prime && blood-oath build . --cdylib --release --explain -o prime.so)
(cd prime && blood-oath build . --cdylib --target wasm32-unknown-unknown --release --explain -o prime.wasm)
```

Before emitting `prime.so` or `prime.wasm`, Blood Oath re-verifies the proof, confirms the entry `requires` clause still traps out-of-range callers, and validates all three removed checks together in the compiled IR: both sieve read bounds checks and the overflow check on `count += 1`. To compare one site at a time against a baseline binary, `blood-oath prove prime --opt-site 0.8.13 --opt-out dist-native` still emits matched `baseline` and `optimized` libraries side by side. In our [local runs](docs/BENCHMARKS.md#proof-directed-optimization), stripping `0.8.13` sped up the sieve on both Linux and WebAssembly (always benchmark: stripping the inner check `0.15.17` eliminated its bounds check too, yet slowed the native binary).

### When something goes wrong

**Wrong bit.** In `prime/prime_count_efficient.blood`, drop `/ 2` from the write mask only:

```blood
a[m.to_u64() / 16] = a[m.to_u64() / 16] | (1u8 << (m.to_u64() % 8).to_u8())
```

The old proof now gives `UNKNOWN`. Inputs through 8 still work. At 9 the sieve marks the bit for 3 after counting it, leaving 9 unmarked. Using the included [`prime_count_reference.proof`](release-examples/prime_count_reference.proof) and its [five sibling modules](docs/OPTIMIZATION.md#faulty-bitmask) saved by `pin` to prove the reference terminates, Blood Oath finds and replays the counterexample automatically:

```sh
blood-oath refute prime example.prime_count_efficient --out mask.ocv
blood-oath replay prime example.prime_count_efficient mask.ocv
```

```text
REFUTED  example.prime_count_efficient
  input       n = 9
  expected    4 (checked)
  observed    5
  at          prime/prime_count_efficient.blood in example.prime_count_efficient
```

**Faulty proof.** Restore the correct sieve. A wrong step, an unproved assumption, a hole (`?`) or a proof covering only `n <= 10` gives `UNKNOWN`. A vacuous reference with `requires 10 <= n && n <= 5` also gives `UNKNOWN`: it has no admission witness.

**Edited reference.** Change the starting count in `prime/oath.lock` to `1i64` and its checksum and oath hash no longer match. `check`, `prove` and `build` report `UNKNOWN`.

**Missing entry check.** Restore the lock and proof, then drop `requires n <= 10_000_000` from `prime_count_efficient` alone. The proof still covers the pinned interval, while the export now accepts larger inputs. `blood-oath build` keeps all runtime checks intact (`0 optimized in LLVM IR`), and requesting an individual site explicitly refuses the build:

```sh
blood-oath prove prime --opt-site 0.7.13 --opt-out dist-bad
```

```text
PROVED  example.prime_count_efficient
  O1          validated
  O2          refused x86_64-unknown-linux-gnu prime_count_efficient
  coverage  the proof does not cover the unrestricted export; no validated guard and fallback
```

Because the proof itself still succeeded, `prove` exits 0; [CI requiring a changed executable](docs/OPTIMIZATION.md#require-an-optimized-build-in-ci) must check `optimization.stage == "complete"` and `optimization.applied == true` in `--json` output.

## Get started

Use the Linux x86-64 tarball from [GitHub Releases](https://github.com/komplexkonjugat/blood-oath/releases) and put its `bin/` on `PATH` ([offline guide](docs/OFFLINE.md)). Or install [Blood 0.0.24](https://github.com/anomalyco/blood/tree/v0.0.24#get-started), its native build tools, Git, curl, tar and gzip. From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
blood-oath prove examples
```

## Guarantees and trust boundary

| Verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | 0 | The proof covers every permitted input (or the listed safety checks in an unmarked function). Blood's evaluator confirmed a normal return on the admission witness. |
| `REFUTED` | 1 | Blood's evaluator reproduced a concrete violation. |
| `UNKNOWN` or `CONDITIONAL` | 2 | The proof is missing or invalid, a [feature is unsupported](docs/SUPPORT.md), open conditions remain or a resource limit was reached. |

Proofs cover compiled Blood IR, with [independent soundness proofs](docs/PROGRESS.md#formal-rules-proved-sound) in Lean 4 rechecked by `nanoda`. We [test the emitted libraries](docs/PROGRESS.md#tested) and [trust](DESIGN.md#trust-boundaries) source lowering, BIR translation, the Blood Proof Kernel binary, the evaluator and LLVM/WebAssembly code generation.

## Roadmap

- **0.7.1: Blood ecosystem hardening.** Audit and harden Blood Oath against real Blood packages across the ecosystem.
- **0.8.0: Grounded binary translation validation.** Extend machine-checked validation from compiled Blood IR to source lowering, WebAssembly and core x86-64 machine code.
- **Toward 1.0:**
  - **0.9.0:** Algebraic data types, byte views, `char` and three outcomes for `fails`: return, failure or trap.
  - **0.10.0:** Full signed arithmetic and exclusive `mut` borrowing.
  - **0.11.0:** Collection contracts and concrete generics.
  - **0.12.0:** First-order algebraic effects.
