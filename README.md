<div align="center">

# Bloath

**Review the simple version. Optimize it beyond recognition. Keep the original guarantee.**

[White Paper](https://github.com/komplexkonjugat/bloath/blob/pub/whitepaper.pdf) · [Worked example](#a-worked-example) · [Get started](#get-started) · [Trust boundary](#guarantees-and-trust-boundary) · [Research](#research)

</div>

> [!WARNING]
> **Pre-alpha, unaudited software** targeting [Blood 0.0.29](https://github.com/anomalyco/blood/tree/v0.0.29). End-to-end source-to-binary verification covers supported single-export builds; see [What you trust](docs/PROGRESS.md#what-you-trust) for exact scope and platform assumptions.

Bloath brings **proof-backed rewriting**, **proof-directed optimization**, and **end-to-end verification** to [Blood](https://github.com/anomalyco/blood). Pin a simple reference implementation once in `oath.lock` and let a human or coding agent rewrite the algorithm beyond recognition. Bloath **formally proves** the rewrite matches **for every input the contract allows** without explicitly testing every edge case. Additionally it strips proven-redundant runtime checks, and validates the compiled WebAssembly (`.wasm`) or Linux x86-64 (`.so`) machine code directly against your Blood source so you won't even have to trust the compiler or LLVM to preserve that guarantee.

- **Proof-backed rewriting.** Pin a clear reference implementation once in `oath.lock`, then replace it with a radically different algorithm backed by a formal equivalence proof across the entire input domain; whoever rewrites the code cannot weaken what must be proved.
- **Proof-directed optimization.** Automatic safety proofs authorize the compiler to strip proven-redundant overflow, bounds, and divide-by-zero checks, delivering a **1.50x** geometric mean speedup across 20 real, randomly sampled ecosystem functions (up to **33.65x**) while leaving unmarked functions untouched.
- **Zero trust in the rewrite or the proof.** A **620-line** pure-Blood [Proof Kernel](kernel/core/) (`oath_kernel`, with compact `OKC1`/`OKP1` proof-graph certificates, cross-goal DAG sharing, and structured cuts) checks Bloath's native portable proof certificates standalone [in milliseconds](docs/BENCHMARKS.md), with no solver or Lean needed for proof checking.
- **Robust verification of the Proof Kernel and verifier.** Separate [Lean 4 soundness proofs](lean/README.md) establish the Proof Kernel's logic, source lowering, and binary translation rules using `{propext, Quot.sound}` only (all 3,726 `nanoda`-checked theorem roots), with core grounding and paper suites cross-checked by six independent proof checkers (`Lean`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- **Verified to machine code.** Checks the full chain from Blood source through compiled intermediate representation to final `.wasm` or Linux x86-64 `.so` bytes using the bundled **955 KB pure-Blood `bloath-e2ev`** validator (zero Lean at runtime): validates LLVM `-O3` output automatically and falls back to a structurally certified emitter when LLVM applies an unvalidated transform, with optional `bloath-lean` (`oath-replay`) available for independent Lean cross-checking.

## A worked example

[Get started](#get-started), then run these commands from [`release-examples/ecosystem/varint_len/`](release-examples/ecosystem/varint_len/) (one of five real third-party Blood functions proved, optimized and [benchmarked](release-examples/ecosystem/)).

### Review and pin the reference

We start from a real function in [adonm/bloodgate](https://github.com/adonm/bloodgate/blob/38ebc8b/cache_store.blood#L37-L45) (Apache-2.0): Protobuf LEB128 varint encoded length.

It's implementation is intuitive, easy to read and reason about for both humans and agents, but not as efficient as it could be.

Then just slap an `@oath` on the function:

```blood
namespace example

@oath
pub fn pb_varint_len(v: u64) -> u64 {
    let n: u64 = 1u64
    let x: u64 = v
    while x >= 128u64 {
        x = x >> 7u64
        n += 1u64
    }
    n
}
```

Then pin its behavior in `oath.lock`:

```console
$ bloath pin reference.blood --as example.pb_varint_len --project .
32341e1ef7900e8e16235e481dbf9e4bb7a0afb9df91d8ee55ebd6fef62539d2
```

`oath.lock` records the execution model, signature, full `u64` domain (`0` through `2^64 - 1`), reference source, and oath hash. Commit `oath.lock` before rewriting the code and don't let the rewriter modify it, so later changes cannot quietly weaken what must be proved.

### Optimize it beyond recognition

Now replace the shift-by-7 loop in [`varint_len.blood`](release-examples/ecosystem/varint_len/varint_len.blood) with 7 lines of branchless bit-smearing and a Mersenne mod-127 continuation-bit mask (zero loops, zero branches, **4.08x** faster inlined under Clang 23 `-O3`):

```blood
namespace example

@oath
@export("pb_varint_len")
pub fn pb_varint_len(v: u64) -> u64 {
    let x = v | (v >> 1)
    x = x | (x >> 2)
    x = x | (x >> 4)
    x = x | (x >> 8)
    x = x | (x >> 16)
    x = x | (x >> 32)
    1 + (((x >> 7) & 0x0102_0408_1020_4081) % 127)
}
```

So, is `0x0102_0408_1028_4081 % 127` right for every `u64` from `0` to `2^64 - 1`, or is one bit off? Nobody wants to review that, and you probably shouldn't take an agent's word for it either. Sure, you could write property-based tests. You could fuzz it.

But there is a better way...

### Prove equivalence

Print the exact theorem `varint_len.proof` needs to prove:

```console
$ bloath goals .
import loops

theorem entry(v: Nat, h: machine.Holds(machine.both(machine.le(0,v),machine.le(v,18446744073709551615)))) ->
  loops.EqualRuns(
    fn (k: Nat) =>
    machine.guard(machine.le(v,machine.capacity(64)),
      loops.visits(machine.And(Nat,Nat),fn (s: machine.And(Nat,Nat)) =>
      fn (more: (machine.And(Nat,Nat) -> machine.Run)) =>
      (fn (s1: Nat) =>
      machine.branch(machine.le(128,snd(s)),
        machine.guard(machine.lt(7,64),
          machine.guard(machine.le(s1,machine.capacity(64)),
            more(pair(s1,machine.quotient(snd(s),Succ(machine.capacity(7))))))),
        machine.returned(fst(s))))(machine.add(fst(s),1)),k,pair(1,v))),
    fn (k: Nat) =>
    ... /* branchless bit-smear and mod-127 guards and expression */) {
    ?
}
```

Then have an agent write the sibling proof [`varint_len.proof`](release-examples/ecosystem/varint_len/varint_len.proof) ([`.proof` language guide](docs/PROOFS.md)). All `.proof` files are untrusted; if a single step is wrong, the kernel rejects it:

```text
import loops
import normalize
import invariants
import mersenne

attach entry := fn(v,h) =>
    let fit = in_domain64(v,h);
    let p: pow2(7) == 128 = by_word;
    rw(fit,symm(p),by_bv(stride_loop(64,v,6,7,9,1,fit,refl,refl,refl,refl)))
```

Check the proof against the pinned `oath.lock`:

```console
$ bloath prove .
PROVED  example.pb_varint_len
  verifier    Bloath 0.9.0
  compiler    Blood 0.0.29 (e81cbcb1b714fe58b5f7105029795fb684385674)
  model       oath-bir-v4 x86_64-unknown-linux-gnu
  checker     oath_kernel (OKC1/D)
  axioms      none
  BIR v33     79840568960219d055d1f68c7719f24c4bccbea502e2efc82458c264e71455ed
  std-store   af55e8a4eb91dd96cabb8a50f095685e9548faab2680d7e3b9a80af581219a08
  oath hash   32341e1ef7900e8e16235e481dbf9e4bb7a0afb9df91d8ee55ebd6fef62539d2
  reference   oath.lock:example.pb_varint_len
  impl        6bed61456259f48d04ae956758f48e45010a0448dfe83c2e1dc6f27a8517dcc4
  subject     2ced49ffb12e7ff09cd47c4959b3f729a24fa61c354d46b6ca480d4730efb598
  evidence id 69acb2dd8cb4c54d93121bd00dc21e775661af20884a2b29cbf5280d3b25e562
  contract    example.pb_varint_len
              (no explicit clauses)
  proof       both return normally and agree on 0..18446744073709551615; admission at [0]
  kernel      11 modules, 50324 nodes, 890001 ticks, 151877 rows; 40816 OKS1 / 633476 OKP1 bytes
```

Bloath checks `varint_len.proof` from scratch in the Proof Kernel, proving both functions terminate safely and return identical `u64` values for every one of the `2^64` inputs (confirmed on an admission witness).

### Validate the compiled machine code

A source or IR proof still trusts the compiler and LLVM unless you check the final binary. Build with `--require-translation` to validate compilation from Blood source all the way to the delivered Linux x86-64 `.so` and WebAssembly `.wasm` bytes ([step-by-step guide](docs/OPTIMIZATION.md#require-a-checked-translation)):

```console
$ bloath build . -o checked \
    --require-translation x86_64 "$native_pin" "$native_bundle" \
    --require-translation wasm32 "$wasm_pin" "$wasm_bundle"
built checked/entry.so (x86_64-unknown-linux-gnu)
built checked/entry.wasm (wasm32-unknown-unknown)
translation VALIDATED x86_64-unknown-linux-gnu structural blood_entry (key ..., artifact ...)
translation VALIDATED wasm32-unknown-unknown structural pb_varint_len (key ..., artifact ...)
```

Bloath validates LLVM `-O3` output automatically (falling back to a structurally certified emitter if LLVM applies an unvalidated transform) and refuses to publish if either target fails.

> [!NOTE]
> Note that at no point in this process did you need to trust the agent performing the optimization, **nor the agent writing the proof**.
> It is literally mathematically impossible for them to break the oath.

### When something goes wrong

**Subtle 64-bit bug.** Drop one line from `varint_len.blood` (`x = x | (x >> 32)`). Every single 32-bit input (`0` through `4,294,967,295`) still returns the right byte length, so ordinary unit tests pass. The proof fails with `UNKNOWN`, and `bloath refute` automatically finds a failing 64-bit input:

```console
$ bloath refute . example.pb_varint_len --out varint_bug.ocv
REFUTED  example.pb_varint_len
  verifier    Bloath 0.9.0
  compiler    Blood 0.0.29 (e81cbcb1b714fe58b5f7105029795fb684385674)
  model       oath-bir-v4 x86_64-unknown-linux-gnu
  evaluator   blood.eval (OCV2)
  checker     oath_kernel (OKC1/D)
  axioms      none
  BIR v33     4fdd67cf47c78022e3f19e78bf31e3550a4d63d669fc3948ee66c2a001f2c289
  std-store   af55e8a4eb91dd96cabb8a50f095685e9548faab2680d7e3b9a80af581219a08
  oath hash   32341e1ef7900e8e16235e481dbf9e4bb7a0afb9df91d8ee55ebd6fef62539d2
  reference   oath.lock:example.pb_varint_len
  impl        11853a43654b50bbd6bbfd8e08447f9c1a5d27bdb53131d7046d52f1e8adffef
  subject     d1e64e3b52c848264438d846e9cbbbeb79b67e04937df577db5c1bc91e5ea278
  evidence id 43cd5b786df84d0f82dfebd5ca1062654e66fcebdd39df21e99c41dce85a2641
  contract    example.pb_varint_len
              (no explicit clauses)
  kernel      9 modules, 36650 nodes, 522114 ticks, 114423 rows; 32451 OKS1 / 470141 OKP1 bytes
  input       v = 4611686018427387904
  expected    9 (checked)
  observed    5
  at          ./varint_len.blood in example.pb_varint_len
  evidence    varint_bug.ocv
$ bloath replay . example.pb_varint_len varint_bug.ocv
REFUTED  example.pb_varint_len
  ...
  input       v = 4611686018427387904
  expected    9 (checked)
  observed    5
  at          ./varint_len.blood in example.pb_varint_len
  evidence    varint_bug.ocv
```

**Faulty proof or tampered lock.** A wrong proof step, hole (`?`), or edited `oath.lock` returns `UNKNOWN` and blocks the build:

```console
$ bloath prove .   # after replacing the proof step in varint_len.proof with ?
UNKNOWN  example.pb_varint_len
  verifier    Bloath 0.9.0
  compiler    Blood 0.0.29 (e81cbcb1b714fe58b5f7105029795fb684385674)
  model       oath-bir-v4 x86_64-unknown-linux-gnu
  checker     oath_kernel (OKC1/D)
  axioms      none
  ...
  reason      ./varint_len.proof:9:5 in entry [hole]: a complete term is required here
$ bloath prove .   # after editing oath.lock
UNKNOWN  .
  verifier    Bloath 0.9.0
  compiler    Blood 0.0.29 (e81cbcb1b714fe58b5f7105029795fb684385674)
  model       oath-bir-v4
  checker     oath_kernel (OKC1/D)
  axioms      none
  reason      invalid or altered oath.lock at .../oath.lock
```

### More real-ecosystem rewrites

Four additional third-party Blood functions are pinned, rewritten, proved, and analyzed (including an honest Clang 23 `-O3` comparison showing where LLVM already beats a bit-hack) in [`release-examples/ecosystem/`](release-examples/ecosystem/):

| Source | Function | Rewrite | Domain | vs. Clang 23 `-O3` |
|---|---|---|---|---:|
| [`nicosuave/iceblood`](release-examples/ecosystem/slots_of/) | `slots_of` | SQL `DISTINCT` 56-iteration doubling loop -> `n + (n - 1) / 3` + bit-smear | `0..3*2^60` | **2.89x** |
| [`gustavominions/libopus-blood`](release-examples/ecosystem/frame_samples/) | `frame_samples` | Opus TOC nested branches + divisions -> 2-stage 64-bit bit-packed LUT | `256` bytes | **1.38x** |
| [`mattmartinez/Murmur`](release-examples/ecosystem/value_size/) | `value_size` | OpenType GPOS 8-iteration bitmask loop -> 1-line Mersenne mod-31 expression | `2^64` inputs | 1.06x |
| [`Coobyk/bzapfast`](release-examples/ecosystem/ilog/) | `ilog` | RFC 6716 `EC_ILOG` 64-iteration bit-length loop -> branchless bit-smear + SWAR popcount | `2^64` inputs | 0.92x (LLVM `lzcnt` wins) |

## Get started

Use the pure-Blood Linux x86-64 tarball (`bloath-0.9.0-...tar.gz`, bundling `bin/bloath`, `bin/bloath-e2ev`, and `bin/std-store-oath` with zero Lean) from [GitHub Releases](https://github.com/komplexkonjugat/bloath/releases) and put its `bin/` on `PATH` ([offline guide](docs/OFFLINE.md)). An optional companion archive (`bloath-lean-0.9.0-...tar.gz`) provides the independent Lean-compiled `oath-replay` cross-checker via `OATH_REPLAY`. Or install [Blood 0.0.29](https://github.com/anomalyco/blood/tree/v0.0.29#get-started), its native build tools, Git, curl, tar and gzip. From the repository root:

```sh
blood run integration/build.blood -- --release
export PATH="$PWD/build/bin:$PATH"
bloath prove release-examples/ecosystem/varint_len
bloath guide
bloath diagnose release-examples/ecosystem/varint_len --json
```

## Guarantees and trust boundary

| Verdict | Exit | Meaning |
|---|---:|---|
| `PROVED` | 0 | For a contract or oath, the proof covers every input the contract allows and Blood's evaluator confirmed a normal return on the admission witness. In local safety mode (`mode: "safety"`), every modeled arithmetic and bounds check is discharged (or the function is guard-free), with no termination proof or admission witness. |
| `REFUTED` | 1 | Blood's evaluator reproduced a concrete violation, independently replayable via `oath-replay --ocv`. |
| `UNKNOWN` or `CONDITIONAL` | 2 | The proof is missing or invalid, a [feature is unsupported](docs/SUPPORT.md), open conditions remain, a required translation was refused or a resource limit was reached. |

Binary translation validation is reported separately (`translation.status: "VALIDATED"`) and binds the exact SHA-256 digest of each delivered `.wasm` or `.so` file. Ordinary project builds stop at compiled IR; unsupported language features (`fails`, ADTs in equivalence proofs, `mut` equivalence, effects) return `UNKNOWN` rather than a silent pass. Exact caller ABI, installation, Proof Kernel implementation, and hardware assumptions are listed in [What you trust](docs/PROGRESS.md#what-you-trust) and [DESIGN.md](DESIGN.md#trust-boundaries).

## Research

Three formal papers, a companion note, and their self-contained Lean 4.37.1 formalization and 620-line pure-Blood kernel implementation live on the [`pub`](https://github.com/komplexkonjugat/bloath/tree/pub) branch (Working Drafts, 2027-01-01):

| Paper | Description | Main result |
|---|---|---|
| [Exact proof-size bounds for existential invariant interfaces](https://github.com/komplexkonjugat/bloath/blob/pub/kernel.pdf) (24 pp.) | The Lean reference checker is proved byte-sound. The 620-line pure-Blood checker is differentially tested against it. With clients and links fixed, adding `n` bytes to an assumption-free producer's proof adds just `n` bytes overall, regardless of fan-out. | For a family of 1-row projections `A ⊢ B`, let `H_d = ∃R₁…∃R_d.A`. Proving `A ⊢ H_d` and `H_d ⊢ B` as closed facts in one table takes at least **`2(d+1)` private rows** before answer selection, even with cuts, induction and DAG sharing. The bound is tight up to capacity. |
| [An ordinal classification of compositional predicate interfaces](https://github.com/komplexkonjugat/bloath/blob/pub/interfaces.pdf) (25 pp.) | Predicate depth counts nested existential binders, ignoring data quantifiers and folds. Even at a fixed external predicate, a universal operator separates every strict rank increase. For depth-`k` tables (`k ≥ 1`), scope returns lift rank from `ω^(k-1)+1` to `ω^k`. | On finite binary trees, composing intuitionistic predicate interfaces is noncommutative. Depth `1` then `2` fits at depth `2` (`1+ω=ω`), but `2` then `1` can escape it (`ω+1>ω`). Class inclusion matches **ordinal order below `ω^ω`**; depth `i+1` adds `ω^i` on the right in execution order. |
| [From finite tests to strategies in weak simulation](https://github.com/komplexkonjugat/bloath/blob/pub/simulation.pdf) (23 pp.) | In this binary model, matching all finite traces suffices for simulation if silent moves are never consecutive. With up to two in a row, indexed states and listed moves, extracting a response tree from finite tests is equivalent to weak König's lemma. | Against one-state bit broadcast (exits everywhere, ≤1 visible & ≤1 silent move per source state), `observations + all finite tests → simulation` is constructive for isolated silent moves. Allow **two in a row** and the rule is equivalent to **countable constant domains**. |
| [Supplementary note: Signed play, extraction, and graph coding](https://github.com/komplexkonjugat/bloath/blob/pub/signed-games-note.pdf) (10 pp.) | One fixed simulation predicate captures first-order tree games. Under excluded middle, each stage can express more. If one first-order catalogue supplied strategy graphs for all viable states of all tree games, every finite stage would be first order. | For one fixed formula encoding first-order tree games, `positive signed viability → a strategy graph exists` is equivalent to **graph-valued dependent choice**. Over all formulas, `truth in some predicate extension → positive viability` is equivalent to **excluded middle**. |

All four papers link directly to their reproducible Lean 4.37.1 formalization ([`pub/lean/`](https://github.com/komplexkonjugat/bloath/tree/pub/lean), 12 paired `Challenge`/`Solution` suites rechecked across six checker configurations permitting only `propext` and `Quot.sound`, with recursive propositions eliminated strictly into `Prop`) and the standalone 620-line pure-Blood implementation ([`pub/blood/`](https://github.com/komplexkonjugat/bloath/tree/pub/blood), 362 single-frame plus 258 proof-graph/job lines; differentially tested against the proved Lean reference checker).

## Roadmap

- **0.10.0:** Redesigned declarative `.proof` language and interactive proof-feedback protocol (Blood-native expressions, proof holes, step-level failure diagnostics, and incremental goal checking compiling to the unchanged 620-line kernel; exact scope TBD pending research).
- **0.11.0:** Algebraic data types, byte views, `char`, three outcomes for `fails` (return, failure, or trap), unified typed `pin` and equivalence across multi-argument and compound signatures, and path-sensitive guard and control-flow proof automation.
- **0.12.0:** Full signed arithmetic, IEEE-754 floats, SIMD, exclusive `mut` borrowing, checked callee summaries, and zero-`.proof` automatic equivalence tactics.
- **0.13.0:** Contracted `std` library summaries, collection contracts, concrete generics, and closures.
- **0.14.0:** First-order algebraic effects (`needs`/`provide`) and scoped `CONDITIONAL` verification around FFI and OS boundaries.
