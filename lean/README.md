# Independent soundness proofs for `OathKernel`, BIR and final binaries

This standalone project uses Lean 4.37.1 and its standard library. The
[toolchain](lean-toolchain) and [CI archive](../.github/workflows/lean.yml)
are pinned. There are no package dependencies. The ordinary Bloath
build, tests and verifier work without Lean. A required translation
uses the compiled [final-binary Replay](#final-binary-replay) executable.

From `lean/`, run the clean build, axiom audit and standalone tests:

```sh
lean --run Verify.lean
```

For the independent Lean reference checker and standalone proof-graph replay:

```sh
lake build oath-replay
.lake/build/bin/oath-replay CERT.okp [--fuel N]
.lake/build/bin/oath-replay PIN.pin PROOF.pay [--fuel N]
.lake/build/bin/oath-replay --compact PIN.pin COMPACT.1 COMPACT.2 [--fuel N]
.lake/build/bin/oath-replay --okc CERT.okc
```

Exit 0 means the certificate expanded cleanly (for `OKP1`, Codec C/D, or `OKC1`)
and passed `OathKernel.GraphCheck.checkGraph` with zero residual obligations
(and, for `OKP1`, `OathKernel.Dependent.replay` establishing `Oath.GraphDerivable`;
for `OKC1`, exact `pinDigest` match and zero grant mask);
1 means rejection; 2 means a usage or file error. `--fuel N` lowers the budget
(0..16,000,000). Zero always refuses. Legacy standalone module/graph wire formats
have been removed; the surface `.proof` semantics modules in `Oath/` are kept
solely for `OathKernel.Dependent` and the BIR adequacy theorems.

## Checking a program and an edit

The [independent validator](Oath/BIR/Validate.lean) reads the same
statement graph and certificate as Blood, uses `OathKernel` proof-graph checking and
reconstructs the required entry from the linked bytes. Give it the
package-qualified names, platform and approved oath hash directly.
Digests in a producer's report are useful for comparing results.
The consumer chooses the program, the reference and the pin.

After building the distribution and `oath-replay`, run from `lean/`:

```sh
p=../build/bin/proofs
check=.lake/build/bin/oath-replay
host=x86_64-unknown-linux-gnu
hash=3a5cc25d8439c4da2da87cf6cd76056cbc633755e25e594c0d053cf16485b362
"$check" --direct "$p/prime-count.oks" "$p/prime-count.okp" \
  "$p/prime-count.ref.bir" "$p/prime-count.bir" --expect-oath "$hash" \
  --reference-entry oath_input:direct.prime_count_reference \
  --entry example:example.prime_count_efficient --platform "$host" \
  --domain 0:10000000 --witness 0 --opt 0.8.13
```

`--direct` reconstructs the [reference oath hash](../docs/OATHS.md#direct-blood-reference-oaths)
from the model, ABI, interval and reference BIR. It checks the ordered
comparison, including the two different loop bodies. `--opt` asks the
checker to derive the edited bytes. It prints the offsets `1616` and
`1626` for the two fields of this single load and the candidate SHA-256.
Repeat `--opt` with distinct coordinates for a batch. All sites refer to
the original image. Supply one candidate file after the last coordinate
to check the entire proposed image. Omit `--opt` to check just the
original comparison.

To supply the actual candidate and release links, first run the
[native build](../docs/OPTIMIZATION.md#7-emit-the-library) in
`release-examples/`. Then, back in `lean/` with the same variables:

```sh
d=../release-examples/dist-native
cmp "$p/prime-count.bir" "$d/original.bir"
"$check" --direct "$p/prime-count.oks" "$p/prime-count.okp" \
  "$p/prime-count.ref.bir" "$d/original.bir" --expect-oath "$hash" \
  --reference-entry oath_input:direct.prime_count_reference \
  --entry example:example.prime_count_efficient --platform "$host" \
  --domain 0:10000000 --witness 0 --opt 0.8.13 "$d/candidate.bir" \
  --release "$host" prime_count_efficient "$d/release.bir" "$d/optimized.bir"
```

For WebAssembly, set `d=../release-examples/dist-wasm` and use
`--release wasm32-unknown-unknown prime_count_efficient` with that directory's
two release links. Keep `--platform "$host"` for the original proof.
`Library correspondence ... (all represented inputs)` means the
release BIR pair matches the verified pair and the proof covers all
represented calls. These links precede Blood's Wasm branch pruning.
The [Blood implementation](../oath/opt_prune.blood) separately checks the
folded array length test and recovers the edit offsets in the shorter
frame. Pruning and [binary checks](../docs/BENCHMARKS.md#proof-directed-optimization)
are outside this release BIR theorem. Checking the delivered file takes
a separate target pin and delivery.

Two other modes use the same `--opt` and `--release` syntax:

```sh
"$check" --total "$p/export-search.oks" "$p/export-search.okp" \
  "$p/export-search.bir" --entry example:example.binary_search \
  --platform "$host" --leaf example:example.midpoint_u32 --opt 0.3.6

lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
"$check" --bir "$p/lower.oks" "$p/lower.okp" "$p/lower.bir" \
  ../examples/slices/lower.oath --expect-oath "$lower" \
  --entry example:example.binary_search --platform "$host" \
  --spec-module 3 --leaf example:example.midpoint_u32 --opt 0.3.6
```

- `--total` checks [normal termination for every represented argument](Oath/BIR/Generic/ImmutableTotal.lean).
  The all-zero arguments, empty slices and zero-filled fixed arrays
  provide the admission witness. The helper is part of the checked link.
- `--bir` uses the named [oath manifest](../docs/OATHS.md) and a zero-based
  specification module index. The slice oath selects the safety domain,
  result bound, exactness condition and function. Here it also specifies
  the insertion position for sorted inputs. Its length limit restricts
  optimization to that domain. `--release` requires separate coverage
  and refuses this request with `uncovered export`.

For an example outside the distributed graphs, run the
[tile border comparison](../docs/OATHS.md#direct-blood-reference-oaths)
at the repository root, then return to `lean/`:

```sh
border=14fdb33a10deff660628ffda990b817cc9d8d3aa2ec368ea46e27198027c474b
"$check" --direct ../build/border.oks ../build/border.okp \
  ../build/border.ref.bir ../build/border.bir --expect-oath "$border" \
  --reference-entry oath_input:tiles.edges --entry oath_input:tiles.frame \
  --platform "$host" --domain 0:1000000 --witness 5 --opt 0.0.10
```

The [workflow](../.github/workflows/lean.yml) also checks the same
subtraction against a mathematical oath with `--bir` and `--spec-module 1`.
The supported scalar layout is unary `i64 → i64`, with the domain and
value at slots 202 and 203 and a witness at most 64. Both routes use
the general theorems below. The checker needs no Lean module for `tiles`.

### Other standalone modes

The [command parser](Main.lean) lists the exact arguments. Each mode
requires the consumer to choose its own inputs.

| Mode | Additional check |
|---|---|
| `--contract` | Bind a single-module `OKS1`/`OKP1` graph to a BIR entry and a consumer-supplied JSON contract. |
| `--descriptor` | Match the entry, platform, expected oath hash and admission witness against a decoded image. |
| `--equiv`, `--swap` | Check an ordered comparison with an `OKS1`/`OKP1` graph, both images, both oath manifests, a common oath hash and the selected roots and helpers. |
| `--safety-plan ORIGINAL.bir SAFETY.plan --entry PKG:NAME` | Check a local safety plan. Add `--edited EDITED.bir`, `--inferred INFERRED.plan` and the selected `DEFINITION.BLOCK.PC` coordinates as applicable. |
| `--ocv` | Check one `OCV1` scalar contract violation against the supplied BIR. |

For `--bir`, `--direct` and `--total`, repeat `--opt` for distinct sites
in the same original image. Supply the candidate and optional release
pair after the complete list. A successful `--release` check ends at BIR.

To check an `OCV1` scalar contract violation recorded by `bloath refute`
with `--out failure.ocv --emit-bir`:

```sh
.lake/build/bin/oath-replay --ocv failure.ocv failure.bir \
  --entry "$entry" --platform "$host" --binding "$subject" \
  --point "$point_json" --contract
```

The point is a JSON array in parameter order, with the consumer's subject
digest. Legacy embedded-graph `OCV2`/`OCV3` formats were removed; the
checker reconstructs the violation at the point without reopening Blood.

## Final-binary Replay

For a single closed export, start with a separately approved `PIN_DIR`
and an untrusted `BUNDLE_DIR` for each target:

```sh
check=.lake/build/bin/oath-replay
"$check" --wasm-ground "$wasm_pin" "$wasm_bundle"
"$check" --native-ground "$native_pin" "$native_bundle"
```

Both forms accept `[--cached] [--sidecar FILE]` in that order. Cached
Replay performs the same checks. A supplied index must match the one
recomputed from the file. The result remains valid without the hint.
`CHECKED` identifies the target mode, symbol, selected route and whether
the run was fresh or cached. To bind the files to a current checkout
and install them together, use [a required build](../docs/OPTIMIZATION.md#require-a-checked-translation).

The [readers](Main.lean) check the exact directory contents. See
[AcceptanceGates](Checks/AcceptanceGates.lean) for a producer that builds
both deliveries from fresh release links.

| Files | Requirements |
|---|---|
| `selection`, `source.0`, `source.1`, … | In both directories. Newline-terminated selection: `wasm-ground-v1` or `native-ground-v1`, source validator, `[package:]namespace.function`, export, comma-separated argument widths, `llvm` or `structural`, `safety` or `reference`, then one relative Blood path per line. Each path names the corresponding numbered input, including package descriptors. |
| `toolchain`, `installation` | The exact [Wasm32](Oath/Wasm/Replay/Pin.lean) or [x86-64](Oath/X64/Replay/Pin.lean) descriptors in both directories. The native checker descriptor includes `no LTO`; a required native build separately records its actual ThinLTO capture profile. |
| `original.bir`, `edited.bir`, `batch`, `release.bir`, `optimized.bir` | In both directories. One `definition.block.pc` per line in the batch, empty for an unchanged pair. Reconstruct the sites on the original and the corresponding edits on the target link. |
| `entry.so` or `baseline.wasm` and `entry.wasm` | In both directories. For a structural retry after a refused offer, include `declined.so` or `declined.wasm` in both. The Wasm delivery also carries `digests`, the concatenated SHA-256 values in [`Pin.measure` order](Oath/Wasm/Replay/Validate.lean). |
| `safety` | The delivery adds `safety.plan` and, for mixed inventories, `inferred.plan`. |
| `reference` | Both directories include `oath.lock`, `oath.hash`, `reference.bir` and `statements.oks`. The delivery adds `proof.okp`. Replay verifies `OKS1`/`OKP1` through `OathKernel.Dependent.replay` and `OathKernel.GraphCheck.checkGraph`. |

Both source selectors accept `scalar`, `control`, `numeric` or `compose`.
Wasm also accepts `aggregate`. The composed entry adapters take word
arguments. Model-level results about memory and slices have separate
entry premises. [Source composition](Oath/Source/Compose.lean) checks
the original bytes before transport across the verified and release
pairs. The [fallback decision](Oath/Ground/Fallback.lean) validates an
LLVM `-O3` offer first. After source acceptance, a missing or declined
offer triggers structural emission and validation under the same key.
Grouped-turn and tail SIMD loops are outside LLVM validation.

[`Wasm.Replay.end_to_end`](Oath/Wasm/Replay/Validate.lean) and
[`X64.Replay.end_to_end`](Oath/X64/Replay/Validate.lean) relate the exact
delivered image to the selected source under the route's installation
and execution hypotheses. [Refinement](Oath/Ground/Composition.lean)
preserves the input domain and reflects target observations into the
source. Termination and progress use their own premises. See
[what you trust](../docs/PROGRESS.md#what-you-trust) before loading a
module or an ELF `ET_DYN` shared object.

<a id="certification-coverage"></a>

## What the independent checks cover

To derive a machine execution we need an accepted proof, a validated
binding to BIR and an interpretation of the specification. For example,
[`checked_immutable`](Oath/BIR/ImmutableRoots.lean) quantifies
over the bytes, checked graph and request. To apply it to a particular
binary search, we must still establish all three premises.

| Check | Routine verification with `--external`, proofs and Blood |
|---|---|
| Universal proofs | Lean and `nanoda` check `OathKernel` soundness, `OathKernel.Dependent.Bridge` (`replay_derives` into `_root_.Oath.GraphDerivable`), surface `.proof` semantics, BIR adequacy, substitution, pointwise refutation, [reference agreement and optimization](#from-a-checked-graph-to-an-optimized-program), [translator refusals](#fault-controls), source validation and the two final-binary checks. |
| Individual certificates and counterexamples | Compiled `oath-replay` checks `OKP1`, raw `G 03`, Codec C/D, and `OKC1` certificates (expanding streams, checking `pinDigest`, and refusing nonzero residuals/masks), plus `OKS1`/`OKP1` ground replay bundles and `OCV1` counterexamples. |
| Kernel smoke suite | `Refusal.lean` checks universal refusals and bounded BIR observations under a 3.5 GiB peak RSS gate. |

All legacy per-artifact `OCS`/`OCP`/`OGS`/`OGP` replay scripts and the
`--full-artifacts` flag have been removed. Universal soundness proofs do not
depend on reducing large example tables.

## Reproduce the full comparison

Run from `lean/`:

```sh
lean --run Verify.lean --external
```

With an optional proof directory and Blood executable:

```sh
export LEAN_NUM_THREADS=2 OATH_X64_LLVM=1 OATH_WASM_TOOLS=1
export OATH_BLOOD="$(realpath ../build/bin/bloath)"
lean --run Verify.lean --external ../build/bin/proofs "$OATH_BLOOD"
```

Omit `--external` to skip `nanoda`. Both modes need GNU `/usr/bin/time` for the
resident-memory gate. The [driver](Verify.lean) builds `Oath`, `OathKernel`,
`OathKernel.Dependent.Bridge`, `Oath.BIR.KernelWire`, all `Audit.lean`/`Refusal.lean`
imports, `oath-replay`, `oath-tests`, and `oath-inventory`, runs `Audit.lean`,
rebuilds `Refusal.lean` under the memory gate, runs `oath-tests`, and optionally
runs `External.lean` (`oath-inventory` + `nanoda_bin`) and the six-kernel comparator.

The `0.9.0` Lean verification checks all imported `Oath` and `OathKernel`
declarations (including private lemmas and non-theorem `OathKernel` definitions,
with `Classical.choice` exempted only on unreferenced compiler-generated internal
`match_*.splitter` helpers unreachable from any root), plus the constructive
theorem roots exported via `External.lean` (`theorems.tsv`). Every exported
theorem root and its entire dependency closure depends only on `propext` and
`Quot.sound` (zero `Classical.choice`, zero `WellFounded.fixF`, zero `sorryAx`,
zero non-`Prop` `Acc.rec`). The `Oath` and `OathKernel` modules contain no axiom
declarations.

## What is proved

- [Syntax](Oath/Syntax.lean) fixes the 25 signatures. Local indices are
  relative to binders and global slots absolute. Universes are indexed by
  naturals; the wire format permits explicit levels 0–31, so `U 31 : U 32`.
  `signature_formed` checks formation of each primitive's actual type by
  kernel reduction of `declare` in the empty environment.
- [Reduction](Oath/Reduction.lean) and [conversion](Oath/Conversion.lean)
  give parallel β/ι/δ a diamond and prove confluence, separation of rigid
  heads and injectivity. There is no η or equality reflection.
- [Typing](Oath/Typing.lean) takes the synthesized type modulo conversion.
  A declaration additionally checks formation of the specified type.
  [Preservation](Oath/Preservation.lean) recovers the parameters and
  indices omitted by the reducer via typed inversion, including the
  dependent second projection and based path induction.
- [Consistency](Oath/Consistency.lean) uses a unary logical relation on
  syntax. [Codes](Oath/Universe.lean) interpret each universe using only
  earlier levels. [Primitive realizability](Oath/Primitives.lean) covers
  the entire fixed signature. Each semantic extension can interpret even
  an opaque theorem by its checked witness; syntactic conversion can
  unfold only definitions. No derivable prefix has a closed inhabitant of
  `Id Bool True False`.
- [Checking](Oath/Module.lean) expands bounded acyclic tables, checks each
  occurrence in context, starts with an empty environment and consumes
  exactly one proof per opaque declaration (`Derives.counts` also proves
  the resulting slot and proof counts). Successful operations carry
  erased derivations. The surface `.proof` semantics preserve typing and
  prefix consistency; checking is performed exclusively by `OathKernel`
  (`OathKernel.Dependent.replay`). [The corollary](Oath.lean)
  supplies `Valid.take`, `Derives.no_contradiction`, `Red.opaqueSlot` and
  `opaque_ne_rigid`.

[Audit.lean](Audit.lean) prints the headline dependencies and checks every
declaration of the imported `Oath` and `OathKernel` formalizations,
including private lemmas and non-theorem definitions. It also checks the theorems in
[`Checks.Multisite`](Checks/Multisite.lean) and pins the exact non-shadowed
type of `OathKernel.Dependent.replay_derives` (concluding `_root_.Oath.GraphDerivable g`).
In `subopcodes32`, the kernel reduces the v33 decoder on lane tags 20 and 21 and
binary tags 37 through 39. Each yields the original bytes as an opaque effect with
no editable fields. Lane tag 22 and binary tag 40 fail to decode, with
the same binary limit for scalar and lane operations.
Only `propext` and `Quot.sound` are allowed on all theorems and reachable
dependencies (`Classical.choice` is exempted only on unreferenced compiler-generated
internal `OathKernel` match splitters, none of which are reachable from any root).
The audit fails on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
`WellFounded.fixF`, non-`Prop` `Acc.rec`, or any other axiom.
Separately, [`Refusal.budget`](Refusal.lean) caps the BIR observations at 512 steps
and 8,192 literal bytes. The word refusal theorems quantify over any
matching byte sequence. These limits apply to the small kernel examples
only.

### Checked imports and relocation

The surface [graph semantics](Oath/Graph.lean) start at `Valid.start` and
define `history` (depth-first postorder keeping the first occurrence of shared
dependencies) and `layout`. The [bridge](OathKernel/Dependent/Bridge.lean)
constructively proves `OathKernel.Dependent.GraphDerivable g → _root_.Oath.GraphDerivable g`
under `{propext, Quot.sound}` only, connecting `OathKernel.Dependent.replay`
(backed solely by `OathKernel.GraphCheck.checkGraph`) to `Oath.GraphDerivable`.
The [graph rules](../kernel/RULES.md#checked-imports) give a worked example.

- [Relocation](Oath/Relocation.lean) commutes with local renaming,
  substitution and instantiation. An `Embedding` requires each source
  binding at its translated address, with relocated type and body and
  the same transparency. The address map need not be monotone. Reduction,
  conversion, typing and `Derives` transport along such an embedding;
  for new declarations the map must append the suffix in order.
  `Segments.chainRelocated` composes that result with a derived prefix.
- `Block.bounds` and `table_reloc` give an equivalence at each declaration
  boundary: table expansion succeeds before relocation exactly when it
  succeeds afterwards, with the translated result. `table_bound` covers
  globals even in unused nodes. `LocalTables.counts` gives the exact
  witness count per module.
- `GraphDerivable` characterizes graph admissibility,
  successful local tables in each module's original numbering, and
  ordinary `Derives` from the empty prefix to a valid environment for
  the relocated statements and proofs. [OathKernel.Dependent.replay](OathKernel/Dependent/Graph.lean)
  discharges proof-graph obligations through `OathKernel.GraphCheck`.

### Simultaneous substitution

The [rewrite algorithm](Oath/Rewrite.lean) keeps a term and its pending
arguments in `Batch P`. Its erased proof establishes `P` for the term
after substitution. `pushMany` specifies the mapping from de Bruijn
indices to terms, newest argument first. `action_replace` proves the
mapping at cutoff zero, and `action_up` proves its behavior under a
binder. The executable uses `pick` on this depth-bounded list and
`rewrite` on the term. It charges each visit, including the lifts of
open replacements. `Batch.finish` realizes the substitution on the
shared fuel counter. With no pending arguments it returns immediately.

- In [weak-head reduction](Oath/Weak.lean), `Red.betaMany` uses ordinary
  β and `inst_up` to justify one more application. Only a visible lambda
  can be passed back to a callee's caller with arguments pending.
- In [synthesis](Oath/Infer.lean), `Ty.appMany` uses `Ty.app` after the
  next domain has been instantiated and the argument checked. A syntactic
  Π can expose that domain immediately. Other heads require `finish`
  before reduction. Checks of arguments and eliminator scrutinees start
  separate traversals and spend fuel from the same run.

Neither lemma adds a reduction or typing rule. Both remain in the surface
`.proof` semantics and are exported for independent checking.

## Real proofs by Lean kernel reduction

Legacy standalone module/graph kernel-replay scripts were removed together with
the legacy wire formats. Universal soundness proofs and the `Refusal` kernel
smoke suite run on every `Verify.lean` invocation.

## Scalar BIR adequacy

All adequacy proofs below quantify universally over decoded bytes, checked
`OathKernel` proof graphs (`OathKernel.Dependent.replay_derives` into
`_root_.Oath.GraphDerivable`), and consumer-supplied
[specifications](Checks/Certificates.lean) (domain, postcondition, interface,
and admission input). No instructions, successor lists, or guard sites come
from the certificate.

| Theorem | Guarantee for the decoded entry | Admission witness |
|---|---|---|
| `remaining_semantics` | For `x,y < 256`, return `60-x-y` if `x+y ≤ 60`; deny exactly when `x+y > 60`. | `(0,0) → 60` |
| `midpoint_semantics` | For `lo,hi < 2^32`, return `⌊(lo+hi)/2⌋` satisfying all five `Mean` conjuncts if `lo < hi`; deny exactly when `hi ≤ lo`. | `(0,1) → 0` |
| `double_semantics` | For every natural `x ≤ 1000000`, `x` is representable and the nonnegative `i64` entry returns `2*x`. | `5 → 10` |
| `countdown_semantics` | For `x < 256`, return `0` when `x > 0`; deny exactly when `x = 0`. | `1 → 0` |
| `repeated_semantics` | For every natural `x ≤ 1000000`, the loop finishes normally with `2*x`. | `3 → 6` |
| `equiv_semantics` | `repeated` and `double` both finish normally with the same result `2*x` throughout the domain. | `3 → 6`, `5 → 10` |
| `recede_semantics` | For `x < 256`, return `1` when `x > 0`; deny exactly when `x = 0`. | `1 → 1` |
| `bisect_semantics` | For `x ≤ 1000000`, two recursive calls reconstruct `x` and the entry returns `2*x`. | `5 → 10` |
| `split_semantics` | For `x ≤ 1000000`, return `2*x` by projecting the second field of a recursive result. | `5 → 10` |
| `recursive_equiv_semantics` | Both recursive programs terminate with the same `2*x` throughout the domain. | Both `5 → 10` |

These closed theorems establish that an execution exists and that the
checked proof applies to the decoded program. The reusable argument has
four parts:

1. The [v33 decoder](Oath/BIR/Generic/Decode.lean) reads the linked
   module, checks framing and resolves indices against the tables in
   that module. Its image retains instruction spans, origins and frame
   identities. The [entry reader](Oath/BIR/Generic/Entry.lean) recovers
   the signature. Scalar, loop, call and immutable certificates all use
   this image.
2. The [machine](Oath/BIR/Generic/Machine.lean) steps through registers,
   slots, the saved callers and memory. A failed checked guard produces
   a trap; a violated inference produces a proof gap. Only an entry
   `RequiresViolation` in contract mode can produce `denied`.
   The [symbolic walk](Oath/BIR/Generic/Reconstruct.lean) keeps guards
   for inferred operations too. [Simulation](Oath/BIR/Generic/Simulation.lean)
   connects a successful symbolic result to a closed execution. The
   [execution proof](Oath/BIR/Generic/Certificate.lean) excludes a
   pending external request, a different terminal result and divergence.
   For a single frame, [scalar observations](Oath/BIR/Observations.lean)
   also classify a failed guard. A negative signed difference or a high
   unsigned conversion leaves the nonnegative profile. The proof identifies
   the reachable instruction and operands in that case. Neither departure
   is evidence of a machine trap.

3. `ModuleDerivable` or `GraphDerivable` supplies an ordered derivation
   from the empty prefix. [Library](Oath/BIR/Library.lean) uses the actual
   bindings and `Model.sound` to interpret each checked root. The validator
   compares the expanded transparent bodies it needs at their relocated
   slots and the expanded statements of each implementation's two roots.
   Labels and private proof strategies play no part in those comparisons.
   [Canonical forms](Oath/BIR/Canonical.lean) interpret numbers, bits,
   pairs and identity paths. The [arithmetic](Oath/BIR/Arithmetic.lean),
   [signed](Oath/BIR/Signed.lean) and [denotation](Oath/BIR/Denotation.lean)
   lemmas give the meanings of quoted expressions, guards and runs.
   Multiplication uses the transparent product body, pinned at slot 127
   in the compact and signed libraries. For division by a positive literal
   and remainder by a positive expression the proof reads `advance`, `divmod`, `quotient` and
   `remainder` at slots 76–79, and
   uses `Nat.div_mod_unique` to identify the quotient and remainder.
   The unsigned division-by-two encoding keeps its `half` proof. The
   [contract and oath lemmas](Oath/BIR/Oaths.lean) recover `Correct`, `Total`,
   `Admitted`, `Mean` and `OnDomain` from their checked inhabitants.
4. [`checked_contract`](Oath/BIR/CheckedRoots.lean) combines standalone
   acceptance and validation to give a normal return satisfying the
   postcondition inside the domain, exact denial outside it and concrete
   admission. [`checked_claim`](Oath/BIR/Claims.lean) uses the meanings
   of the chosen transparent domain and result definitions. It requires
   representability and a normal return throughout the domain and at the
   admission witness. Outside the domain it imposes no requirement.
   `Execution.suffix` preserves the conclusion at every reachable state.

### Structured loops and substitution

[Loop cuts](Oath/BIR/Generic/LoopCuts.lean) recover the headers and
live cells from block successors, reads and writes. Unmodified
parameters can be captured. Each [snapshot](Oath/BIR/Generic/LoopFrame.lean)
checks the captures, slots and types of the transferred state.
The [walk](Oath/BIR/Generic/LoopWalk.lean) reconstructs entries and
back edges, checks that the recovered cuts are complete and installs
a continuation for each active loop. The same code handles one loop,
nested loops and owned arrays.

The [root interpretation](Oath/BIR/Generic/LoopRoots.lean) checks the
relocated definitions from [loops.proof](../math/loops.proof). A checked
`Terminates` proof supplies a natural visit count, even when the proof is
opaque. With zero visits left the mathematical run faults at a header.
With `k+1`, the next visit can resume with `k`. Each nested loop gets a
fresh allowance. For example, each trial division candidate starts a
new divisor loop.

[`Loops.render_denotes`](Oath/BIR/Generic/LoopRender.lean) identifies
the nested `visits` terms with this computation. `Loops.walk_sound` and
`Loops.reconstruct_sound` transfer a successful result to the machine.
The machine itself has no visit allowance. For a contract, `Exact`
also requires denial of excluded inputs at zero visits.

[`checked_recursive_equiv`](Oath/BIR/CheckedRoots.lean) takes the meaning
of the consumer's domain and function, acceptance of one combined graph
and validation of the ordered envelopes. The [comparison](Oath/BIR/Generic/CallEquiv.lean)
checks both pairs of relocated `entry` and `live` statements and the
final `EqualRuns`. Independent witnesses permit different visit counts
or call depths. The conclusion includes both decodes, both admissions
and equal normal returns satisfying the specification on every input in
the domain. The concrete comparison uses `OKS1` and `OKP1` graphs.

### Fixed-width operations

The [decoder](Oath/BIR/Generic/Decode.lean) distinguishes unsigned AND
and OR, checked shifts and shifts carrying `InRange`. The
[machine arithmetic](Oath/BIR/Generic/Arithmetic.lean) retains the
operand width and signedness. A left shift truncates to the result
width. An invalid shift count traps for a checked instruction and
produces a proof gap under an inference. The scalar certificate
requires the count to be strictly smaller than the width in both cases.

[Words](Oath/BIR/Words.lean) constructs the transparent arithmetic terms
over the existing library. `power_denotes` and `narrow_denotes` recover
the power of two and reduction modulo that power. `fold_denotes` proves
that a `NatElim` taking one low bit from each operand per step denotes
the machine's AND or OR, for arbitrary widths and operands. `mask_test`
relates a zero test to `Nat.testBit`. `store_bit` computes the bit at
any byte and position after an OR update, including the other seven
positions in the modified byte. [Expression denotation](Oath/BIR/Denotation.lean)
and the simulation proofs use these interpretations with the independent
guards. The checker signature and library pins stay unchanged.

### Owned arrays and prime counting

The [array operations](Oath/BIR/Generic/Arrays.lean) represent `[u8; N]`
by its element width, length and contents. Repetition creates a constant
function. A write at `i` replaces only that observation. The pointwise
laws [`load_store_same` and `load_store_other`](Oath/BIR/Types.lean)
cover the updated byte and all other bytes.

- [`Loops.indexGuard_iff`](Oath/BIR/Generic/LoopValues.lean) and
  [`Loops.apply_sound`](Oath/BIR/Generic/LoopOps.lean) connect the
  recovered guard to the actual access. For `IndexMax m` the machine
  checks `i ≤ m` before testing `i < N`.
- `Loops.Bytes.denotes` relates the quoted array to each concrete
  observation. The [denotation proof](Oath/BIR/Denotation.lean) uses
  `λ j. Choose Nat (same j i) v (z j)` for a write. Large sizes use
  transparent binary numerals.
- A variable remainder contributes the guard `0 < d` for both
  `IntRemChecked` and `IntRemNonZero`. The quoted remainder has a
  total interpretation even at zero. The guard prevents that case
  from yielding a successful run. On the machine, zero gives a trap
  for the checked instruction and a proof gap for the inferred one.

[`Counting`](Oath/BIR/Counting.lean) proves recurrence and denotation
for counting a Boolean predicate. `pairs_iff` identifies a bounded
factor search with the existence of two factors in `2..t`.
`factor_test` and `primeSucc_iff` instantiate the count for primes.
`bounded_spec` supplies the interpretation to `checked_claim` for a
consumer-selected target, bound and admission witness.

The compiled checks supply the remaining
premises on the actual tables and bytes. They recover headers `1,5`
for [trial division](../examples/primes/trial.blood) through 10,000,000
and `15,1,8` for the [sieve](../examples/primes/sieve.blood) through
1,000,000. All three byte-sieve headers carry the 1,000,001-byte array.
The [packed sieve](../examples/primes/packed.blood) has headers `5,12`,
both carrying the 625,000-byte array, count and candidate. Only the
inner loop carries the multiple. Block 14 loads through register 48
with a checked bound, combines the byte with a mask and stores through
register 44 with its own inferred bound. `Counting.substitution`
specializes the ordered comparison to the full domain. Tests reject
reversed programs, exchanged domains, altered admission witnesses and
changed definitions. For each solver the machine agrees with the
reference on 16 inputs through 100. The symbolic checks use the same
inputs except for 100 on the packed solver: recomputing prior reads
in nested updates makes that observation expensive.

[`Scalar.Bounded.refuted`](Oath/BIR/Claims.lean) combines a checked
pointwise graph, the specification interpretation and a validated
machine observation. A trap needs an in-domain input; a wrong return
also needs a proof of the expected answer. `Counting.point_refusal`
applies to the wrong stride at 6 (3 expected, 4 observed) and wrong
mask at 9 (4 expected, 5 observed). no positive graph accepted by the
checker can validate those bytes under the respective oath. Legacy embedded-graph
`OCV2`/`OCV3` formats were removed; `OCV1` contract counterexamples remain active.

### Direct calls and recursion

The [call reader](Oath/BIR/Generic/CallWalk.lean) recovers the entry,
function layouts and recursive cut. The [machine](Oath/BIR/Generic/Machine.lean)
saves the caller's frame, destination and function ID at a call. A
return installs the result and advances the caller. A
`RequiresViolation` at positive depth traps with caller blame.

The walk traverses the entry and the recursive definition separately.
Calls to helpers run symbolically in fresh frames. At the recursive
cut, the continuation gains two result indices, one unused for a word.
[Simulation](Oath/BIR/Generic/CallSimulation.lean) permits an arbitrary
suffix of suspended callers. Both siblings may use the same smaller
depth; the first must return before the second runs.

[CallLibrary](Oath/BIR/Generic/CallLibrary.lean) checks the operational
definitions in the relocated `recursion` module.
[CallDenotation](Oath/BIR/Generic/CallDenotation.lean) proves substitution
under each result binder and identifies the quoted family at every
natural depth. The existential witness from `entry` or `live` therefore
applies to the actual call stack.

The kernel checks the proposed program and paths against the
literal bytes. `OathKernel.Dependent.replay` checks the combined graph.

### Supported scalar subset

The [file interface](Oath/BIR/Validate.lean) limits compact proof-bearing
images to 65,536 bytes each. Acyclic, structured loop and direct call
walks have separate work limits. Exhaustion refuses validation.
The [scalar profile](Oath/BIR/Generic/Reconstruct.lean) covers copies,
integer casts, guarded arithmetic, word operations and branches.
The [contract](Oath/BIR/Generic/Adequacy.lean) selects the parameter and
result types, clauses and admission witness. A scalar oath manifest
selects one nonnegative `i64` input and an `i64` result. A
[Blood reference](Oath/BIR/Generic/CallReference.lean) can use different
word types for its single parameter and result. The programs must
share the signature and the witness must belong to the interval.
The consumer reconstructs each side independently. An instruction
accepted by the wire decoder can still fall outside the selected
certificate profile.

### Immutable views and calls

The [immutable reader](Oath/BIR/Generic/Immutable.lean) selects the
v33 `Library` profile from the common decoder. It checks signatures,
frame effects, exports and supported instructions. A caller can use
read-only `[u32]` and `[u32;N]` parameters, `u32` and `u64` words
and local state. A positive proof can include a scalar helper.

1. The [walk](Oath/BIR/Generic/ImmutableWalk.lean) binds a read or
   invocation before its continuation, including an unused result.
   [Simulation](Oath/BIR/Generic/ImmutableSimulation.lean) relates this
   computation to the same machine as scalar execution. A successful
   visit bound suffices for a finite execution.
2. [Library interpretation](Oath/BIR/Generic/ImmutableLibrary.lean) and
   [denotation](Oath/BIR/Generic/ImmutableDenotation.lean) connect the
   checked terms to represented arguments, reads, casts and control
   flow. [Callee validation](Oath/BIR/Generic/ImmutableLeaf.lean)
   reconstructs the scalar run and checks the relocated roots.
3. [Spec.Interprets](Oath/BIR/Generic/ImmutableSpec.lean) assigns
   meanings to the four transparent observations. With that premise,
   `GraphDerivable` and `validate`, [adequacy](Oath/BIR/Generic/ImmutableAdequacy.lean)
   gives a decode, the verified leaf if present, a normal return for
   every represented input in the safety domain and an admission witness.
   Every result meets its bound; exactness is conditional.
4. [Substitution](Oath/BIR/Generic/ImmutableEquiv.lean) checks both
   closed roots and the ordered `EqualRuns` in the same graph. It gives
   a common return on every safe input.
   [Refutation](Oath/BIR/Generic/ImmutableCounter.lean) uses the
   pointwise graph and an actual machine observation. An accepted
   disagreement excludes a positive proof for that program and oath.

The [search interpretation](Checks/Search.lean) proves that the sortedness
test expresses `List.Pairwise (· ≤ ·)` starting at zero. It interprets
the linear reference as the length of `takeWhile` with `< key` or `≤ key`.
The search checks cover each actual caller, relocated `midpoint_u32` proof
tables, both substitutions, and unsorted-input refutations.

The [first-difference interpretation](Checks/Difference.lean) proves that
the common-prefix length is the first unequal index or the shorter length.
Only that shorter length must fit `u32`. These example-specific theorems are
conditional on checker and validator success and are separate from the
universal `nanoda` export.

## From a checked graph to an optimized program

The [three CLI modes](#checking-a-program-and-an-edit) have different
premises. Each first establishes a normal result for the **original**
program on every input in the selected domain. This is what justifies
changing a checked instruction into one that assumes its guard.

**Mathematical Oaths.** [Support](Oath/BIR/Support.lean) starts at the
consumer's selected occurrences, including the module, slot and name
of each role. It follows references in both types and definitions.
Every declaration in that finite set must have a body and use only
earlier members of the set. This rules out a result that depends on
an opaque proof witness. Private lemmas outside the set may be opaque.
The checked equations allow conversion of these terms to transfer
from the proof interpretation to the public definitions.

[Scalar readout](Oath/BIR/Readout.lean) derives a Boolean domain and
natural-number result function, uniquely determined at each input.
[View readout](Oath/BIR/ImmutableReadout.lean) does the same for the four
slice roles. It adds the checked definitions to the interpretation
premises, proves the original pins unchanged, derives the interpretation
and recovers the original postcondition. `Public.scalar`, `recursivePair`,
`view` and `viewPair` combine this reading with the respective adequacy
theorems. This establishes what the selected definitions mean. A claim
that they express a particular textbook algorithm still needs its own
argument, such as [the prime interpretation](Oath/BIR/Counting.lean).

**Direct comparisons.** [Reference validation](Oath/BIR/Generic/CallReference.lean)
recovers both programs in `.frozen` mode. It checks the library prefix,
names, ABI, admission witness and exact `EqualRuns` obligation.
`checked_recursive_reference` gives two finite normal executions
returning the same value at each input in the interval.
[Entry tests](Oath/BIR/Generic/CallDomain.lean) establish denial on
excluded inputs in `.contract` mode. `Direct.refuted` uses a checked
self-comparison and an observed disagreement to exclude every positive
graph for the ordered pair.

**All-input read-only programs.** [Totality](Oath/BIR/Generic/ImmutableTotal.lean)
checks `Terminates` with the argument representation predicate and
`AnyValue`. It verifies the actual linked helper when present.
`checked_immutable_total` gives a finite normal return for each eligible
argument list. This suffices to preserve the value even on unsorted
inputs to the [search example](../docs/SLICES.md#prove-safety-for-every-represented-length).

### Batch preservation

[`Batch.sound`](Oath/BIR/Generic/WideEdits.lean) combines exact validation
with guard coverage on all reachable original prefixes for each permitted
root. `EquivalentWide` preserves visits, dispatch, available choices,
blame and infinite paths under the chosen policy. The
[safety authorization](Oath/BIR/Generic/SafetyAuthorization.lean) and
[project proofs](Oath/BIR/Generic/Project.lean) supply coverage for
supported plans. [`Release.batch_sound`](Oath/BIR/Release.lean) adds
the target policy, digest receipt, complete export coverage and
correspondence between both pairs of images.

1. Each `--opt` selects a checked operation by definition, block and
   instruction in the original v33 image. [Batch validation](Oath/BIR/Generic/Batch.lean)
   recovers the frame, operands, type, origin and spans. All selected
   bytes must change as specified, including both fields of a projected
   load. Every other byte must match. The entire candidate must decode
   to the simultaneous rewrite. One selection uses these same checks.
2. [`Execution.safe`](Oath/BIR/Generic/CallEdits.lean) derives guard
   safety at every reachable visit from a normal return.
   [Simultaneous preservation](Oath/BIR/Generic/Elimination.lean)
   gives the same states, steps and blame. The
   [checked results](Oath/BIR/Preservation.lean) transport actual
   executions for scalar, immutable, all-input and direct claims.
   `Batch.Edit.nonidentity` proves a byte and code change for every
   nonempty accepted batch. For immutable inputs `Batch.viewEdit` also
   checks the decoded candidate's entry layout and helper signatures.
3. [Release correspondence](Oath/BIR/Generic/ReleaseLink.lean) checks
   the platform, roster, symbols, call edges and both decoded images.
   It derives the batch afresh at the release offsets.
   [`exact_candidate` and `exact_link`](Oath/BIR/Release.lean)
   exclude alternative bytes for the same checks. `Bound.preserve`
   transports normal results to the release links. `Bound.scalar` and
   `Bound.direct` transport adequacy; `Bound.views` recovers the immutable
   image keys for the original and the candidate on both platforms.

`Public.totalEdit` covers every represented eligible call. For a direct
comparison, `Validate.directEdit` covers the interval. To release a
single-frame unsigned entry the implementation must cover the whole word
range or enforce the interval at entry. For every excluded word,
[entry denial](Oath/BIR/EntryDenial.lean) follows the actual `.frozen`
transitions to `RequiresViolation` before any checked guard.
`Batch.Edit.denial` gives the same origin before and after the batch;
neither version visits an edit. `Bound.denial` carries the result to
the release pair. These results concern BIR. See the [boundary](#boundary)
for the remaining assumptions.

### Applying the bridge to another program

For a scalar contract, supply `Generic.Scalar.Contract` with the
linked name, parameter and result types, precondition, postcondition
and admission witness. The two premises of `checked_contract` are
`ModuleDerivable m ps` and `c.validate bytes fuel m = true`
The second ties the statements to the consumer's choice and to the
machine.

To additionally derive a Lean theorem for a particular mathematical
substitution, keep the example-specific files in the consumer project.
The scalar [graph layout](Oath/BIR/Generic/CallEquiv.lean)
requires the 202-declaration `machine` module, a `spec` module with
exactly the domain and function definitions, then the 17-declaration
`loops` module. If either side recurses, the 21-declaration `recursion`
module follows. Each implementation root contains only `entry` and `live`;
put private lemmas in imports.

1. Use [`--emit-bir`](../docs/BRIDGE.md#independent-scalar-validation)
   for each implementation. Create the [ordered comparison](../docs/OATHS.md#check-a-substitution)
   as `equiv.oks` and `equiv.okp`.
2. Decode `equiv.oks` and replay `equiv.okp` with [KernelWire](Oath/BIR/KernelWire.lean),
   which establishes `Oath.GraphDerivable` via `OathKernel.Dependent.replay_derives`.
3. Choose `Oath.BIR.Generic.Recursion.Comparison` independently, including both names and
   admission witnesses. Prove `claim.left.Interprets D S` for the shared
   mathematical specification and reduce `validateRecursivePair claim left right budget graph`
   to `true`, then apply `checked_recursive_equiv`.

### Fault controls

The [scalar](../oath/translation_tests.blood), [owned](../oath/owned_fault_tests.blood),
[word](../oath/word_fault_tests.blood) and [immutable](../oath/view_fault_tests.blood)
tests exercise [22 deliberately incorrect translations](../docs/BRIDGE.md#translator-faults).
For each, compiled tests require standalone acceptance, a positive match for
the intended corruption, independent validation failure and a concrete
disagreement. [Refusal](Refusal.lean) proves the corresponding refusals
universally in the candidate proof. It uses short machine observations
and the general adequacy results, independently of any large reduction
showing acceptance of a particular faulty proof.

The omitted guard case keeps the actual `double` graph dependencies and
replaces just the root tables. The native test checks the [fixture](Checks/guard-fault.hex)
with normalized labels, and [Translator](Checks/Translator.lean) restores the
labels from the current graph. `Refusal.guard_refused` and
`Refusal.branch_refused` prove universal refusal across all accepted derivations
without relying on legacy standalone replay scripts.

The immutable, owned, word, scalar, loop, call, direct-comparison, and
optimization refusal theorems live in [Refusal](Refusal.lean), quantifying
universally over matching byte sequences and accepted derivations.
For the [eight word cases](Checks/WordCases.lean), `Refusal.WordRefusal`
includes reconstruction of the actual run, the machine outcome, both
symbolic observations, their disagreement and two universal refusals.
Every envelope decoding to that program rules out validation of any
accepted graph for the selected point. Every `faultMatches` success also
implies validation failure by the changed entry.

The optimization controls cover:

| Fault | Kernel checks in [Refusal](Refusal.lean) |
|---|---|
| Wrong site, operands, branch, origin, target, profile or export | `edit_refused`, `release_refused` |
| Uncovered callers, altered fallback or missing entry denial | `export_uncovered`, `scalar_uncovered`, `entry_traps`, `release_refused` |
| A second edit, one projection only or a malformed frame | `edit_refused`, `projection_refused` |
| Turning a checked failure into a proof gap | `cell_gap`: `cells(4)` traps at origin 4 before the edit and reaches a proof gap afterward. |
| Relying on successful early iterations | `late_gap`: `nest(3)` completes two stores at the same instruction. The third traps at origin 20 or reaches a proof gap after the edit. |

The last two proposed edits pass the literal edit check. Their
observations exclude the required normal result. The compiled remainder
example also has a valid proof on `1..9` and corresponding release links.
At zero the original traps and the edit reaches a proof gap. The
standalone checker accepts the restricted edit and refuses the export.

## Independent kernel check

The Linux release of Lean 4.37.1 includes `leanexport` and the Rust
checker [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31. CI pins
both binaries by SHA-256 inside the pinned toolchain. `--external` runs [External.lean](External.lean) after a clean build. It
exports the theorems named in `Audit.lean` and `Refusal.lean` together with
their types, proof bodies and transitive dependencies, including those from
Lean's library. The checker starts without the project's imported environment.

The driver requires `nanoda` to find every named theorem. The pure Lean
[`oath-inventory`](Inventory.lean) reads the export independently of
`nanoda`'s printed output. It verifies the tool identities, selected
names, statement and dependency digests, and exact axiom sets against
[`theorems.tsv`](theorems.tsv). All pinned rows are constructive (`C`),
permitting strictly `propext` and `Quot.sound` (zero `Classical.choice`,
zero `sorryAx`). The `External.lean` driver also verifies that `nanoda`
rejects stock `Nat.strongRecOn` because it depends on `Classical.choice`.

Supplying a proof directory enables compiled artifact checks without
changing the default export. This cross-check still depends on the
exporter identifying the right terms and on the checking binaries.
It adds no dependencies to the standalone replayer.

### Six-kernel comparison

On Linux with bubblewrap available, run from `lean/`:

```sh
LEAN_NUM_THREADS=2 lean --run Verify.lean --comparator
```

This starts a clean build. To run just the comparison and capture its
JSON, use `lean --run Checks/AcceptanceComparator.lean > comparator-report.json`.
The [driver](Checks/AcceptanceComparator.lean) compares the ordered list
of 32 constructive statements in [Challenge](Challenge.lean) and
[Solution](Solution.lean) with [comparator.json](comparator.json).
It invokes `lake comparator --paranoid --json` in a disposable project.
The installed `Init` uses choice for well-founded recursion. In the copy,
the driver rebuilds `Init` using `Acc.rec`, checking `Init/WF.lean`
against pinned hashes before and after the change. The installed
toolchain and the ordinary project build remain unchanged.

Acceptance requires a sandboxed result, matching statements, the axiom
check with only `propext` and `Quot.sound` permitted, and successful
reports from Lean default, Lean paranoid, `lean4lean`, `nanoda`,
`con-leche` and `con-ron`. This covers the 32 named statements. The
full inventory uses the separate `--external` workflow.

## Test correspondence

The [rules](../kernel/RULES.md) and the two implementations use the
following conventions. The links point to the parts to compare when
changing a rule.

| Blood | Lean | Agreement to check |
| --- | --- | --- |
| [terms](../kernel/core/terms.blood), [signature](../kernel/core/signature.blood) | [Syntax](Oath/Syntax.lean), [Module](Oath/Module.lean) | Tags in wire order, `True`/`False` called `yes`/`no` in Lean. Motives for Nat, Vector and based Id target `U 0`; Bool and List have separate `U 0` and `U 1` constants. `Second` depends on `First`. |
| [load and infer](../kernel/core/check.blood) | [Module](Oath/Module.lean), [Infer](Oath/Infer.lean) | Every child precedes its parent, including in unused nodes. Synthesize only from the last node. Reverse local lookup and lift by `index + 1`; check both sorts for Π, use their maximum. Check a λ's domain and infer its body. Expose a Π before comparing the argument. |
| [rewrite](../kernel/core/convert.blood) | [Rewrite](Oath/Rewrite.lean) | Blood stores arguments in application order, Lean in reverse order. Protect locals, lift each selected replacement under crossed binders and lower outer indices by the batch length. Absolute globals never shift. |
| [weak and reduce](../kernel/core/convert.blood) | [Weak](Oath/Weak.lean), [Reduction](Oath/Reduction.lean) | β and transparent δ, then constructor computation at exact arity. Use the `Cons` predecessor and tail, leave the eliminator's parameter intact, preserve the motive level. Constructor parameters ignored in computation are constrained during typing. |
| [identical and equal](../kernel/core/convert.blood) | [Equal](Oath/Equal.lean) | Compare syntax, try common-callee congruence, fall back on head reduction after a mismatch. Exhaustion aborts even a speculative comparison. Neither function nor pair η is available. |
| [module](../kernel/core/module.blood), [graph framing](../proof/graph.blood) | [KernelWire](Oath/BIR/KernelWire.lean), [Bridge](OathKernel/Dependent/Bridge.lean) | `OKS1`/`OMS1` identities, `OKP1` header/SHA-256, Codec C/D expansion, `OKC1` `pinDigest`/mask check, and `OathKernel.Dependent.replay` into `_root_.Oath.GraphDerivable`. |

Blood compares some arena indices directly and truncates scratch space.
Lean represents the same syntax with immutable terms, ticks once per
declaration as well as during traversal, and uses a separate recursion
bound per operation. In particular a chain of head reductions consumes
Lean recursion depth while Blood can iterate at one depth. Both can
refuse a derivable input.

The [test suite](Tests.lean) exercises `OathKernel.GraphCheck.checkGraph`,
`OathKernel.Codec.checkCompact`, `OathKernel.Cert.decode_cert`, `OKS1`/`OKP1`,
forged `OKC1` payload rejection, `OCV1` contract counterexamples, BIR, Source,
Wasm, x86-64, and fresh/cached ground-replay suites.

## Boundary

The checker theorems concern decoded tables. File identification,
certificate framing, hashes and reification lie outside the proofs.
The execution theorems include decoding the literal BIR octets and executing
the resulting machine. They do not prove equivalence of this v33 model
to Blood's codec, evaluator or runtime. Running the CLI also relies on
the Lean compiler and runtime. The Lean algorithm uses its own gas
counter and recursion bounds. Sound acceptance
leaves conversion completeness, identical resource refusals, Blood arena
operations and implementation equivalence open. A refusal alone gives no
refutation. Blood source Replay additionally relies on lowering, contract
matching and the BIR translator. The separate BIR theorems use their
own reconstruction. The compiled checker compares oath hashes with
consumer-supplied values. Approval of those values, input capture and
source locations remain external. [Final-binary Replay](#final-binary-replay)
checks supported source lowering and the selected linked bytes directly.
It proves no general correctness result for LLVM, the linker, execution
engines, operating systems or hardware. The [installation and caller
conditions](../docs/PROGRESS.md#what-you-trust) must hold on the actual platform.
Legacy embedded-graph `OCV2`/`OCV3` formats were removed; `OCV1` contract
counterexamples remain supported.
