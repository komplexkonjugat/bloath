# Independent soundness proofs for `oath.core`, BIR and final binaries

This standalone project uses Lean 4.37.1 and its standard library. The
[toolchain](lean-toolchain) and [CI archive](../.github/workflows/lean.yml)
are pinned. There are no package dependencies. The ordinary Blood Oath
build, tests and verifier work without Lean. A required translation
uses the compiled [final-binary Replay](#final-binary-replay) executable.

From `lean/`, run the clean build, axiom audit and standalone tests:

```sh
lean --run Verify.lean
```

For the independent Lean reference checker and a standalone Check, use
the proof files from a [distribution build](../docs/PROGRESS.md#reproduction):

```sh
lake build oath-replay
p=../build/bin/proofs
.lake/build/bin/oath-replay "$p/midpoint_u32.ocs" "$p/midpoint_u32.ocp"
.lake/build/bin/oath-replay --dag "$p/combined.ogs" "$p/combined.ogp"
```

The verifier takes an independently selected statement file and a certificate.
Exit 0 means the decoded module passed `checkModule` or the decoded graph
passed `checkGraph`; 1 means rejection; 2 means a usage or file error.
`--fuel N` after the two paths can lower the budget of 2,000,000 for a
module or 16,000,000 for a graph. The 2,000,000 limit on each module
inside a graph still applies. Zero always refuses. These two forms
check the supplied mathematics. [Program validation](#checking-a-program-and-an-edit)
also takes linked BIR, an independently selected specification and,
optionally, a proposed optimization. All modes run with the compiled
`oath-replay` executable alone.

## Checking a program and an edit

The [independent validator](Oath/BIR/Validate.lean) reads the same
statement graph and certificate as Blood, runs `checkGraph` and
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
"$check" --direct "$p/prime-count.ogs" "$p/prime-count.ogp" \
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
"$check" --direct "$p/prime-count.ogs" "$p/prime-count.ogp" \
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
"$check" --total "$p/export-search.ogs" "$p/export-search.ogp" \
  "$p/export-search.bir" --entry example:example.binary_search \
  --platform "$host" --leaf example:example.midpoint_u32 --opt 0.3.6

lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
"$check" --bir "$p/lower.ogs" "$p/lower.ogp" "$p/lower.bir" \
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
"$check" --direct ../build/border.ogs ../build/border.ogp \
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
| `--contract` | Bind an ordered module to a BIR entry and a consumer-supplied JSON contract. |
| `--descriptor` | Match the entry, platform, expected oath hash and admission witness against a decoded image. |
| `--equiv`, `--swap` | Check an ordered comparison with both images, both oath manifests, a common oath hash and the selected roots and helpers. |
| `--safety-plan ORIGINAL.bir SAFETY.plan --entry PKG:NAME` | Check a local safety plan. Add `--edited EDITED.bir`, `--inferred INFERRED.plan` and the selected `DEFINITION.BLOCK.PC` coordinates as applicable. |
| `--ocv` | Check one point against the supplied BIR and the selected policy, including the pointwise proof where required. |

For `--bir`, `--direct` and `--total`, repeat `--opt` for distinct sites
in the same original image. Supply the candidate and optional release
pair after the complete list. A successful `--release` check ends at BIR.

To check a scalar contract violation recorded by `blood-oath refute`
with `--out failure.ocv --emit-bir`:

```sh
.lake/build/bin/oath-replay --ocv failure.ocv failure.bir \
  --entry "$entry" --platform "$host" --binding "$subject" \
  --point "$point_json" --contract
```

The point is a JSON array in parameter order. For OCV1 supply the
consumer's subject digest. For OCV2 and OCV3 use the implementation
digest and the appropriate `--reference`, `--oath` or `--total`
[policy](../docs/SUPPORT.md#replay-a-counterexample-in-lean). The
checker reconstructs a violation at the point. It neither searches for
the point nor reopens the original Blood project.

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
| `reference` | Both directories include `oath.lock`, `oath.hash`, `reference.bir` and `statements.ogs`. The delivery adds `proof.ogp`. The current profile takes a standalone unary baseline with the same name, a canonical single-entry lock and an empty batch. |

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
| Universal proofs | Lean and `nanoda` check the core calculus, checker soundness, graph relocation, BIR adequacy, substitution, pointwise refutation, [reference agreement and optimization](#from-a-checked-graph-to-an-optimized-program), [translator refusals](#fault-controls), source validation and the two final-binary checks. |
| Individual certificates and counterexamples | Compiled `oath-replay` checks 24 modules and 35 graphs. Compiled tests check 38 BIR files, including direct comparisons, five manifest-based substitutions, three OCV2 and four OCV3 records. Both CLIs check genuine and mutated pairs. |
| Kernel examples | Nine nonzero checker reductions at 512 ticks each, including refusals. Short BIR observations share a separate allowance. |

`--full-artifacts` adds per-artifact kernel proofs and, with `--external`,
their `nanoda` checks. It covers the [selected standalone modules and graphs](#real-proofs-by-lean-kernel-reduction),
[eight scalar execution proofs and two comparisons](#scalar-bir-adequacy),
six scalar fault controls, eight literal word decoder equations and
the three-segment immutable library. The
prime and slice programs and their counterexamples use compiled validation in both modes.
The universal proofs do not depend on reducing the large example tables.

## Reproduce the full comparison

After `blood run integration/verify.blood` at the repository root, run
from `lean/`:

```sh
lean --run Verify.lean --external ../build/bin/proofs ../build/bin/blood-oath
```

For a distribution unpacked as `/path/to/blood-oath`, the equivalent is:

```sh
lean --run Verify.lean --external /path/to/blood-oath/proofs /path/to/blood-oath/bin/blood-oath
```

For the optional per-artifact proofs and live target tests, put Clang,
LLD, `wasm-ld`, WABT and Node on `PATH` and run on Linux x86-64:

```sh
export LEAN_NUM_THREADS=2 OATH_X64_LLVM=1 OATH_WASM_TOOLS=1
export OATH_BLOOD="$(realpath ../build/bin/blood-oath)"
lean --run Verify.lean --external --full-artifacts ../build/bin/proofs "$OATH_BLOOD"
```

The manual [workflow](../.github/workflows/lean.yml) exposes this option
as `full_artifacts`. The final executable argument enables CLI comparisons.
Some live tests also look for `OATH_BLOOD` or `../build/bin/blood-oath`.
For a run without Blood, omit the executable, unset the three `OATH_`
variables above and use a checkout without that local binary. Omit `--external`
to skip `nanoda`. Both modes need GNU `/usr/bin/time` for the
resident-memory gate. The [driver](Verify.lean)
starts each standalone Check with an empty inherited environment and an
unusable program search path. It checks 24 standalone module and 35 graph
pairs, repeats them at zero fuel and refuses requests over the budget.
Only the optional last argument starts a separate Blood checker
for each differential test. The [workflow](../.github/workflows/lean.yml)
uses Blood 0.0.28 to generate the proof corpus, verifies the archive, compares
the mathematical pairs to the [standalone](../integration/proofs.sha256)
and [graph](../integration/graphs.sha256) pins and checks the
compiler-specific `proofs/LINKED.sha256` checksum list.

The [local 0.8.0 release verification](../docs/PROGRESS.md#tested) passed
all 111 VM tests and 492 native tests. Lint found no issues in the six
Blood Oath packages. The Lean suite compared **1,975** pairs with Blood,
including 13 false mathematical propositions with matching digests and repaired
certificates for damaged imports. Without the Blood executable,
`oath-tests` checks 1,940 pairs with the archive's `proofs/` directory
and 1,569 pairs with no arguments.
The current audit covers the imported `Oath` modules, including
[bounded counting](Oath/BIR/Counting.lean), and the
[multisite proofs](Checks/Multisite.lean). The [external audit](#independent-kernel-check)
also checks the selected execution, substitution and refusal theorems.
Lean reported only `propext`, `Classical.choice` and `Quot.sound` as axioms.
The `Oath` modules themselves contain no axiom declaration.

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
  erased derivations. `checkModule_sound fuel m proofs` proves that a
  `true` result implies `ModuleDerivable m proofs`. [The corollary](Oath.lean)
  supplies a consistent environment for the exact module and every prefix.
  `Derives.no_contradiction` excludes even a declaration whose type converts
  to the contradictory identity. `Red.opaqueSlot` shows that an opaque global
  stays stuck; `opaque_ne_rigid` separates it from rigid heads.

[Audit.lean](Audit.lean) prints the headline dependencies and checks every
declaration of the imported `Oath` formalization,
including private lemmas. It also checks the theorems in
[`Checks.Multisite`](Checks/Multisite.lean). In `subopcodes32`, the
kernel reduces the v33 decoder on lane tags 20 and 21 and binary tags
37 through 39. Each yields the original bytes as an opaque effect with
no editable fields. Lane tag 22 and binary tag 40 fail to decode, with
the same binary limit for scalar and lane operations.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The audit
fails on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or any other
axiom. [Examples](Oath/Examples.lean) include kernel-computed acceptance,
opaque unfolding refusal, an unused cyclic edge, a wrong vector index and
an ill-typed unchosen Boolean branch. The audit sums the literal allowances
in named checker equations, with a cap of 4,608 ticks. Separately,
[`Refusal.budget`](Refusal.lean) caps the BIR observations at 512 steps
and 8,192 literal bytes. The word refusal theorems quantify over any
matching byte sequence. These limits apply to the small kernel examples
only.

### Checked imports and relocation

The [graph checker](Oath/Graph.lean) starts at `Valid.start`. Its input
consists solely of local tables, witnesses and ordered edges. `history`
builds the transitive import list of each module in depth-first postorder,
keeping the first occurrence of shared dependencies. `layout` derives
an array of imported slots and the base address for new declarations.
The [graph rules](../kernel/RULES.md#checked-imports) give a worked example.

- [Visibility](Oath/Visibility.lean) proves that the root reaches all
  other modules and that the imported slots are exactly the declarations
  of reachable dependencies (`root_reaches`, `imported_iff`). `imported_at`
  identifies the physical address for a given module and declaration index.
  `slot_injective` covers both imported slots and the local suffix.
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
- `checkGraph_sound` yields `GraphDerivable`: graph admissibility,
  successful local tables in each module's original numbering, and
  ordinary `Derives` from the empty prefix to a valid environment for
  the relocated statements and proofs. [Corollaries](Oath.lean) identify
  each checked binding's type, transparency and transparent body, establish
  consistency of every prefix and keep opaque slots stuck in reduction.
  This conclusion concerns the decoded syntax. The [graph decoder](Oath/GraphFrame.lean)
  and the association between module IDs and that syntax are tested separately.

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

Neither lemma adds a reduction or typing rule. Both feed the existing
`checkModule_sound` derivation and are exported for independent checking.

## Real proofs by Lean kernel reduction

The following larger reductions run only with `--full-artifacts`.
The verification driver enforces both Lean's `-M 4096` memory limit and
a measured peak RSS **below 3,670,016 KiB** for each replay unit. A
failure of either gate fails the run. All 20 units, including `Refusal`,
passed in the local 0.8.0 release run. [Replay](Replay.lean) imports just the Lean
modules needed for reification and axiom checks. `Refusal` peaked at
2,946,728 KiB and `MachineReplay` at 2,983,304 KiB. `CallContract`
had the highest peak at 3,400,224 KiB.

[KernelReplay](KernelReplay.lean) uses [Replay](Replay.lean) to reify
the decoded tables as literals. For each of
`paths`, `flags`, `halves`, `unsigned`, `execution`, `bridge`, `midpoint`,
`midpoint_u32`, `remaining`, `iteration` and `first` (named `scan` here) it proves
`checkModule … = true` and applies
`checkModule_sound` to obtain `ModuleDerivable`. It also proves rejection
of a bad reference in `flags`. [LoopReplay](LoopReplay.lean) checks a
twelfth standalone module, `countdown`, and [CallContract](CallContract.lean)
checks the thirteenth, `recede`. Each set of theorems has its
own axiom audit. To inspect the reductions individually after a default
run (the driver also meters each process):

```sh
export OATH_PROOFS=/path/to/blood-oath/proofs
for unit in Replay ChunkReplay LinkReplay MachineReplay KernelReplay ScalarReplay \
            LoopReplay LoopSemantics FaultReplay CallContract CallReplay PairReplay \
            CallSemantics CallFaults ViewPrefix ViewTrace ViewAccess ViewReplay WordReplay; do
  lake env lean -DwarningAsError=true -s 131072 -j 1 -M 4096 \
    -o ".lake/build/lib/lean/$unit.olean" "$unit.lean" || exit 1
done
```

An earlier unsegmented reduction of the u8 pair exceeded 8 GiB. [Segments](Oath/Segments.lean)
proves that two consecutive runs compose, with the exact prefix environment
and remaining fuel. Each `decide +kernel` checks a segment, and a final proof
requires the bounds for the whole module. This also lets Lean share the
first 126 declarations and their witnesses between the two widths by
definitional equality. The scan shares `machine` through declaration 202,
then checks the loop rules through 219, the relocated first-hit lemmas
through 232, the entry theorem and an admission witness. The loop bound and the
decreasing measure are part of the decoded object terms. None of these
steps uses `native_decide`. The declaration boundaries and fuel values
are checked claims in the proof
script. If the corpus changes, examine the change before updating them.

`remaining` shares the first 125 declarations, then checks the entry and
admission theorems. Expanding the 574-node entry proof with `Array.push`
can retain every array prefix during kernel reduction. `Segments.table_stack`
proves that a stack of expanded terms gives exactly the same result for
every input, including a forward reference in an unused node or an oversized
table. `Segments.extend_bindings` proves that building the prefix in slot
order gives the same environment, including opaque witnesses. `chainBindings`
then resumes the original checker with that prefix and the exact fuel left.

For the largest declarations in `remaining`, `midpoint`, `first` and the
relocated `double` graph, `Segments.theoremStep` lets the kernel check each
reified statement and proof against its table in separate reductions before
running `declare`. The declaration tick, aggregate bounds and checker are
unchanged. The `remaining` proof leaves 1,784,292 of 2,000,000 ticks.

For larger proofs, [ChunkReplay](ChunkReplay.lean) proposes two kinds
of intermediate results. The Lean kernel checks each by reduction:

- `readPart` passes the complete stack of expanded terms between groups
  of table nodes. The partition depends on lookup distances. `afterPart`
  and `finishParts` recover the original `table` result, including the
  size limit and checks on nodes unreachable from the root.
- [Chunks](Oath/Chunks.lean) can split synthesis at a lambda or
  application. Each cut fixes the environment, local context, recursion
  depth, head term, pending substitutions and exact fuel before and after.
  `Restricts` proves that every successful segmented run gives the same
  result and fuel in the original checker. The ordinary declaration
  comparison still runs. This machinery is confined to the reduction
  proofs; the standalone CLI takes no hints or cached judgments.

[MachineReplay](MachineReplay.lean) checks the first 202 declarations of
the supplied `equiv` graph. To reuse a prefix in a different artifact,
both its statements (including definitions) and its proof stream must
match. The [verification driver](Verify.lean) runs each replay unit in
a fresh process with the flags above. See [measurements](../docs/BENCHMARKS.md#reproduce-the-measurements)
for local elapsed times and peak resident memory.

The [small reversed diamond](Oath/Examples.lean) reduces by `decide +kernel`.
It checks the imported map `[0,2,1]`, a valid derivation, and refusals for
an unused sibling reference, an invalid dependency proof and an import
permutation that changes a citation's type.

The real `unsigned` graph has six modules. `capacity` and `halves`
both import `order`. `unsigned_edges` checks the literal edge lists.
After relocation, the six prefixes agree by definitional equality with
the midpoint reduction at declarations 6, 21, 45, 50, 55 and 82, including
every witness. `Segments.resume` and `Segments.afterBlock` recover
the individual runs at those exact fuel boundaries. `unsigned_graph_run`
proves that 1,881,624 of 2,000,000 ticks remain. The full graph also
passes the admissibility check. Replacing the first shared addition
proof by `Zero` preserves admissibility and fails `checkGraph`.

The [`double` graph under a pinned oath](../docs/OATHS.md) checks four modules:
the flattened machine library (202 declarations), the two specification
definitions, four private lemmas and the two bound root theorems. The
first 125 declarations and their proofs agree with `bridge` after
relocation. The rest are checked in segments through declaration 210.
`double_graph_run` leaves 1,666,005 of 2,000,000 ticks. With the
admissibility check, `double_graph_derivable` establishes derivability
of these actual tables. Blood separately checks their binding to the
selected function, specification and admission input.

`countdown` checks the flattened loop library followed by both entry
and admission, leaving 1,681,012 ticks. The six-module `repeated` and
eight-module `equiv` graphs leave 1,597,246 and 1,582,379 ticks. Each
graph proof checks admissibility and recovers the original run at every
module boundary, including the per-module allowance.

[ViewPrefix](ViewPrefix.lean), [ViewTrace](ViewTrace.lean) and
[ViewAccess](ViewAccess.lean) continue from the checked 219-declaration
loop prefix through declaration 394. [ViewReplay](ViewReplay.lean)
proves `checkGraph 2000000 viewPrefix = true`, with 1,076,825 ticks
left. This graph groups the `views` declarations into the three segments
used by linked callers: 202, 17 and 175 declarations. The compiled suite
also checks the original 25-module DAG and mutations of each of the five
proofs in its final module.

## Scalar BIR adequacy

With `--full-artifacts`, [ScalarReplay](ScalarReplay.lean), [LoopSemantics](LoopSemantics.lean)
and [CallSemantics](CallSemantics.lean) read eight complete `.bir` files
in `OATH_PROOFS` as literal lists of
octets. The kernel reduces the independent decoder and validator on those
bytes and the checked statement tables. The consumer supplies the
[specifications](Checks/Certificates.lean), including the exact domain,
postcondition, interface and admission input. No instructions, successor
lists or guard sites come from the certificate.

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

3. `checkModule_sound` or `checkGraph_sound` supplies an ordered derivation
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
the domain. The [concrete comparison](LoopSemantics.lean) uses `equiv.ogs`
and `equiv.ogp` for `repeated` and `double`.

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

The [compiled checks](Checks/BoundedCases.lean) supply the remaining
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
mask at 9 (4 expected, 5 observed). No positive graph accepted by the
checker can validate those bytes under the respective oath. The
[OCV2 tests](Checks/Counter.lean) check the typed record, the proof and
the observation separately.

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

[CallReplay](CallReplay.lean) and [PairReplay](PairReplay.lean) check the
two individual graphs and the combined graph with shared prefixes.
[LinkReplay](LinkReplay.lean) splits validation into the two `linkRun`
equalities, ordered dependencies, library checks, root pairs and final
equality. The kernel checks the proposed program and paths against the
literal bytes. `recursive_equiv_semantics` depends on the combined
graph alone for its proof tables.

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
   `checkGraph` and `validate`, [adequacy](Oath/BIR/Generic/ImmutableAdequacy.lean)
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
The [consumer tests](Checks/SearchTests.lean) check each actual caller,
the original `midpoint_u32` proof tables after relocation, both substitutions
and three refutations. They include unsorted inputs where the linear and
binary answers differ.

The [first-difference interpretation](Checks/Difference.lean) proves that
the common-prefix length is the first unequal index or the shorter length.
Only that shorter length must fit `u32`. The [tests](Checks/DifferenceTests.lean)
check the two concrete programs, the OCV3 mismatch, and 121 pairs of
lists, including exhaustion one visit before the correct result. These
example-specific theorems are conditional on checker and validator success.
The tests discharge those conditions by compiled execution. They are
separate from the universal `nanoda` export.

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
`checkModule gas m ps = true` and `c.validate bytes fuel m = true`
for the same statement table `m`. The first checks the proofs; the
second ties the statements to the consumer's choice and to the
machine. The examples in [ScalarReplay](ScalarReplay.lean) discharge
both premises by kernel reduction.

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
   as `equiv.ogs` and `equiv.ogp`. Point `OATH_PROOFS` at the directory
   containing these files and the two envelopes.
2. With the built `Oath` library on `LEAN_PATH`, compile `Replay`,
   `ChunkReplay` and `MachineReplay` into the consumer's build directory.
   The last unit reads the machine library from this comparison.
3. Use `oathGraph% "equiv"` and `oathBir% "name"` in the consumer's
   Lean modules. Prove `checkGraph` for the whole graph. The
   [comparison replay](LoopReplay.lean) illustrates how to split the
   computation into declarations and recover every module boundary.
4. Choose `Oath.BIR.Generic.Recursion.Comparison` independently, including both names and
   admission witnesses. Prove `claim.left.Interprets D S` for the shared
   mathematical specification and reduce `validateRecursivePair claim left right budget graph`
   to `true`. Apply `checked_recursive_equiv` as in
   [equiv_adequate](LoopSemantics.lean). A changed proof may need new
   reduction boundaries and fuel counts even when the specification
   and programs stay fixed.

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

The optional scalar reductions go further for six concrete controls.
The omitted guard case keeps the actual `double` graph dependencies and
replaces just the root tables. The native test checks the [fixture](Checks/guard-fault.hex)
with normalized labels. [Lean](Checks/Translator.lean) restores the
labels from the current graph and the [test writer](Checks/Graph.lean)
recomputes the identities and checksums for both standalone CLIs.
`guard_fault_refused` proves standalone acceptance, the missing guard, independent
rejection and the differing computation at `2^62`. That overflow lies
outside the pinned domain. `branch_fault_refused` proves that swapping
the entry successors denies the midpoint admission witness and rules out
validation of **any** accepted module for the altered envelope.

Four more proofs in [FaultReplay](FaultReplay.lean) and
[CallFaults](CallFaults.lean) demonstrate disagreements inside their
selected domains. All four test graphs pass standalone Check with
fresh integrity fields. Lean checks the exact altered roots and proves
that **every** accepted graph must fail validation for the given
specification and envelope:

- `mul_fault_refused`: repack the checked addition as multiplication and
  drop its product guard. At `2^32` the altered run returns `2^64`, while
  the machine traps on overflow at origin 0.
- `back_fault_refused`: keep both guards in `repeated` and pass the old
  accumulator to the continuation. At 1 the altered run returns 0 after
  two visits. The actual machine returns 2.
- `rise_fault_refused`: omit the guard on addition to a recursive result.
  At `2^63-1` the faulty run gives `2^63`; the machine traps at origin 8.
- `field_fault_refused`: switch the projected component of a returned
  pair. At 5 the faulty run gives 1; the machine returns 2.

The two [immutable controls](Checks/Immutable.lean) erase a discarded
load and substitute a different verified helper. On an empty input the
real load traps at origin 1. On `[0]` the real caller returns 0. Both
faulty computations predict 1 and both agree with the program at the
admission witness. `Refusal.read_refused` and `Refusal.call_refused`
exclude all accepted graphs for the respective bad bindings.

The [six owned controls](Checks/Owned.lean) share two envelopes.
For `cells`, removing the remainder, store or load guard hides a trap
at 0, 4 or 2 respectively. Changing the write index at 1 predicts 1
where the machine returns 0. Reading the old state at 3 predicts 0
where it returns 1. For `nest`, resetting the array on inner-loop exit
predicts 0 at 1, while the machine returns 1. The kernel checks these
observations and universal refusals in both modes. Compiled tests also
exercise the inferred opcodes and refuse to interpret an inferred gap
as a checked trap.

For the [eight word cases](Checks/WordCases.lean), `Refusal.WordRefusal`
includes reconstruction of the actual run, the machine outcome, both
symbolic observations, their disagreement and two universal refusals.
Every envelope decoding to that program rules out validation of any
accepted graph for the selected point. Every `faultMatches` success also
implies validation failure by the changed entry. The [compiled suite](Checks/Words.lean)
decodes the literal fixtures, checks the faulty pairs, tests one step
short and exercises all 65,536 byte pairs at each opcode and shift mode.
It also tests wider words, malformed type tags and guards at the first
invalid count. [WordReplay](WordReplay.lean) adds kernel proofs of the
eight literal decoder equations. The faulty graph checks stay compiled.

[Executable controls](Checks/Scalar.lean) check every truncated prefix of
each envelope, malformed ownership and CFGs, changed specifications and
definitions, checked traps versus inference gaps, and all 65,536 byte
pairs for `remaining` (1,891 admitted). [Loop tests](Checks/Loops.lean)
cover all 256 `countdown` inputs, malformed cuts, simultaneous mixed
transfers, stale state, nonprogress, and standalone-accepted substitutions with
unrelated admissions, a different equality or β-expanded library bodies.
[Call tests](Checks/Calls.lean) cover every `recede` input, nested
preconditions, signed differences, sibling values, tuple ownership,
remainder, depth exhaustion, library bodies and substitution roles.
These tests supplement the universal theorems.

[Direct comparisons](Checks/Direct.lean) and [optimization tests](Checks/Optimization.lean)
add independent controls. Five `Refusal` results cover two bodies
that disagree at 3, a trapping reference, a nonterminating reference,
an incorrect interval or denial branch, and an unsafe read on an empty
slice. The optimization controls cover:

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
both binaries by SHA-256 inside the pinned toolchain. `--external` runs
[External.lean](External.lean) after a clean build. It exports the theorems
named in `Audit.lean` and `Refusal.lean`.
`--full-artifacts` adds the 32 from
`KernelReplay.lean`, 12 from `ScalarReplay.lean`, five from `LoopReplay.lean`,
nine from `LoopSemantics.lean`, four from `FaultReplay.lean`, 16 from
the five recursion units, `views_graph_checked` from `ViewReplay.lean`
and eight byte-level checks from `WordReplay.lean`. The export
includes their types, proof bodies and transitive dependencies, including those
from Lean's library. The checker starts without the project's imported
environment.

The driver requires `nanoda` to find every named theorem. The pure Lean
[`oath-inventory`](Inventory.lean) reads the export independently of
`nanoda`'s printed output. It verifies the tool identities, selected
names, statement and dependency digests, and exact axiom sets against
[`theorems.tsv`](theorems.tsv). Its 3,764 pinned rows comprise
3,448 constructive roots, 229 additional default roots and 87 further
artifact roots. `External.lean` invokes `oath-inventory MODE CONFIG EXPORT BIN_DIR`
with `constructive`, `aggregate` or `full`. The constructive export permits only
`propext` and `Quot.sound`. The aggregate export must fail under this
restriction and pass when `Classical.choice` is also allowed.
The optional artifact roots are checked against the same inventory.

The inventory includes literal BIR bytes when they appear in a theorem
statement. Moving from v32 to v33 changes byte 4 in nine such inputs:
the [scalar assertion](Checks/source/check-bir.hex) and eight [word
examples](Checks/words). This changes the statement fingerprints of
`Refusal.source_scalar_wire`, eight [word refusals](Refusal.lean) and
their eight [linked replays](WordReplay.lean). The input values and
expected outcomes stay the same.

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
full inventory uses the separate `--external --full-artifacts` workflow.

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
| [module](../kernel/core/module.blood), [certificate](../kernel/core/certificate.blood) | [Module](Oath/Module.lean), [Frame](Oath/Frame.lean) | Aggregate budget includes statements, definitions and proofs. The proof stream is ordered. Expose a slot only after checking type formation and inhabitance in the preceding prefix. |
| [graph](../kernel/core/graph.blood), [graph framing](../proof/graph.blood) | [Graph](Oath/Graph.lean), [GraphFrame](Oath/GraphFrame.lean) | Derive visibility from dependency order. Check every module once, verify nested identities, and return unused module allowance to the graph balance. |

Blood compares some arena indices directly and truncates scratch space.
Lean represents the same syntax with immutable terms, ticks once per
declaration as well as during traversal, and uses a separate recursion
bound per operation. In particular a chain of head reductions consumes
Lean recursion depth while Blood can iterate at one depth. Both can
refuse a derivable input. The tests below compare outcomes on a fixed
corpus; no implementation equivalence theorem is assumed.

The [test writer](Checks/Runner.lean) constructs OCS/OCP bytes independently
of the reader. Both CLIs get the same files, including damaged checksums and
freshly reframed mutations. The harness checks exit code, verdict and refusal
stage, then requires byte-for-byte round trips for every decoded pair.
The [suite](Tests.lean) checks exact Lean fuel and one less for each genuine
pair, including `index`. For `counter_index` it also requires acceptance
at 1,100,000 ticks and limits measured cost to 976,000. The three
`counter_*` modules contain valid
refutations. For each of the 13 mistaken claims the suite cites the earlier
observation as its proposed proof, recomputes both digests, requires a
conversion mismatch with fuel left, and checks rejection by both CLIs.

| Blood tests in [`kernel/core`](../kernel/core) | Lean counterpart |
| --- | --- |
| `adversarial_tests` | `rawTests`: both Π maxima, Σ and Id formation, Boolean and list branches at both levels, based J, large Nat/Vec motives, sharing across domains and depths, all seven invalid edges plus index 128 in all three table roles. |
| `computation_tests` | [Computation](Checks/Computation.lean): predecessor and recursive result, head/tail/recursive list fields, vector step indices and seventh application, large eliminations, projections and substitution across two dependent binders. |
| `spine_tests` | [Computation](Checks/Computation.lean): open arguments at arities 1, 2, 6, 7, 8, 12, 16 and 17, lifting and cutoff, partial and extra applications, dependent arguments, intervening computation, opacity and exact fuel. A discarded `walk(capacity(16))` stays unevaluated but must type-check. |
| `conversion_tests` | [Conversion](Checks/Conversion.lean): the same 128 generated pairs at seed 27483. Check the digest of all 1,833 draws, infer both types, compare optimized and uncached descent, then replay each as a closed equality. There are 65 matches and 63 mismatches. |
| `framing_tests` | [Framing](Checks/Framing.lean): minimal encodings, overlong fields, truncations, malformed tags, checksums, all 256 byte values in both identifier positions, UTF-8, duplicates, maximum length and full transparent prefix with β/δ. |
| `module_tests` | Ordered witnesses, transparent and opaque aliases, equivalent but changed goals, proof count, 512 declarations, mixed prefix with exactly 32,762 proof nodes and one more. |
| `check_tests` | All 25 signatures, universes through explicit `U 31`, scope, self-application, capture, depth, gas and dependent projections. Blood's arena rollback and peak live nodes are specific to its implementation. |
| `graph_tests`, [graph budget tests](../integration/graph_budget_tests.blood) | [Graph](Checks/Graph.lean): independent writer, repaired nested frames, reversed imports, sibling slots, cross-module witness shifts, indirect opaque `Nat` witnesses `0` and `1`, and graph resource limits. |

The Blood 0.0.28 conversion test and its Lean counterpart agree on all
1,833 draws. Their byte sequence has SHA-256
`77647ecc4353f95f68d2d41bc91a711df1204e5da42f35f3021f86f7b9a2263a`.
The 18 mathematical pairs still match the 0.2.0 checksums byte for byte.
All ten mathematical graphs match the [graph checksums](../integration/graphs.sha256).
The local 0.8.0 archive uses BIR v33. Its 56 mathematical files match
the pinned digests. The 31 linked pairs carry program identities in
`entry_`, `live_` or `equiv_` labels. The [verification report](../docs/PROGRESS.md#build-history-and-replay)
records the build identities and Replay results.

The two midpoint modules each have 128 declarations with 83 proofs.
Their measured Lean costs are 159,716 and 162,836 ticks respectively.
`remaining` has 127 declarations, 82 proofs and costs 215,708 ticks.
The scan has 234 declarations, 168 proofs and costs 400,667 ticks.
The [scalar countdown](../examples/countdown.proof) has 221 declarations,
158 proofs and costs 318,988 ticks. The [recursive contract](../examples/recede.proof)
has 242 declarations, 166 proofs and costs 567,732 ticks.
`index` (282 declarations, 169 proofs, 895,940 ticks) and `counter_index`
(289 declarations, 171 proofs, 928,867 ticks) are checked by the standalone
executable and differential tests. Both are outside the 13 literal kernel
reductions. See [measurements](../docs/BENCHMARKS.md) for Blood costs
and the [optional circuit tests](../prover/README.md#measured-limits)
for examples where the checkers exhaust fuel at different sizes.

### Graph replay

The ten mathematical graphs and 25 linked graphs run through both
compiled checkers. These are deterministic counts from `blood-oath proof
bench math/NAME.proof --dag --json`, the [linked reports](../docs/OATHS.md#check-a-substitution)
for the implementations and comparisons, and [graphCorpus](Checks/Graph.lean). Conversion is included
in Blood fuel.

| Root | Modules | Declarations | Nodes | Blood fuel | Conversion | Peak Blood nodes | Lean fuel |
|---|---:|---:|---:|---:|---:|---:|---:|
| `unsigned` | 6 | 82 | 4,846 | 109,121 | 97,899 | 2,250 | 118,376 |
| `mergesort` | 8 | 107 | 9,137 | 214,233 | 190,901 | 4,839 | 219,544 |
| `index` | 22 | 282 | 28,595 | 861,564 | 778,892 | 11,615 | 895,940 |
| `examples` | 23 | 291 | 28,959 | 870,736 | 787,198 | 11,615 | 905,541 |
| `combined` | 27 | 365 | 33,502 | 961,066 | 867,436 | 11,615 | 1,003,600 |
| `compute` | 14 | 169 | 18,574 | 852,466 | 637,682 | 5,951 | 1,079,494 |
| `transfer` | 16 | 230 | 15,524 | 299,053 | 262,483 | 5,265 | 320,650 |
| `views` | 25 | 394 | 33,924 | 873,570 | 777,050 | 11,464 | 923,175 |
| `primes` | 15 | 235 | 17,610 | 437,839 | 383,781 | 5,277 | 475,342 |
| `words` | 15 | 235 | 17,272 | 380,525 | 337,593 | 5,552 | 407,692 |
| `double` | 4 | 210 | 14,785 | 301,762 | 258,592 | 4,686 | 333,995 |
| `repeated` | 6 | 236 | 16,867 | 366,407 | 317,431 | 5,830 | 402,754 |
| `equiv` | 8 | 239 | 17,409 | 379,502 | 328,196 | 5,830 | 417,621 |
| `bisect` | 8 | 265 | 18,633 | 406,394 | 356,232 | 6,644 | 444,367 |
| `split` | 8 | 267 | 18,653 | 422,157 | 371,901 | 6,680 | 458,461 |
| `bisect-split` | 11 | 280 | 20,317 | 498,173 | 443,591 | 7,421 | 539,899 |
| `trial` | 9 | 303 | 25,350 | 913,695 | 794,333 | 8,976 | 1,026,501 |
| `sieve` | 12 | 341 | 30,124 | 1,089,628 | 945,380 | 10,792 | 1,222,766 |
| `packed` | 17 | 415 | 40,979 | 2,235,877 | 1,985,605 | 16,608 | 2,504,497 |
| `trial-packed` | 21 | 442 | 45,252 | 2,583,224 | 2,311,000 | 17,766 | 2,873,547 |
| `direct-trial` | 8 | 300 | 25,272 | 1,131,444 | 1,000,974 | 9,008 | 1,250,664 |
| `direct-packed` | 19 | 441 | 42,841 | 2,482,550 | 2,225,868 | 16,993 | 2,761,830 |
| `guarded-trial` | 9 | 302 | 25,962 | 1,033,616 | 905,272 | 8,938 | 1,160,175 |
| `guarded-packed` | 21 | 447 | 44,158 | 2,486,418 | 2,227,672 | 17,539 | 2,765,716 |
| `prime-reference` | 8 | 300 | 25,463 | 1,045,880 | 919,170 | 8,867 | 1,171,372 |
| `prime-count` | 20 | 444 | 43,359 | 2,528,336 | 2,268,170 | 17,199 | 2,819,775 |
| `lower` | 10 | 440 | 42,451 | 1,340,937 | 1,200,953 | 15,461 | 1,431,431 |
| `lower_alt` | 10 | 440 | 42,275 | 1,334,933 | 1,196,387 | 15,461 | 1,425,064 |
| `lower_swap` | 13 | 447 | 44,159 | 1,387,621 | 1,242,317 | 16,167 | 1,480,384 |
| `upper` | 10 | 440 | 42,451 | 1,336,419 | 1,196,435 | 15,429 | 1,424,159 |
| `upper_alt` | 10 | 440 | 42,275 | 1,330,415 | 1,191,869 | 15,429 | 1,417,792 |
| `upper_swap` | 13 | 447 | 44,159 | 1,383,103 | 1,237,799 | 16,167 | 1,473,112 |
| `first_diff` | 6 | 415 | 37,096 | 1,045,589 | 929,699 | 13,014 | 1,117,087 |
| `total` | 8 | 418 | 38,188 | 1,010,297 | 895,285 | 12,630 | 1,073,612 |
| `export-search` | 8 | 418 | 38,188 | 1,010,297 | 895,285 | 12,630 | 1,073,612 |

For each pair the tests check exact Lean fuel, fail one tick below it and
reject an ill-typed imported proof with all integrity fields recomputed.
The tests also replace `squares_million`, the private bound `sum_ok`,
the loop induction and substitution proofs, each linked entry and
admission, and the final equality with `Zero`, recomputing every integrity
field. Both checkers reject each mutation at the affected declaration.
The prime and word tests target the mathematical graphs, the individual
algorithms and their comparisons, including the direct, guarded and
`requires` examples. They cover both write laws, the skip rule, bit positions,
shift bounds, loop progress and both sides of the comparison. The
three-module graph in `stride.ocv` costs 417,306 Lean ticks, and the
five-module graph in `mask.ocv` costs 537,609. Each fails one tick below.
`direct-mask.ocv` carries the eight-module `direct-trial` proof of
reference totality. [Direct](Checks/Direct.lean) checks both observations
at 9 and rejects altered inputs, results and proof bindings.
With `--full-artifacts`, `unsigned` and `double` also have literal graph reductions in
`KernelReplay.lean`, `repeated` and `equiv` in `LoopReplay.lean`, and
`bisect`, `split` and `bisect-split` in `CallReplay.lean` and `PairReplay.lean`.
The [million-input computation](../math/compute.proof) uses compiled replay.
The separate reversed diamond is a synthetic example.

Lean checks the 65,536-node limit for the serialized terms live at each
declaration: start with 180 signature nodes, add each statement and body,
then drop opaque bodies from the count. The formal environment retains
their witnesses for the consistency proof. Lean uses immutable terms for
synthesis and conversion; this count excludes their scratch allocations.
Blood measures and limits its actual term arena, including scratch.
Neither count bounds the whole process's heap or resident memory.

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
Checking the graph extracted from an OCV2 or OCV3 record establishes the
mathematical pointwise statements. The [independent validation](Checks/Counter.lean)
also checks the chosen point and failure against decoded `Report` or
`Library` bytes respectively. A direct OCV2 instead carries the reference
self-comparison and requires observing both linked programs.
[Blood's counterexample Replay](../kernel/RULES.md#scalar-oath-counterexamples)
remains responsible for the implementation digest and source locations.
