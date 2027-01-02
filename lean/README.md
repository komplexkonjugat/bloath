# Independent soundness proofs for Bloath 0.10.0

The [Blood kernel](../kernel/core/) checks a proof graph. This directory
defines the mathematics of the checks in Lean, proves theorems about
acceptance and provides an independent executable, `oath-replay`.
The consumer still decides which specification, inputs and program to
check. For example, a theorem about an insertion position for sorted
inputs cannot authorize an unchecked read on every slice.

| Start here | Question |
|---|---|
| [Standalone commands](#checking-a-program-and-an-edit) | Which files and consumer choices does a Check need? |
| [Graph soundness](#what-is-proved) | What does acceptance imply about the final sequent and its assumptions? |
| [Consumer jobs](#from-a-graph-to-a-program-claim) | How does that sequent imply correctness for actual program starts? |
| [Scalar](#scalar-bir-adequacy) and [ranked](#loops-and-recursive-calls) execution | How do contracts, references, calls and read-only views connect to BIR? |
| [Edits](#batch-preservation) and [final binaries](#final-binary-replay) | What extra obligations justify a change or an installation? |
| [External verification](#independent-kernel-check) and [comparison](#acceptance-comparison) | Which theorem exports and independent checkers are involved? |

## Checking a program and an edit

From `lean/`, use the pinned [Lean 4.37.1 toolchain](lean-toolchain):

```sh
lake build oath-replay
check=.lake/build/bin/oath-replay
```

The [offline walkthrough](../docs/OFFLINE.md) generates the two native
certificates for `example.midpoint` in `../mean/`. For those files:

```sh
"$check" --native-okc1 ../mean/entry.oks ../mean/entry.okc
"$check" --native-okp1 ../mean/entry.oks ../mean/entry.okp
```

Both require the consumer's statement and a closed graph. With no
`--expect-oath`, the [native CLI](OathKernel/Replay/CLI.lean) computes the
scalar identity from the supplied `.oks`. Approve that file independently.
For a separately pinned identity use `--scalar`, `--views` or `--point`
followed by `--expect-oath HASH`. The [role](OathKernel/Replay/Pin.lean)
is part of the identity. Selecting the view role alone adds no execution
theorem about a particular read.

For the [library exports](../docs/OFFLINE.md#check-the-native-library-exports),
use the graph charge printed by `--okc`:

```sh
name=../library/slices_interval
"$check" --native-okc1 "$name.oks" "$name.okc"
bill=$("$check" --okc "$name.okc")
ticks=$(printf '%s\n' "$bill" | sed -n 's/^CHECKED .* frames, \([0-9][0-9]*\) ticks, residual 0,.*/\1/p')
test -n "$ticks"
"$check" --compact "$name.pin" "$name.1" "$name.2" --fuel "$ticks"
```

`--okc` checks the package by itself. `--compact` compares the expanded
public stream with the supplied fixed pin and checks the graph at the
given budget. Exact fuel suffices; one tick less must fail. `--fuel`
comes last and cannot exceed 16,000,000. [Codec.checked](OathKernel/Codec.lean)
relates a successful compact Check to fixed streams and the same tick
charge. Inspecting the package cannot establish the consumer's choice
of pin.

### Replay with a linked program

There are separate routes for different requests:

* **Source Replay:** [`bloath replay`](../oath/author_replay.blood)
  relinks the source, reconstructs the obligation and checks the supplied
  certificate against it. See [the midpoint example](../docs/OFFLINE.md#replay-from-source).
* **Scalar reference Replay:** add `--reference REF.bir IMPL.bir`,
  `--reference-entry PKG:NAME`, `--entry PKG:NAME`, `--domain L:H`,
  `--witness N` and `--expect-oath HASH`, in that order, to the native
  pair command. The [worked example](../docs/OFFLINE.md#use-blood-as-the-reference)
  uses a byte argument. `CLI.compared` recovers the native reference
  oath hash and the result of the two-image comparison.
* **Site authorization:** the [safety plan reader](Main.lean) takes the
  original BIR and consumer-selected entry. For a changed image, supply
  the edited bytes and exact site coordinates. A mixed plan also needs
  the read-only inferred plan.

For a single checked site, with `entry` and `site` taken from the reviewed
selection, the command is:

```sh
"$check" --safety-plan original.bir safety.plan --entry "$entry" \
  --edited edited.bir "$site"
```

Put `--inferred inferred.plan` before the coordinates when required.
See [the CLI tests](Checks/SafetyTests.lean) for the selection and file
order. A successful local check applies only to its stated sites and
conditions. It does not imply the function returns the intended value.

## What is proved

The subject of the core theorems is a flat **intuitionistic tree-sequent
graph**. The pure-Blood `oath_kernel` contains 620 lines of code. The
[design](../DESIGN.md#the-proof-kernel) describes its seven files.
The Lean definitions and proofs are separate from that runtime. The
0.10.0 Lean tree contains no files from the previous proof calculus.

1. [Tree](OathKernel/Tree.lean) has two cases, `nil | fork l r`.
   A data variable denotes a tree. A unary predicate denotes a function
   `Tree → Prop`. An environment supplies both kinds of assignment.
   [Foundation](OathKernel/Foundation.lean) interprets formulas, including
   existential predicate binders. Binding a predicate leaves data values
   unchanged.
2. [Wire](OathKernel/Wire.lean) reads each expanded **13-byte row** as
   an opcode and six little-endian 16-bit fields. Explicit DAG substitutions
   record how a shared expression changes under a variable replacement.
   [Substitution](OathKernel/Substitution.lean) proves their interpretation,
   including the freshness conditions for crossing binders.
3. [Computation](OathKernel/Computation.lean) handles the paramorphic fold.
   At a fork the step sees the original node together with both recursive
   answers. [Induction](OathKernel/Induction.lean) proves the corresponding
   structural rule and shows why freshness of the second variable matters.
4. [Inference](OathKernel/Rules.lean) and [the row machine](OathKernel/Machine.lean)
   justify facts from their earlier premises. Each fact carries the grants
   used in its derivation. A successful frame answers its exact public
   request.

### Checked imports and relocation

[Module scopes](OathKernel/GraphCheck/Scope.lean) determine which earlier
declarations are visible. A [dictionary entry](OathKernel/GraphCheck/Dictionary.lean)
shares a public expression only after checking its relocated operands and
free-variable masks. [Relocation](OathKernel/Relocate.lean) transports
references to syntax and proofs while preserving the identities required
by their uses.

The [graph checker](OathKernel/GraphCheck/Wire.lean) reserves work for
the entire graph, then decodes and checks it. `pin_plan` fixes the public
plan independently of the detached proof. `graph_sound` proves that:

* the decoded inputs are the supplied bytes and the work fits the budget;
* the residual contains each exposed external leaf exactly once;
* in every interpretation satisfying those leaves, the final public
  sequent holds.

`graph_closed` removes the last hypothesis when the residual is empty.
The scope and grant checks still apply to unused imports. The
[support calculation](OathKernel/GraphCheck/Support.lean) determines which
external obligations the root actually uses.

## From a graph to a program claim

[`OathKernel.Job (Start : Type)`](OathKernel/Job.lean) is polymorphic in
the type of program starts. A start may be a scalar tuple, a pair of views
or another consumer-defined value. These fields give it meaning:

```lean
structure Job (Start : Type) where
  expected : Subject
  consumerPin : Bytes
  root : List Row
  η : Relations
  permitted : GraphCheck.Leaf → Prop
  required : Start → Prop
  represents : Start → Env → Prop
  correct : Subject → Start → Prop
```

The subject fixes target, entry, ordered links, original, ordered edits,
candidate, released image, domain, observation and external policy.
`represents : Start → Env → Prop` relates a required start to a logical
environment. It can allow several representations of the same start.
The proof producer cannot choose a new interpretation.

`Job.Accepted` needs graph acceptance and five further obligations:

| Obligation | Meaning |
|---|---|
| `ExactBinding` | Literal agreement of the subject, public pin and last frame's public rows with the job |
| `Admission` | An admission witness: at least one required start has a representation satisfying the premise |
| `Coverage` | Every required start has such a representation |
| `Adequacy` | At every represented required start, the premise and conclusion imply the requested correctness property |
| `AuthorizedResidual` | Each exposed leaf is permitted at that site and the external assumptions hold in the selected interpretation |

`Job.consumer_sound` gives a nonempty required domain and correctness at
every required start, together with the binding and residual facts.
`Job.noResidual` discharges the external obligation for a closed graph.
The [byte adapter](OathKernel/JobAdapter.lean) connects the bounded public
root to the exact final row span in the consumer pin.

### Native statements and certificates

[Native](OathKernel/Native/) separates statement decoding, transport and
semantics. `decodeNativeOKS1_canonical` recovers the native descriptor
and public graph. Both `replayNativeOKP1_exact_binding` and
`replayNativeOKC1_exact_binding` recover the exact binding and a closed
result. The [bridge theorems](OathKernel/Native/Bridge.lean)
`native_okp1_consumer_sound` and `native_okc1_consumer_sound` also
require the consumer job, a bounded root, admission, coverage and
adequacy. They then imply `j.goal` for every start.

The refusal theorems cover a different subject, a remaining external
obligation or a budget below the graph charge. Compact decoding can
already fail at the lower budget. [Expansion uniqueness](OathKernel/Native/Budget.lean)
ensures that any successful expansion gives the same fixed streams.

## Scalar BIR adequacy

[Adequacy](OathKernel/Adequacy/) connects consumer requests to linked
Blood intermediate representation (BIR v33). External Lean tools can
read the output of [`bloath emit`](../docs/SUPPORT.md#export-linked-bir)
with `Oath.BIR.Generic.V31.decodeModule` in
[`Oath/BIR/Generic/Decode.lean`](Oath/BIR/Generic/Decode.lean).
Decoding recovers the linked module. A program proof also needs the
selected entry, specification and execution argument.

In [Scalar](OathKernel/Adequacy/Scalar.lean),
`Query` gives each start a block of comparisons. The consumer reconstructs
both columns and includes the admission witness. Equal blocks may share
one derivation. `Query.Covers` requires every required input's block to
be present. To use `Query.sound`, the consumer must also show how agreement
on that block implies the desired program observation.

| Request | Operational conclusion and conditions |
|---|---|
| [Contract](OathKernel/Adequacy/Contract.lean) | The precondition is defined. True gives a normal return in range satisfying the postcondition. False gives entry denial. The executable tuple enumeration limits the sum of input widths to 16 bits. `checked_contract_on` can take a separately proved cover. |
| [Bounded function](OathKernel/Adequacy/Bounded.lean) | On each input in the selected domain both input and answer fit, and the linked execution returns the independently supplied value. Signed mathematical values have their own representation bound. |
| [Reference](OathKernel/Adequacy/Specification.lean) | Both linked entries return the same word throughout the inclusive interval. The reference denies the other represented inputs. The executable comparison bounds `hi - lo` by 65,535 and checks the admission witness. |

`native_checked_source` binds source bytes and a linked image. Its
operational conclusion concerns that image. A source-to-BIR claim needs
the applicable [source semantics and correspondence](Oath/Source/).
The scalar theorems do not automatically extend to every operation
recognized by the [Blood frontend](../docs/SUPPORT.md#native-coverage).

### Fixed-width operations

The [integer semantics](Oath/BIR/Generic/Arithmetic.lean) distinguish
checked and wrapping arithmetic. Division and remainder have separate
zero and signed-minimum cases. A shift needs the correct comparison of
its count with the operand width. The [word tests](Checks/WordCases.lean)
exercise concrete encodings. For example, the [midpoint proof](../docs/BRIDGE.md#ordered-mean-contract)
needs a safe narrow computation and equality to a separately widened sum.

### Owned arrays and prime counting

[Array semantics](Oath/BIR/Generic/Arrays.lean) specify the actual slot,
width, length and index. `load_step`, `store_step`, `store_frame` and
`read_after_write` distinguish the addressed cell from the rest of the
array. An immutable slice cannot supply a writable owner.

[Counting](Oath/BIR/Counting.lean) relates a bounded factor search to
primality. The [native Blood proofs](../native-math/primes.proof) derive
the inclusive count recurrence. A [packed sieve](../docs/PRIMES.md#what-each-bit-means)
also needs an invariant relating each bit to the candidates already
marked, together with arithmetic and storage safety for the linked loops.
An arithmetic library Check alone establishes no array invariant.

## Loops and recursive calls

[LoopsAdequacy](OathKernel/LoopsAdequacy/) uses separate families for
loops, calls and read-only views. The [induction job](OathKernel/LoopsAdequacy/Induction.lean)
keeps one interpretation for the family and instantiates a checked
induction at the depth needed by a start. `Task.Steps` supplies a live
start, base case, successor step and the link from the chosen depth to
the final result.

* [Ranked visits](OathKernel/LoopsAdequacy/Ranked.lean) allow replies
  only below the current rank. The entry prefix, suspended state and
  simultaneous transfer belong to the recovered path.
* [Loops](OathKernel/LoopsAdequacy/Loops.lean) require local progress
  for that path. `native_loop_frame` covers the live cells on the
  backedge. `native_loop_termination` uses the contract proof and the
  checked induction to establish termination.
* [Recursion](OathKernel/LoopsAdequacy/Recursion.lean) accounts for each
  child call and its continuation. A failed reply cannot be replaced by
  a successful sibling. Comparisons allow different depths on each side.
  `native_caller_blame` covers a failed helper obligation.

These are implications with explicit local premises. The graph budget
limits checking work. It does not furnish a decreasing measure for a
program or make an unfinished continuation a successful exit.

### Immutable views and calls

[Views](OathKernel/LoopsAdequacy/Views.lean) recovers the initial and
visit paths from the same image as the selected helper. `View.LeafRule`
requires the two-argument midpoint contract on ordered arguments and
denial on the remaining pairs. `View.Spec.post` always requires the
result bound and adds exact equality under the specified condition.

`native_immutable_pair` uses a common result on the safety domain, even
where conditional exactness alone would leave the answer open. This
matters for [replacing a midpoint helper](../docs/SLICES.md#substitute-a-helper)
on unsorted input. A reproduced trap in the safety domain already
contradicts a positive result. A value mismatch additionally needs
the exactness condition.

## From a checked graph to an optimized program

The [refusal and preservation results](OathKernel/Adequacy/Refusal.lean)
keep the source of each claim explicit. For example, a reference may
deny a call outside its interval while the implementation accepts it.
`Comparison.Result.preserve` handles the interval. `Result.export_denial`
requires coverage of the implementation's own exported entry. `Result.release`
requires a checked release binding before transferring the result to
relocated sites.

### Batch preservation

[Batch validation](Oath/BIR/Generic/Batch.lean) checks distinct requests,
recovers each location and physical field from the original image, and
compares the complete edited image. Each request must also be authorized
on every relevant visit. In [the authorization bridge](OathKernel/BIR/Authorization.lean),
`GroundBridge.preserved` takes the decoded original, validated batch and
coverage. `visit_pdo` restricts preservation to starts justified by the
checked implementation visits. A finite list of starts cannot silently
be widened to every input of a public ABI.

The [project build guide](../docs/OPTIMIZATION.md) separates BIR edits,
release linkage and final translation. A changed binary digest alone
establishes none of these preservation results.

## Counterexample Replay

[Replay](OathKernel/Replay/) provides a separate [point checker](OathKernel/Replay/Counter.lean).
`--native-ocv` reads OCV1 for a contract point, OCV2 for a typed scalar
point and OCV3 for arguments that can include views. The consumer fixes
the linked image, entry, platform, binding, point and observation.
OCV2 and OCV3 include a statement and proof for the point request.

`Counter.inspected` connects acceptance to a decoded execution.
`Counter.refutation` shows that execution violates the selected claim.
The specializations `contract_refuted`, `scalar_refuted` and
`views_refuted` record the additional premises needed to exclude the
corresponding positive claim. See [the three concrete cases](../docs/OFFLINE.md#replay-a-counterexample).
Rejection of a certificate alone leaves `UNKNOWN`.

## Final-binary Replay

The [native ground bridge](OathKernel/Replay/Ground.lean) takes one
selected linked export and no edits. The consumer fixes the target,
symbol, image, digest, statement, route and installation profile. The
final public frame compares the pinned commitment with the one measured
from the delivered bytes. The target check separately validates translation
of the export. For the [native directory layout](../docs/OFFLINE.md#native-oks1-delivery):

```sh
"$check" --native-wasm "$wasm_pin" "$wasm_bundle"
"$check" --native-x64 "$native_pin" "$native_bundle"
```

LLVM is the default. For a structural delivery append `--structural`.
Optional `--cached` and `--fuel N` follow in that order. Both target
theorems require successful Replay, including the installation check:

* `Ground.Wasm.replayed` binds the Wasm32 signature, selected BIR and
  delivered module. For a model refining the BIR behavior, the conclusion
  is the corresponding [optimized or structural result](Oath/Wasm/Replay/).
  The profile assumes fresh private memory and route-specific word and
  trap conventions.
* `Ground.X64.replayed` binds the selected BIR, signature and Linux
  x86-64 ELF shared object. Given the required release runs, it supplies
  the [optimized or structural correspondence](Oath/X64/Replay/).
  The installation contract includes SysV, executable text, stack and
  TLS separation, floating-point state and the selected trap convention.

`--wasm-ground` and `--native-ground` use the separate
[full build delivery](../docs/OFFLINE.md#full-build-delivery), including
source and release records. The [pure-Blood validator](../e2ev/main.blood)
is a different executable. Document which route accepted a delivery.
The target assumptions about the actual runtime, loader and machine
remain part of the trust boundary.

## Reproduce the checks

Run from `lean/` after the [Blood bootstrap](../docs/OFFLINE.md#prepare-the-tools).
The [verification driver](Verify.lean) checks the pinned Lean version
and revision. It uses GNU `time` for the kernel reduction unit.

```sh
LEAN_NUM_THREADS=2 lean --run Verify.lean --external
```

By default this cleans Lake output, builds the libraries and executables,
checks imports and theorem roots, rebuilds `Refusal.olean`, runs the
expressiveness and adequacy checks and executes `oath-tests`.
`--keep-lake` retains reusable outputs and prunes stale modules. With
the distribution's proof directory available, append the directory
and optionally the matching `bloath` executable:

```sh
LEAN_NUM_THREADS=2 lean --run Verify.lean --keep-lake --external \
  ../build/bloath/proofs ../build/bin/bloath
```

For just the native Replay examples and refusal controls, after building
`oath-replay`:

```sh
lake env lean --run Checks/NativeReplayGate.lean --cli .lake/build/bin/oath-replay
```

The [gate](Checks/NativeReplayGate.lean) checks the compiled modes against
matching and changed inputs. [Native wire tests](Checks/NativeWireTests.lean)
also generate vectors with Blood. These tests compare implementations
on concrete inputs. Universal results come from the theorem statements
and their proofs.

### Real proofs by Lean kernel reduction

[Refusal](Refusal.lean) combines general refusal theorems with small
closed checks by `decide +kernel`. `Verify.lean` runs this unit in a
fresh process, with a 4,096 MiB allocator limit and measured peak RSS
below 3.5 GiB. Compiled artifact Replay and kernel reduction have different
coverage. A compiled Check of a large file does not imply that Lean
reduced that entire file in its kernel.

## Independent kernel check

`--external` runs [External.lean](External.lean). It selects theorems
from [Audit](Audit.lean) and [Refusal](Refusal.lean) and exports their
types, proof bodies and transitive dependencies with `leanexport`.
[The inventory reader](Inventory.lean) checks the selected names and
fingerprints against [theorems.tsv](theorems.tsv).

For 0.10.0, `nanoda` rechecked **3,629 theorem roots** and their
dependencies, **35,283 declarations** in total. The permitted axioms
were strictly **`{propext, Quot.sound}`**. **0%** of the roots depended
on `Classical.choice`.

The driver requires confirmation of every requested theorem. As a
negative control, `nanoda_bin` must reject the installed `Nat.strongRecOn`
export because it uses `Classical.choice`. These checks depend on the
exporter and checker binaries reading the intended declarations.

## Acceptance comparison

The [comparison](Checks/AcceptanceComparator.lean) checked **45 statements**
with **five independent checkers across six configurations**. The
[challenge](Challenge.lean) and [solution](Solution.lean) use the same
ordered list in [comparator.json](comparator.json). On Linux with `bwrap`
available:

```sh
LEAN_NUM_THREADS=1 lean --run Checks/AcceptanceComparator.lean > comparator-report.json
```

Alternatively add `--comparator` to `Verify.lean`. The driver builds a
temporary project, runs the sandboxed Lake comparison, exports the selected
closures from both modules, compares them and checks the axiom policy on
the actual exports. It then requires all six reports for the solution:

| Independent checker | Required configuration labels |
|---|---|
| Lean | `Lean default`, `Lean paranoid` |
| lean4lean | `lean4lean` |
| nanoda | `nanoda` |
| con-leche | `con-leche` |
| con-ron | `con-ron` |

Default and paranoid are two modes of the same Lean checker. The result
covers the selected acceptance statements. The larger theorem inventory
uses the separate `--external` workflow.
