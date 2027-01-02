# Bloath 2027.1.0 design

The consumer decides what must hold before opening a proof. For example, a
reviewer may require the floor average for **every** pair `lo < hi`. A new
implementation that works only when `hi - lo == 1` can satisfy its own inline
contract and still fail that review. The domain, observation and selected
code all belong to the verification request.

There are three distinct uses of this principle:

| Decision | Consumer fixes | Required result |
|---|---|---|
| [Proof-backed rewriting](docs/OATHS.md) | Reference or external oath, inputs and observations | Agreement on all permitted inputs, including the applicable failure and state observations |
| [Proof-directed optimization](docs/OPTIMIZATION.md) | Original linked code and ordered edit sites | The guards hold wherever reached and the edited program preserves the required behavior |
| [End-to-end verification](docs/OFFLINE.md) | Selected input program, target, entry, ABI and installation | The delivered bytes pass the corresponding translation and installation checks |

These decisions compose only when the output of one check is the exact input
of the next. A proof about a mathematical library, an agreement proof for two
Blood functions and a check of a delivered binary have different subjects.

## From source to a consumer job

1. Select an opted-in entry and link its callees. Bloath resolves
   the marked definition, including a selected method instance, in the
   [compiler checkout](oath/native_method.blood). The verification boundary
   follows reachable code. A proof file cannot nominate extra entry points.
2. Read the actual Blood intermediate representation (BIR v33). Reconstruct
   signatures, contracts, calls, paths, guards and observable exits. The
   [bridge](docs/BRIDGE.md) describes the supported alternatives and their
   refusal conditions.
3. Build the [subject and obligation](oath/native_verify.blood). A subject
   records the target profile, entry, ordered links, original, ordered edits,
   candidate, release, domain, observation and external policy. The consumer
   also fixes the public graph pin and the exact public rows of its root.
4. Elaborate [headerless declarative proofs](docs/PROOFS.md) or generate
   candidate derivations. The [linked checker](declarative/linked.blood)
   constructs the required statement independently, before processing the
   attachment. A proof may choose intermediate facts, never the final goal.
5. Run a fresh [kernel job](kernel/core/job.blood). The closed path uses a
   permission predicate that rejects every external leaf and requires
   `Accepted([])`. Retain the consumer inputs separately from the producer's
   certificate, including on a cache hit.

**Check** is the standalone certificate check against pinned inputs.
**Replay** from source repeats selection, linking and reconstruction, then
performs the Check or reproduces a counterexample. Where a mode requires an
admission witness, the consumer checks a concrete permitted start. A theorem
whose premise is impossible cannot supply that start.

## The proof kernel

[`oath_kernel`](kernel/core/) contains **620 lines of code** in seven pure
Blood files, excluding blank lines and comments. The trusted checker works
on flat intuitionistic tree-sequent graphs. Source syntax, proof search,
library loading, compression and program translation all live outside it.

### Values, predicates and sequents

The universal data domain is the finite binary tree `Tree`: `nil | fork l r`.
Words, sequences and machine states have representations in this domain.
The [Lean interpretation](lean/OathKernel/Tree.lean) keeps truth in `Prop`.
An environment supplies tree variables and unary relation parameters. A fact
is a sequent with one antecedent and one conclusion. Conjunction packages
several assumptions into the antecedent.

`left` and `right` project the children of a fork and return `nil` on `nil`.
Selection distinguishes `nil` from a fork. A **paramorphic fold** makes the
original node available alongside both recursive results. In mathematical
notation, for base `z` and step `s`:

```text
F(nil)       = z
F(fork l r)  = s(fork (fork l r) (fork (F(l)) (F(r))))
```

The [computation rule](kernel/core/compute.blood) checks this precise argument
and its substitution into the step. Structural induction separately checks
the base and a fork case with hypotheses for both children. No loop, machine
instruction or arithmetic tactic adds a logical primitive.

The logic includes equality, truth, falsehood, conjunction, disjunction,
implication, tree quantifiers, relation application and **existential
predicate binders**. A defining predicate may be introduced for a formula
independent of that predicate. Elimination checks that the bound relation
does not escape into the conclusion. The [cell table](kernel/core/data.blood)
tracks free tree variables and relations in separate 64-bit masks.

### What a row can establish

Each expanded row is **13 bytes**: one opcode followed by six little-endian
16-bit fields. Fields have opcode-specific roles. An expression can refer
only to the existing node prefix. Public and private rows share local node
numbers within a frame.

| Component | Check |
|---|---|
| [Public prefix](kernel/core/check.blood) | Expressions, up to 64 grants, then one request giving antecedent, conclusion and closed identity |
| [Substitutions](kernel/core/substitution.blood) | Explicit DAG rows link source, destination, variable and argument. Child substitutions must agree; binder crossing requires freshness. |
| [Inference](kernel/core/rules.blood) | Check the exact premises and conclusion against earlier facts, propagating only the grants used by those facts |
| [Answer](kernel/core/check.blood) | The referenced fact must have precisely the two formula addresses requested in this frame |

For example, substituting a tree into a fold affects its input and base.
If the step binds the variable being replaced, its body stays unchanged.
Otherwise the binder must be fresh for the replacement. Sharing a subgraph
does not relax these conditions.

### Graphs, imports and residuals

[Graph checking](kernel/core/graph.blood) reserves the work for the whole
graph before decoding rows. Each module names distinct earlier dependencies.
The final module's traversal must cover all modules in order. A descriptor
may reuse an earlier dictionary entry only when its relocated expression and
both masks match exactly. Relocation changes syntax addresses; variable and
binder numbers retain their meaning.

Every grant is checked, including unused grants. A positive source is the
one-based index of an earlier in-scope frame with truth as antecedent and the
matching identity and conclusion. Source zero denotes an external request.
A reverse walk from the last frame follows the grants actually used by each
answer. The remaining external leaves identify frame, slot, subject and
formula. Permission alone cannot establish their truth. Closed native
certificates require an empty residual.

| Limit | Maximum |
|---|---:|
| Expanded pin and proof together | 8,388,608 bytes |
| Modules / dependency edges / depth | 32 / 128 / 16 |
| Frames / total rows | 4,096 / 262,144 |
| Public and private rows per frame | 65,535 |
| Graph work | 16,000,000 ticks |

The graph budget is positive. Preflight charges scopes, public rows,
descriptors, grants and proof rows; the second pass must reproduce the bill
and consume both streams exactly. A search budget controls a different
operation. Disabling search cannot bypass checking.

## Encodings and identity

* [Native OKS1](declarative/statement.blood) contains the `OKS` version 1
  header with the native extension, a length-delimited subject descriptor,
  the fixed public graph and a SHA-256 checksum. Decoding reconstructs the
  job and compares its public pin byte for byte.
* [OKP1](declarative/payload.blood) carries a graph pin and detached proof
  stream with a checksum. The writer emits codec D. The reader also handles
  codec C and fixed rows.
* [OKC1](kernel/cert.blood) packages a job description and compact graph.
  The native path supplies an empty permission book, checks the consumer's
  own job and requires both zero mask and zero residual. The packaged
  description has no authority to replace the consumer's.
* [Counterexamples](lean/OathKernel/Replay/Counter.lean) use OCV1, OCV2 or
  OCV3 for particular point requests. Reproducing a violation refutes a
  universal assertion; a successful run at one point cannot prove it.

Checksums detect damaged encodings. An [oath hash](docs/OATHS.md#what-identifies-the-result)
identifies an approved promise. Neither comparison substitutes for matching
the subject, public rows, observation and permissions. In particular a
producer can recompute a checksum after changing a goal.

## Independent soundness proofs

The [Lean metatheory](lean/README.md) is external to the Blood checker.
[`OathKernel.Job (Start : Type)`](lean/OathKernel/Job.lean) is polymorphic
in the consumer's start states. `represents : Start → Env → Prop` connects
each such state to a logical environment. The consumer supplies `required`
and `correct` and must establish:

1. **Admission:** some required start has a representation satisfying the
   premise.
2. **Coverage:** every required start has such a representation.
3. **Adequacy:** for each represented required start, the premise and
   conclusion imply the requested correctness property.
4. **Binding and residuals:** graph acceptance is for the exact subject,
   pin and root. Every residual must be allowed and true in the same
   interpretation. An empty residual suffices for the last condition.

`Job.consumer_sound` combines these obligations. The
[scalar and reference results](lean/OathKernel/Adequacy/) and
[loop, recursion and view results](lean/OathKernel/LoopsAdequacy/) supply
specialized arguments. [Independent Replay](lean/OathKernel/Replay/) connects
the native wire formats to the checks and provides Wasm32 and x86-64 bridges.
The hypotheses of each bridge matter: checking an arbitrary graph cannot
establish that a compiler chose the right graph.

`nanoda_bin` rechecks exported theorem closures with the permitted axioms
restricted to `{propext, Quot.sound}`. The separate
[acceptance comparison](lean/README.md#acceptance-comparison) checks 45
statements with **five independent checkers across six configurations**.
Default and paranoid are two modes of the same Lean checker.

## Trust boundaries

| Kind of assurance | Scope |
|---|---|
| Program proof | The consumer's specific obligation, on its stated inputs, with the selected observation and any explicit assumptions |
| Independent soundness proofs | Formal graph checking and the specified operational, adequacy and target theorems under their stated hypotheses |
| Tests | Blood and Lean agreement on concrete encodings, changed inputs, refusals, evaluator runs and target executions. These check implementations on the cases exercised. |
| Remaining trust | The reviewed promise, consumer selection, implementation and execution of the checkers, and any compilation stages outside a checked translation. Target profiles still rely on their ABI, loader, runtime, operating system and hardware assumptions. |

The pure-Blood [`bloath-e2ev`](e2ev/) and independent Lean `oath-replay`
have separate entry points and acceptance conditions. Record which ran and
what they checked. Unsupported BIR, failed reconstruction, exhausted limits
and refused proofs leave the requested result `UNKNOWN`. A concrete
counterexample requires its own successful reproduction.
