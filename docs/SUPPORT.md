# Which Blood programs can Bloath 0.10.0 verify?

Choose the observation before choosing the proof. A safe read, a correct
search result, agreement with a pinned algorithm and a checked binary are
four different requests.

| If you need to establish… | Start here |
|---|---|
| A marked function respects its inline contract | [Typed entry and exits](BRIDGE.md#typed-entry-and-exits) |
| An implementation preserves an approved behavior | [Pinned oaths](OATHS.md) and [typed comparison](BRIDGE.md#what-replay-establishes) |
| A loop or recursive call makes progress | [Continuation folds](BRIDGE.md#scalar-loops) and [the example libraries](../native-math/oaths/) |
| Bounds, termination or search results over borrowed inputs | [Read-only slices](SLICES.md) |
| A runtime check can be removed | [Inspect local checks](#inspect-local-checks) and [optimization](OPTIMIZATION.md) |
| A delivered binary matches the selected program | [Binary checkers](#binary-checkers) |

## Discover functions with `@oath`

`@oath` opts a Blood function into verification. `requires` and `ensures`
are its inline contract. A separate [oath](OATHS.md) pins a promise outside
the implementation. Project commands select marked entries and entries in
`oath.lock`; verification follows their calls. Unrelated functions stay
outside the verification and rewrite scope.

From the repository root, inspect a specific entry:

```sh
bloath diagnose examples/midpoint.blood example.midpoint --json
bloath goals examples/midpoint.blood example.midpoint --safety --json
```

The [project interface](../oath/main.blood) accepts a file, a package or a
workspace. The current directory is the default. A member directory uses
the enclosing workspace for dependencies. Use a qualified name when a
short name is ambiguous. `diagnose` inspects the selection without writing
a proof, lock or cache. Only `pin` updates the reference in `oath.lock`.

To inspect an explicit attachment, select the function and pass the file
to `bloath check`. Add `--json` for a [goal report](PROOFS.md#inspect-proof-costs):

```sh
bloath check examples/midpoint.blood example.singleton --mode contract --proof exits.proof --json
```

Here `exits.proof` contains `attach entry { finish by exits; }`. This
example intentionally illustrates [an open result](goals/singleton.txt).
Naming a function and recognizing its signature do not guarantee that a
proof method can close it.

## Export linked BIR

`bloath emit [PATH] FUNCTION --out FILE.bir [--json]` exports the canonical
linked Blood intermediate representation (BIR v33) for one function.
The function must compile and link, but it can be unmarked, unproved or
outside the supported proof fragment. Export runs no proof search and
never reports `PROVED`. The JSON receipt gives `status: "emitted"`, the
target, file path, byte count and SHA-256 digest. External Lean tools can
read the file with [the linked BIR decoder](../lean/Oath/BIR/Generic/Decode.lean).

## Native coverage

The native `B`, `P` and read-only `S` profiles describe the linked operations
and proof obligations below. A program combining them must satisfy the
conditions of every operation it reaches.

| Profile | Supported cases | What remains to prove |
|---|---|---|
| `B`: values and exits | Unit, `bool`, `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, tuples, supported nominal structs and enums, typed failure payloads | Exact widths, tags, field order, normal and failure exits, contract and arithmetic guards |
| `B`: calls and state | Linked typed helpers, selected method instances, multiple `requires` clauses, `@invariant` and one supported mutable owner | Call arguments, helper preconditions, resumed result, final invariant and unchanged fields |
| `P`: progress | Branches, switches, early exits, supported cleanup paths, bounded loops and recursive calls | The actual continuation fold reaches a safe exit; exhaustion cannot supply an answer |
| Read-only `S` | `[u8]`, `[u32]`, `[u64]`, `str`, supported borrowed views, subviews, byte cursors and packed reads | Bounds, endpoint arithmetic, UTF-8 boundaries, byte order and any required result |

### Scalars and guards

Both signed and unsigned operations retain the semantics of the linked
instruction. Checked, wrapping and widened arithmetic can have different
results. A signed division needs a nonzero divisor and exclusion of the
minimum value divided by `-1`. The same overflow case matters for the
checked remainder. A guard may be discharged by the path that leads to the
operation. The [signed examples](../oath/native_guard_tests.blood) remove
each necessary clause separately to check this distinction.

### Calls, nominal types and owners

An entry can reject at the authenticated `requires` prefix. A failed
precondition of a helper is the caller's responsibility. The checker
preserves [error types and their order](../oath/native_nominal_tests.blood),
including where two types happen to have the same layout. A normal return
and a declared failure are distinct even if their payloads coincide.

An incoming `@invariant` restricts the allowed starting values. The linked
predicate must still be checked for constructed values. A mutable owner
must be an invariant-bearing struct at the entry. The final state is
observable, including fields that should be unchanged. Compare the
[owner and field tests](../oath/native_invariant_tests.blood).

### Progress and views

[Loop and recursion tests](../oath/native_progress_tests.blood) cover a
bit-reversal loop, typed state and a recursive alternative. The walker
retains the live caller, registers and slots at a cut. Reaching a pending
continuation on a permitted path prevents a proof.

A slice length is measured in elements; a string length is measured in
bytes. Substrings additionally require valid UTF-8 boundaries. The standard
library's little- and big-endian reads (`LoadLe` and the `LoadBe` operation
expressed using byte swaps) share byte-span obligations. In the linked
[packed-read implementation](../oath/native_storage.blood), four- and
eight-byte little-endian reads use `LoadLe`; 16-bit reads use checked
scalar accesses. See [the cursor loop](../oath/native_packed_tests.blood).

## Inspect local checks

```sh
bloath goals release-examples/search/export.blood example.binary_search --safety --json
```

Inspect the individual operations, their source locations, remaining checks
and `safety.open_sites`. A list of discharged sites alone establishes
neither termination nor whole-function equivalence. A function without
arithmetic or bounds checks can still have unsupported operations.

* `--assume PARAM:LO:HI` supplies inclusive bounds for a zero-based argument
  during inspection. A result relying on those extra assumptions is
  `CONDITIONAL`. Bloath refuses certificate emission with `--assume`,
  and conditional results cannot authorize a build edit.
* `--plan-out NEW_DIR` exports the original BIR and a proposed safety plan.
  Check any edited image against the original and the selected sites.
  Keep the original guards for unresolved operations.

For a supported marked or pinned entry, use
`bloath prove [PATH] FUNCTION --safety --out FILE.okp|FILE.okc` to save a
consumer-bound native `oath_kernel` certificate. Choose one suffix and
keep it for Replay: `bloath replay [PATH] FUNCTION FILE.okp --safety --budget 0`.
See the [offline example](OFFLINE.md#replay-a-safety-certificate).
[Proof-directed optimization](OPTIMIZATION.md) also requires validation
of the proposed change.

## Interpret results

| Result | Meaning |
|---|---|
| `PROVED` | The requested obligation is established for its stated scope. Inspect the mode and domain. |
| `REFUTED` | A permitted input reproduces a violation. Preserve the counterexample and the exact code. |
| `UNKNOWN` | Reconstruction or proof failed, a limit was reached, or the request is unsupported. |
| `CONDITIONAL` | A needed assumption remains. Treat the result as insufficient for an unconditional change. |

Use **Evidence** only for the union of **certificates** (`.okp` or `.okc`)
and **counterexamples** (`.ocv`), as in fields such as `evidence_id` that
can refer to either kind of artifact. A refused certificate supplies no
counterexample. In a [native goal report](PROOFS.md#inspect-proof-costs),
even a locally falsified expression may have unknown reachability.

## Replay a counterexample in Lean

The independent checker needs the selected BIR, entry, platform, binding,
input and expected observation. Supply them from the consumer's request.
For the contract case in the [native Replay tests](../lean/Checks/NativeReplayGate.lean),
`input.bir` and `evidence.ocv` are the corresponding files:

```sh
oath-replay --native-ocv evidence.ocv input.bir \
  --entry example:example.run_start --platform x86_64-unknown-linux-gnu \
  --binding 814e567321a926eeb92bf29ba88f86202b2021cc549574a8c72bfb6bede74afb \
  --point '[101]' --contract
```

This input violates a postcondition. `--contract` selects a contract trap.
Use `--scalar VALUE` or `--views VALUE` for an expected return, or `trap`
in place of `VALUE` for a safety violation. The view example uses
`--point '[[9,20,7],1]' --views 21` with its own image, entry and binding.
The checker verifies the typed coordinate and reproduces the observation.
A mismatched binding or trap origin invalidates the report.

## Binary checkers

The pure-Blood `bloath-e2ev` checks supported Wasm32 modules and Linux
x86-64 shared objects. Independent Lean `oath-replay` has native Wasm32
and x86-64 Replay modes. Each requires its own [pinned inputs and delivery
layout](OFFLINE.md). A source proof alone leaves the translation to machine
code outside the result.

## Where verification stops

* Mutable slices, arbitrary aliases and general heap or external service
  behavior fall outside the typed read-only profile. The single mutable
  owner rule does not extend to an arbitrary mutable borrow.
* The [typed signature check](../oath/native_types.blood) limits each
  function to eight parameters and 1,024 slots and register types combined.
  It rejects unsupported conventions, arena use and service requirements.
* A recognized source construct may still lower to an unsupported BIR
  operation. An invalid contract origin, unavailable helper, incomplete
  path, missing admission witness where required, or refused proof leaves
  the request `UNKNOWN`.
* A full certificate must fit the [kernel limits](../DESIGN.md#graphs-imports-and-residuals).
  Local successes and cached reports cannot waive these limits. A failed
  attempt alone establishes neither incorrectness nor an empty input domain.
