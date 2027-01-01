# Which Blood programs can I verify with Bloath 0.9.0?

Start with the row closest to your function. Each row describes a combination
exercised by the linked verifier on Blood 0.0.29 (BIR v33, `oath-bir-v4`).
Combining features from different rows may produce a different control-flow
graph. Write a contract directly on the function, or use an [oath](OATHS.md)
to pin the specification outside the implementation.

| How to state the promise | Inputs and result | Where to start |
|---|---|---|
| Inline `requires` / `ensures` | Scalar `Report` entry, at most 64 input bits in total | [Contract attachments](PROOFS.md#attaching-a-proof-to-a-blood-function) |
| Direct Blood reference oath | One word input, inclusive interval, word or `bool` result, matching candidate interface | [Pin a Blood function](OATHS.md#direct-blood-reference-oaths) |
| Scalar oath | Integer words, including nonnegative `i64`; same `Report` limit | [Domain, reference and admission](OATHS.md#review-the-oath) |
| Slice oath | `Library` entry with at least one borrowed view; `[u32]`, `[u32; N]`, `u32` and `u64` parameters; word result | [Bounds, exactness and admission](SLICES.md#separate-safety-from-sortedness) |
| Safety of a read-only function | Same view types, every represented argument, any normal result | [Search with unrestricted lengths](SLICES.md#prove-safety-for-every-represented-length) |
| Local safety | Individual arithmetic and index checks in the linked program, including mixed code with I/O, calls, structures and enums | [Inspect local checks](#inspect-local-checks) |
| Final binary | Linux x86-64 cdylibs and Wasm32 modules within the [supported profiles](#binary-checkers) | [Require a checked translation](OPTIMIZATION.md#require-a-checked-translation) |

### Binary checkers

The default pure-Blood `bloath-e2ev` validates supported Blood 0.0.29
LLVM cdylibs, including the blame dispatcher for trapping contracts, and
Wasm modules. Choose the check that matches the inputs you have:

- **Direct validation** (`bloath-e2ev x86_64 SYMBOL SUBJECT.bir ARTIFACT`
  or `wasm32`) compares the artifact with the supplied BIR. Both targets
  cover the five ecosystem examples (`varint_len`, `ilog`, `value_size`,
  `frame_samples`, `slots_of`), `prime_count_efficient`, `tiles.frame`,
  `is_gif`, `exit_code` and `packed_nibble`. This is the mode that checks
  the native trapping dispatcher.
- **Ground replay** (`--native-ground` or `--wasm-ground`, used by
  `--require-translation`) checks a source pin and delivery for a
  single-argument unsigned word `compose` entry on `toolchain: "0.0.29"`.
  The LLVM route covers single-block 32-bit safety entries such as
  `xorshift_next` on x86-64 and `run_start` on Wasm32. The structural
  route covers `varint_len`, `ilog` and `frame_samples`.

The optional `bloath-lean` archive provides `oath-replay`, including
multi-argument word entries (`scalar`, `control`, `numeric` and Wasm
`aggregate`). For Blood 0.0.29, `oath-replay --native-ground` covers
supported infallible LLVM cdylibs and the structural fallback. Proofs for
the new thread-local storage layout and split trap dispatcher are pending.
An explicit `OATH_REPLAY` selects that checker even if it declines a target.

### Where verification stops

`PROVED` describes the selected source obligation. A local safety result
can establish an index bound without specifying the returned element.
`equiv` supports the documented scalar and immutable comparisons. General
algebraic data types (ADTs) and `mut` parameters in `equiv`, `fails`
as a separate outcome, private-field invariants, contracted `std`
collections, generic proofs, closures and effects are unsupported.
Inspecting a field, tracking a `Vec` length or selecting a concrete
wrapper does not establish those properties.

The [binary checks](PROGRESS.md#final-binary-replay) cover a smaller set
of programs than the BIR checks. Both public target modes take word
arguments. A slice proof, a multi-package build, or an arbitrary library
with several exports cannot be passed through these modes as one entry.
LLVM validation does not cover grouped-turn or tail SIMD loops. A refused
LLVM translation can use the structural route if that route independently
accepts the same inputs. A failure of both routes leaves translation
`UNKNOWN`. See [caller and runtime requirements](PROGRESS.md#what-you-trust).

## Discover functions with `@oath`

`bloath prove PATH` selects functions marked `@oath` or pinned in
`oath.lock` in a file, package or workspace. With no path it starts in
the current directory. If neither selects a function, `prove` reports
`UNKNOWN`. Give a function name for read-only inspection of one entry.
In batch mode, `--json` returns an array, even for one function.
With `--oath REF.blood`, `--explain-opt` or `--opt`, omitting the
function name selects exactly one marked or pinned candidate and returns one
report. An absent or ambiguous selection gives `UNKNOWN`. `replay`
takes an explicit name.

Plain `prove`, `check`, `goals` and `pin` leave the program unchanged.
Only `pin` updates `oath.lock`. A later [build](OPTIMIZATION.md#which-functions-can-the-build-change)
checks the current code and proofs again before removing any checks.
Only the selected functions and the helpers they call, directly or
indirectly, are eligible for those changes.

For a workspace member directory, `prove`, `goals`, `refute`, `pin` and `check`
load the enclosing `workspace.blood`, its `package.lock` and its `oath.lock`.
`prove pkg_a` discovers marked and pinned functions under `pkg_a/` and
links any sibling helpers they call. A function named on the command
line must also belong to the selected member. Run `prove .` at the
workspace root to select all members. A file selects just that file.
An exact function name takes precedence. You can omit the
namespace for a unique function or method: `Meter.twice` can select
`app.Meter.twice`. If two namespaces match, give the full name.

Bloath reads the workspace to discover declarations and detect edits.
It resolves each selected function's package, namespace and name before
asking Blood to link that function with the helpers it calls. The compiler
gets the selected definitions as roots (`Qv2Roots.Defs`) and links only
their call graph (`FunctionCone`). Discovery and dependency resolution
still need a readable workspace. An unrelated sibling does not acquire
proof obligations. Changing any source file or the set of selected
functions prevents reuse of the
previous compiler query results, even if the linked code stays the same.

You can select a private function directly, even in a file without a
`main`. For example, save this as `bits.blood` and run `bloath prove
bits.blood low` or `bloath check bits.blood`:

```blood
@oath priv fn low(x: u64) -> bool { x & 1 == 1 }
```

Verification preserves the function's visibility. A build still needs a
valid program entry or library export. Put `@oath` on a concrete function.
For a generic helper, mark a wrapper that fixes its type arguments.
`prove`, `check` and `goals` report `UNKNOWN` for a marked generic.
`build` also refuses a marked generic in the selected package, even when
the program never calls it.

Place the marker on a top-level `fn`, including a `Type.method` defined
at the top level. `prove`, `check`, `goals` and `build` reject markers
on other declarations and on members of an `impl`, `trait`, `layer`,
`service` or `extern service`. The diagnostic names the declaration
or the member and its container.

Bloath's [embedded compiler](../integration/blood-0.0.29.patch)
recognizes `@oath`. For a package you also build with stock Blood, leave
the function unmarked and give its qualified name after the path.

The marker requests verification of the **current** code and contracts.
To keep a promise fixed through rewrites, run `bloath pin PATH FUNCTION`
on the reviewed version. Protect the resulting [`oath.lock`](OATHS.md#direct-blood-reference-oaths).
The [prime example](OPTIMIZATION.md) shows how to rename the implementation,
prove agreement and build a native or WebAssembly export.

```sh
bloath prove examples/midpoint.blood --json
bloath prove examples/primes/reference.blood --budget 0
bloath prove lean/Checks/direct/paint.blood --budget 0
bloath prove lean/Checks/direct/extent.blood --budget 0
```

Unsigned scalar entries use the contract checker. Simple ones can use
automatic proof search. A marked unary entry with an `i64` input or
result uses the direct comparison with itself, which requires a normal
return throughout its interval. A read-only view without an external
oath needs a proof of normal termination on all represented inputs.
For these totality proofs, provide a proof attachment or a checked
certificate. The local safety checker can independently establish
individual bounds without proving termination.

For `probe.flag` in `bits.blood`, [discovery](../oath/selection.blood)
looks beside the defining source for `probe.flag.proof`, `flag.proof`,
then `bits.proof`. The first existing file wins. An invalid attachment
gives `UNKNOWN`. With one target `--proof FILE.proof` overrides discovery
and skips evidence cache reads. When a sibling proof applies, the verifier
binds it and its imports before consulting the evidence cache. Changing
the proof cannot silently reuse the previous result. `--budget 0`
disables proof search and leaves all checking in place.

Bloath can reuse [compiler queries](../oath/query_db.blood) in an
isolated database under
`v1/bloath` in `BLOOD_CACHE_DIR` or Blood's default user cache.
Each invocation reads the current sources and dependencies into a private
checkout. Missing, damaged or unavailable cache entries fall back to fresh
compilation. The verifier still reconstructs or checks the pinned specification
and checks each proof or counterexample. `--cache` and the JSON `cached`
field refer only to the separate evidence cache.

The [mixed package test](../integration/reference_tests.blood) exercises
automatic proofs, loops, direct recursion, bitwise operations, local byte
arrays and read-only slices in one batch. Support depends on the linked
instructions and control flow, even for marked functions.

## What each command checks

| Command | Result |
|---|---|
| `guide [TOPIC]` | Read the [offline proof guide](PROOFS.md#offline-guide) in text or JSON. |
| `diagnose [PATH] [FUNCTION] --json` | Inspect a marked or pinned function's verification, pin eligibility and [proof obligations](#diagnosis-json-v1). |
| `pin [PATH] [FUNCTION]` | Record or update one reference in `oath.lock`. Check its interface, interval and admission witness. `--hash-only` leaves the lock alone. |
| `goals [PATH] [FUNCTION]` | Print a proof template or the local checks, open operations and remaining conditions. `--dump-obligations` on a named `prove` remains available. |
| `prove [PATH] [FUNCTION]` | Rebuild the obligations and check the proof. A successful local safety report has `mode: "safety"` and covers just the reported checks. |
| `build [ENTRY] --explain` | Select a package directory or entry, verify each pin and reachable `@oath` entry, follow calls recursively, report edits and retained checks, then publish the program. |
| `build [ENTRY] --compare NEW_DIR` | Publish the baseline and optimized binaries together. Both use the same target and compilation flags. |
| `build DIR --release --compare NEW_DIR --translation --lto off` | Capture the source and build inputs, edits and linked bytes for a closed release library. Translation stays `UNKNOWN`. |
| `build DIR -o NEW_DIR --require-translation TARGET PIN_DIR BUNDLE_DIR` | Require independent final-binary Replay. Use `wasm32` or `x86_64`, once per target. Publish only after every requested target validates. |
| `check [PATH]` | Check `oath.lock`, marked functions and matching oath manifests without emitting a program. A selected `.oath` uses its sibling `.blood` and `.proof`. Ordinary projects without obligations use Blood's checker. |
| `refute [PATH] [FUNCTION]` | Search for and confirm a violation. `prove [PATH] [FUNCTION] --counterexample` selects the same search. Write `FUNCTION.ocv` using the qualified name, or select `--out FILE.ocv`. `--replay FILE.ocv` rechecks a supplied point. |
| `replay PATH FUNCTION FILE` | Reconstruct the consumer's obligations from source and check the supplied Evidence, either a Certificate or a Counterexample. |

`PROVED` exits 0. An evaluator-confirmed `REFUTED` exits 1.
`UNKNOWN`, `CONDITIONAL` and invalid verification requests exit 2.
`goals` exits 0 when it prints a template.

`refute` tries values near branch conditions, arithmetic limits and sequence
bounds in the linked program. For an oath manifest it also tries to prove
the domain and any expected result at the proposed input. A Blood reference
still requires a proof of normal termination throughout its interval.
The evaluator must reproduce the violation. A failed entry precondition,
a proof gap or an exhausted search gives no counterexample. A failed
precondition in a helper identifies both the call and the failed clause.

After discovery, `refute` deterministically tries up to 32 smaller inputs and up to four
fresh confirmations. It reduces word magnitudes, shortens slices and
reduces elements while preserving fixed array lengths. Each accepted
change must reproduce the same trap and sites or another disagreement
under the same specification. The result need not be globally minimal.
Explicit inputs and attached point proofs keep their coordinates.
`replay` and `refute --replay` accept `--budget 0` with a `.ocv` file:
they skip discovery and still check the Counterexample and run `blood.eval`.

On `prove` and `replay` of one marked or pinned function,
`--require-translation` adds the same independent target checks without
installing files. Inspect `translation.status` and each target in `--json`.
An unvalidated required translation exits 2, even if the source proof
succeeded. With `prove` and `replay`, `--opt 0.BLOCK.PC` is repeatable
for one batch. `build --opt 3` instead selects the compiler optimization level.

`build` requires a complete proof for each reachable `@oath` function
and each function pinned in `oath.lock`. A missing pin target stops the
build. Only these entries and the helpers they call, directly or indirectly,
qualify for proof-directed optimization. Bloath leaves all other
functions to stock Blood, with no safety analysis, `--explain` lines or
changes to BIR or LLVM IR. With no entries, `--explain` reports
`0 verified, 0 optimized in LLVM IR`. The flag changes only the report.

From `release-examples/`, `bloath build prime --release -o prime.so`
selects a shared library because the package declares FFI symbols without
an `entry`. Explicit `--cdylib` and `--emit` options take precedence.
Use `--target wasm32-unknown-unknown` for WebAssembly. Replace `-o prime.so`
with `--compare dist-native` for a [matched pair](OPTIMIZATION.md#compare-the-whole-build).

If a function has both a pin and an oath manifest, `check` requires
both proofs. The [tile example](../release-examples/border/) uses
`tiles.frame.proof` for agreement with the pinned Blood reference
and `frame.proof` for the mathematical oath in `frame.oath`.

## Diagnosis JSON v1

```sh
bloath diagnose release-examples/ecosystem/varint_len --json
bloath diagnose release-examples/ecosystem/ilog ilog --json
```

`diagnose` defaults to the current directory. It selects only `@oath`
functions and entries in `oath.lock`, even when you name a function.
For a single target, `--proof FILE.proof` overrides the sibling proof.
The command uses temporary compiler storage and removes it on exit.
It leaves the checkout, lock, proof files and persistent caches alone.
It always prints JSON. Exit 0 means every selected verdict is `PROVED`;
1 means at least one `REFUTED`; 2 takes precedence for an invalid request,
`UNKNOWN` or `CONDITIONAL`.

The top level has `version: 1`, a `targets` array and a nullable `error`
for a request that could not be processed. For each target:

* `target`, `marked`, `pinned` and `at` identify the selection. Read
  `verdict` together with `mode`, `subject` and, for comparisons, `oath_hash`.
  A `safety` verdict covers the local checks only.
* `pin` reports whether the current source passes admission with the
  default witness. It can be `null` if compilation failed. Inspect
  `pin.blocker.kind` independently of the verification `blocker`.
  For instance, a `PROVED` local check can still have a `parameter`
  blocker with `parameter: 1` and `spelling: "s: App"`. Other pin
  failures include `result`, `arity`, `failure`, `callee`, `operation`,
  `link` and `admission`. `reason` gives the consumer's explanation.
* `outcome` and `outcome_basis` distinguish a proof of normal return on
  the admitted domain, a declared `failure` alternative, and an observed
  `trap` or `normal` return in a `counterexample`. A normal return can
  disagree with the reference. A declaration alone supplies no witness.
  `unknown` makes no claim about the outcome.
* Each element of `goals` has an `id` starting with `file:line:column#`,
  an `at` location and an `obligation`. The suffix distinguishes roles
  and operations at the same location. `kind` distinguishes `proof`,
  `bounds`, `arithmetic` and unmodeled `operation` sites. Proof goals
  describe the reconstructed request, even after a successful proof.
  Where an attachment is available, paste `skeleton` into a `.proof`
  file and replace every `?`. An empty string offers no attachment.
* `diagnostic` gives the proof checker's diagnostic. A path such as
  `oath.lock#proof/reference.proof` names a proof stored in the lock.
  For a goal mismatch, `difference` follows the first visible difference
  between the bounded expected and inferred terms. Its `path` starts at `goal`;
  indices in `.arg[i]` start at zero. Each excerpt uses at most 160 UTF-8
  bytes. `truncated` flags hidden text or a traversal limit.

The JSON is an authoring aid. A pin admission witness covers one input.
`prove`, `check` and `build` reconstruct the obligations and check the
proof independently. None accepts this report as Evidence.

## Replay a counterexample in Lean

Use `refute --emit-bir --out failure.ocv` to save `failure.bir` alongside
the counterexample. Select the linked image, entry, platform, binding and
point independently. For a scalar contract (OCV1), for example:

```sh
oath-replay --ocv failure.ocv failure.bir \
  --entry oath_input:demo.double --platform x86_64-unknown-linux-gnu \
  --binding "$subject" --point '[4611686018427387904]' --contract
```

`--point` takes a JSON array in parameter order. Use unsigned bit patterns
for scalar contract inputs and nested arrays for sequences. Use the
`subject` from a trusted source check for OCV1 and `implementation` for
OCV2 and OCV3. Replace `--contract` with the applicable policy:

* Bare immutable entry (OCV3): `--total`.
* Scalar or immutable oath manifest (OCV2 or OCV3):
  `--oath FILE.oath --expect-oath HASH --spec-module N`, where `N` is
  the zero-based graph segment containing the public definitions.
  Add `--leaf PKG:NAME` for a linked helper in either immutable policy.
* Blood reference (OCV2): `--reference failure.ref.bir --reference-entry PKG:NAME
  --reference-binding HASH --expect-oath HASH --domain L:H --witness N`.
  The first hash is `reference.implementation`. The admission witness
  and the counterexample point can differ.

Lean checks the record and any proof graph, then runs the linked BIR at
the selected point. `CHECKED BIR counterexample` confirms that failure
on the supplied image. Use `bloath replay` to recheck the link to
current sources and reproduce the observation in Blood.

## Inspect local checks

`goals` and `prove` can use the actual program link when a signature
cannot serve as a standalone scalar entry. The checker selects the
function by its definition and file, including private helpers reachable
from the package entry. Use `--safety` to request just this analysis.
These commands inspect the source in place:

```sh
bloath goals kernel/core/check.blood oath_kernel.check_frame
bloath prove kernel/core/graph.blood oath_kernel.check_graph --json
```

Both exit 2. `load` reports `CONDITIONAL`: six arithmetic checks across
three blocks need bounds on every visit. `synth` reports `UNKNOWN`.
Its eight open goals consist of seven checks in `remaining`, including
the index in `k.globals[slot.to_u64()].ty`, and one bound in `stock_only`
that Blood inferred for `k.context[k.context.len() - skip]`. This is
read-only inspection. The guarded blocks stay checked.

In a multi-package program, a diagnostic can come directly from Blood's
checked unit when the function contains unmodeled operations and has no
candidate proof. For a function that needs a service provider, Bloath
can also inspect a unique specialization called directly by the package's
`main`. These diagnostics return `UNKNOWN` with no linked BIR digest.
Every positive result still requires a linked program and a proof check.

`safety.remaining` lists checks that still need proofs. A function can
have zero remaining checks and still be `UNKNOWN`. For example, two
calls without verified helpers appear once as `Call` in
`safety.unmodeled` and twice in `safety.open_sites`. Each site gives
the operation, its BIR coordinates and, when available, the file, line,
column and source expression. A checked index on an unsupported access
can appear in both `remaining` and `open_sites`. The text report shows
each `open` site as `definition.block.instruction`. JSON omits
`open_sites` when there are none. The [offline example](OFFLINE.md#inspect-a-borrowed-read-and-a-string-slice)
shows a proved index and an open string slice side by side.

For a call such as `tag(r.items[i])`, Blood can pass the element by
place. The call itself then carries the index check. `remaining` gives
the argument number, starting at one, and the call's source expression.
A bound already inferred by Blood appears in `stock_only` at the call
site. The call stays open in both cases.

For a checked slice such as `text[start..end]`, `remaining` gives
`start <= end <= length`. An empty slice at the end is valid. For a
string, both byte offsets must also fall on UTF-8 character boundaries.
Creating a string view of a byte buffer requires the selected bytes to
be valid UTF-8. These text checks stay visible even when Blood has
inferred the range. The slice and view operations stay open.

For a checked SIMD load or store, the whole vector must fit from the
given offset. For example, `std.simd.f32x4.load_slice(xs, i)` needs four
elements starting at `i`, while `std.simd.f32x4.load(bytes, i)` needs
16 bytes. `remaining` also distinguishes a lane index (strictly below
the lane count) from an `alignr` shift (at most the lane count).
These operations stay open and their checks stay in the executable.

A pure function with no contract clauses can have a complete safety
proof even when it contains no checks to remove. For example,
`fn mask(x: u64, y: u64) -> u64 { x ^ y }` exceeds the scalar input limit.
The local checker verifies every instruction and terminator and checks
the flow proof against the linked function. The report shows
`safety.guard_free: true`. Exclusive `mut` scalar and ordinary record
parameters are allowed when every operation is modeled. A guard-free proof
gives no termination guarantee and authorizes no edits.

An [exhaustive match](../oath/safety_match.blood) on a single read-only
enum parameter can also qualify. The function must start by matching
the parameter, with one distinct arm per variant. Blood can borrow the
value through a temporary or copy a fieldless `@derive(Copy)` enum
through a local. Both reads must use the same form. The rule requires
the default representation and excludes recursive and `linear` enums.
The checker verifies that every valid tag selects an arm and that no
other path reaches the compiler's fallback trap. For a borrowed value,
only the first instruction of an arm can use that tag to read a field
of the active variant. The fallback stays in the executable. Calls,
extra branches, explicit assertions and unmodeled operations in an arm
keep this proof open.

A [direct call](../oath/safety_calls.blood) preserves the caller's bounds
only after each read-only helper has a separate safety proof for all its
typed inputs. The result can be any value of its type. Missing or indirect
targets, recursion, preconditions, traps, budgets, `fails`, service calls
and mutable or moved arguments keep the call open. A whole `DropSlot` on
a local or temporary with trap-free cleanup discards facts about that slot.
Projected drops and cleanup through a loan stay open.

Local safety treats wrapping shifts (`@overflow(wrap)`),
Boolean `!` and bitwise `~` as trap-free. It uses the full result range
of each type. A checked shift still needs a bound on the shift count.
Mutable slice and array parameters remain unsupported.

Scalar proofs can use baked constants such as `std.u64.MAX`. For example,
`if w == 64 { std.u64.MAX } else { (1u64 << w) - 1 }` needs `requires w <= 64`.
The entry check stays in the executable. A failed requirement at a call
site still counts against its caller.

Local safety preserves unrelated facts across aggregate construction,
field reads, string literals, lengths and equality. A field write drops
facts about its whole slot. Baked data that can require a recursive copy
and writes that may narrow a compact C handle stay open.

Converting a signed or unsigned integer to `f32` or `f64` preserves
unrelated bounds. The result can round: `16777217u64.to_f32()` can lose
the low bit. The checker derives no numeric facts from the conversion,
floating-point literals, negation, addition, subtraction, multiplication
or comparisons. It also accepts widening `f32` to `f64`, division and
the scalar operations `sqrt`, `abs`, `floor`, `ceil` and `trunc` in
either format. The result may be infinite or NaN. Floating-point
remainder and narrowing stay open.

`to_bits` and `from_bits` can pass any encoding between `f32` and `u32`
or between `f64` and `u64`, including signed zeros and NaNs. The checker
gives `x.to_bits()` the full unsigned range. Using those bits as an
index still requires a bound on that index.

For SIMD values with 1 to 64 lanes of `f32` or `f64`, the checker accepts
`splat`, lane-wise `+`, `-`, `*`, `/`, comparisons, `select` and `reduce_add`.
A comparison produces a Boolean mask with one entry per lane. `select`
requires a mask of the same length as both vectors. The proof assumes
no particular lane values or reduction order. For example, in
`std.simd.f32x8.load_slice(xs, i).reduce_add()`, the load still needs
eight elements starting at `i`.

For `xs: [f32]`, `if i < xs.len() { xs[i].to_f64() / d } else { 0.0 }`
needs an index proof. The checker can verify a copied element of an
`[f32]` or `[f64]` slice using its current length. A different slice's
length gives no bound on `xs[i]`.

In a loop such as `while i < xs.len { n = xs[i]; i += 1 }`, the
[checker](../oath/safety_conditions.blood) relates the length register
to the slice and transports the strict inequality along the true edge.
It checks the entry, every transfer and every incoming edge, including
backedges. Blood already infers this simple bound. An independent proof
is reported as `inferred` and counts as zero additional edits.
`stock_only` lists element accesses whose bounds Blood inferred but
Bloath could not independently prove. For example, an inferred read
of a `Vec<f32>` element appears in `stock_only` and in `open_sites` at
the same coordinates. Its element type remains unsupported.
Changing `<` to `<=` permits `i == xs.len` and leaves the access open.

For `s: str`, `if i < s.len() { s.byte(i) } else { 0 }` checks the current
byte length. Replacing or mutating the string invalidates the old bound.
`s.byte(s.len())` stays open. `StrSlice` also checks UTF-8 boundaries:
`"é"[0..1]` splits a character even though both offsets are in range.
The local checker leaves `StrSlice` unmodeled.

For `v: Vec<u8>`, `if i < v.len() { v[i] } else { 0 }` uses the current
buffer length. Element writes preserve it. An open call, replacement,
taking the slot or changing the length invalidates that bound.
`v[v.len()]` stays open. For a [checked read or write](../integration/project_tests.blood)
with a complete bounds proof, `build` can change the bounds mode to `Proved`.
`--explain` distinguishes these edits from checks Blood already inferred.

For `v: Vec<str>`, the checker can independently prove the index in
`if i < v.len() { v[i] == "first" } else { false }`. It can also check
the implicit index in `for item in rows` when the elements are strings
or ordinary records with only string, Boolean or scalar fields. This
[rule](../oath/safety_borrow.blood) covers a borrow with a bound already
inferred by Blood. A successful proof appears in `inferred` and makes
no edits. The element's contents remain unknown, so `item.n + 1` still
needs an overflow proof. Copying an owned element can allocate and
stays open.

For a vector in an ordinary struct, such as `track.weights`, the
checker follows the declared fields down to the buffer. It treats
`track.weights.len()` as an arbitrary `u64`. This read preserves bounds
on other values, but cannot justify indexing a sibling vector.

An early return such as `if b.len() != 8 { return 0 }` establishes
length eight on the other branch. The checker can prove `b[0]` through
`b[7]` there; `b[8]` stays open. It also follows `==`, `>=`, `>` and
`<` comparisons while the length still belongs to the same slice.
An unsupported operation on a separate error path can leave the
function `UNKNOWN` even when all eight reads have proofs.

For `fn plus(x: u8, y: u8) -> u8 { x + y }`, try
`bloath goals . plus --assume 0:0:100 --assume 1:0:155 --json`.
Parameters are zero-based and bounds are inclusive. `safety.support`
records the input restrictions; `safety.conditional` names dependent
sites. Repeated bounds must share an admission witness. Contradictory
or unapproved restrictions are refused. `build` accepts no `--assume`.

The [installed tests](../integration/workflow_tests.blood) exercise an
unmarked helper two calls below a marked entry. The builder removes one
independently proved check and keeps another. `build --explain` labels
the partial edit `SAFETY` and excludes the helper from the verified count.
An unsupported helper can retain all its checks. The entry still needs
its own proof.

You can explicitly inspect an unrelated function by name. For example,
`goals . mix.run` proves three checks in a loop but leaves an index from
an opaque call open. Marking `mix.run` requires a complete proof. Automatic
safety must cover every check and leave no unmodeled operations. Here
`build` reports `UNKNOWN`, exits 2 and preserves any previous binary.

## Combinations with checked proofs

The examples below obtain `PROVED` with the indicated proofs. **Automatic**
means the built-in producer supplied the proof. **Attached** means you supply
the proof terms, including any loop invariant or decrease argument. **Reuse**
means an existing certificate supplies part of the proof. Every route
reconstructs the obligations and checks the terms from the fixed signature.

| Mode | Combination exercised | Proof and fixture |
|---|---|---|
| Contract | Byte or `u32` pair, precondition, subtraction, division by two, widened postcondition | Automatic: [`midpoint`, `midpoint_u32`](../examples/midpoint.blood), [both widths](../oath/bridge_tests.blood) |
| Contract | `bool` branch with `u8` and `u32` alternatives extended to `u64`; full `u64` identity | Automatic: [width and extension tests](../oath/guards_tests.blood) |
| Contract | Boolean result or `()` result with an `ensures` binder | Automatic: [result tests](../oath/contract_tests.blood) |
| Contract | Nested direct scalar calls with a branch in the innermost function | Automatic: [`helper` and `choose`](../oath/guards_tests.blood) |
| Contract | Two bytes, compound domain and checked subtractions | Attached: [`remaining`](../examples/remaining.blood), [proof](../examples/remaining.proof) |
| Contract | One `while`, byte state, exit postcondition and exclusion of zero | Attached: [`countdown`](../examples/countdown.blood), [proof](../examples/countdown.proof) |
| Contract | Eight Boolean inputs, immutable local array, bounded first-true scan | Automatic: [`first`](../examples/first.blood), [scan tests](../oath/scan_tests.blood). This is a dedicated scan pattern. |
| Contract | Direct recursion on one byte, with a precondition on each activation | Attached: [`recede`](../examples/recede.blood), [proof](../examples/recede.proof) |
| Scalar oath | Nonnegative `i64`, one addition or one `while` with two live scalar cells | Attached: [`double`](../examples/oaths/double.proof), [`repeated`](../examples/oaths/repeated.proof); [compare them](OATHS.md#check-a-substitution) |
| Scalar oath | Two sibling recursive calls, first result live across the second, scalar return | Attached: [`bisect`](../examples/oaths/bisect.blood), [proof](../examples/oaths/bisect.proof) |
| Scalar oath | One recursive helper returning `(i64, i64)`, projection, `/ 2`, `% 2`, direct scalar helper, scalar entry result | Attached: [`split`](../examples/oaths/split.blood), [proof](../examples/oaths/split.proof); [comparison with `bisect`](../oath/recursion_replay_tests.blood) |
| Scalar oath | Set bit 1 and read bit 0 on every nonnegative `i64` | Attached: [`flag`](../lean/Checks/words/flag.blood), [proof and commands](OATHS.md#prove-a-bit-test) |
| Scalar oath | Unsigned shift and mask loop, truncation, branch and bitwise OR | Attached: [`turn`](../lean/Checks/words/turn.blood), [proof for the singleton domain `{1}`](../lean/Checks/words/turn.proof) |
| Scalar oath | Nested `while`, short-circuit test and `%` with a changing positive divisor | Attached: [trial division](../examples/primes/trial.blood), [proof](../examples/primes/trial.proof), `0..10,000,000` |
| Scalar oath | Local `[u8; 2]`, nested writes and a read after both loops | Attached: [`nest`](../lean/Checks/owned/nest.blood), [proof](../lean/Checks/owned/nest.proof), [cold and cached Replay](../oath/owned_fault_tests.blood) |
| Scalar oath | Local `[u8; 1000001]`, nested marking loop, skipped rows, then a separate counting loop | Attached: [byte sieve](../examples/primes/sieve.blood), [proof](../examples/primes/sieve.proof), `0..1,000,000` |
| Scalar oath | Local `[u8; 625000]`, nested loops, `u8` masks, read, modify and write one bit | Attached: [packed sieve](../examples/primes/packed.blood), [proof](../examples/primes/packed.proof), `0..10,000,000` |
| Slices | `[u32; 2]`, `[u32]`, `u64` index and `u32` fallback; guarded reads and truncation | Attached: [`pick`](../lean/Checks/views/mixed.blood), [proof](../lean/Checks/views/mixed.proof) |
| Slices | Two slices, one loop, separate read guards and an early return | Attached: [`first_diff`](../examples/first_diff.blood), [proof](../examples/slices/first_diff_short.proof) |
| Slices | One slice, one key, one loop with two counters and a conditional increment | Attached: [`count_lt`](../examples/slices/count_lt.blood), [proof](../examples/slices/count_lt_short.proof) |
| Slices | One slice, key, one interval loop and a direct `u32` midpoint call | Reuse: [`binary_search` and `upper_bound`](../examples/binary_search.blood), [caller and scalar proof](SLICES.md#reuse-a-scalar-proof), [helper substitution](SLICES.md#substitute-a-helper) |

For **verified substitution**, both sides need the same pinned oath. Scalar
examples compare a loop to a straight-line function and two different
recursive strategies. The slice examples compare the same caller with
different verified midpoint helpers. They require a separate equality
proof even on unsorted inputs, where the insertion position is unspecified.
The [full-domain comparison](PRIMES.md#check-the-full-domain-substitution)
checks trial division against the packed sieve. The byte sieve has a
smaller domain and a different oath hash.

[Owned byte arrays](BRIDGE.md#owned-byte-arrays) stay inside one `Report`
frame. Initialize with `[value; N]` (`value: u8`, `N ≤ 1,048,576`), index
with a `u64` and return a scalar. Every load and store needs an in-range
index, including accesses the compiler marked `Proved`. The separate
`Library` profile still permits one loop and read-only views.

## Boundaries and negative controls

| Combination or change | What happens | Fixture |
|---|---|---|
| Byte midpoint adds before dividing | `REFUTED` at `(2,254)` by checked overflow | [`naive`](../examples/midpoint.blood), [replay](../integration/cli_tests.blood) |
| Signed literal below zero or signed wrapping arithmetic | Translation refused | [Signed profile](../oath/signed_tests.blood) |
| Convert a `u64` with bit 63 set to `i64` | The value leaves the nonnegative profile. The conversion cannot establish a runtime trap. | [Sign-bit guard](../oath/signed_tests.blood#L78-L82) |
| Side entry, duplicate latch for a header, stale temporary or missing live slot | Translation refused | [Loop cuts](../oath/loop_tests.blood) |
| Variable divisor for `/` under a scalar oath, or literal zero divisor for `%` | Translation refused. For variable `%`, zero traps under `Checked` and leaves a gap under `NonZero`. | [Remainder](../oath/loop_tests.blood), [scalar interface](../oath/recursion_tests.blood) |
| Signed or wrapping shift, bitwise XOR, malformed width change in a scalar oath | Scalar translation refused | [Word boundaries](../oath/word_tests.blood) |
| Shift a byte by eight places | Checked shift: `REFUTED` at 8. An invalid inferred count leaves a proof gap. | [Count](../lean/Checks/words/count.blood), [Replay](../oath/word_fault_tests.blood) |
| Wrong narrowing width, shift, mask or neighboring bit; omitted store bound | Standalone Check accepts the altered mathematics; Replay rejects the binding | [Eight controls](../oath/word_fault_tests.blood), [Lean refusals](../lean/Refusal.lean) |
| Write bit `m % 8` instead of `(m / 2) % 8` | `REFUTED` at `9`: expected `4`, observed `5` | [Wrong mask](PRIMES.md#the-wrong-mask) |
| Whole-array copy, `[u16; N]`, list initializer, mismatched repeat length or `Vec.filled` | Translation or linking refused | [Owned slots and bounds](../oath/bytes_tests.blood) |
| Omit a divisor, load or store guard, write to the wrong index, read stale state or reset the array on inner exit | Standalone Check succeeds; Replay rejects the binding | [Six controls](../oath/owned_fault_tests.blood), [Lean refusals](../lean/Refusal.lean) |
| Mark with `j += p + 1` | `REFUTED` at `6`: expected `3`, observed `4` | [Stride bug](../examples/primes/stride.blood), [replay and mutations](../integration/prime_tests.blood) |
| Mutual recursion, two recursive bodies, two recursive arguments or recursion mixed with a loop | Translation refused | [Recursive cuts](../oath/recursion_tests.blood) |
| Recursive triple or `(u8,u8)` result | Translation refused. The tested pair is internal to the signed profile. | [Tuple controls](../oath/recursion_tests.blood) |
| View parameter changed to mutable, taken or written; mismatched call argument or linked helper frame | Translation or binding refused | [Immutable closure tests](../oath/view_tests.blood) |
| Read without a length guard; helper with an unmet precondition | `REFUTED` at the read or call site. A false inferred `IndexMax` instead leaves a proof gap. | [Slice cases](../integration/slice_tests.blood), [bound order](../oath/view_tests.blood) |
| One-sided difference test; count `≤ key` instead of `< key` | `REFUTED` with checked expected value `1` and observed value `2` or `3`, respectively | [Difference](../integration/slice_tests.blood), [count](../integration/authoring_tests.blood) |
| Missing `swap` on the left of a slice substitution | An individual proof can succeed; substitution is refused | [Attachment and swap controls](../integration/slice_tests.blood) |

Some fixtures test **translation and concrete execution only**. For
example, the [loop tests](../oath/loop_tests.blood) exercise a call before
a loop, a short-circuit condition and an early exit. Those runs establish
no general proof for arbitrary calls inside loops. The [word tests](../oath/word_tests.blood)
also exercise [narrowing and bitwise operations](BRIDGE.md#fixed-width-words)
in written contracts. Translation alone leaves the proof to the author.

## Try your own function

1. Select the function by name and run `bloath goals PATH FUNCTION`.
   A pinned Blood reference is discovered automatically. For a mathematical
   oath, review the oath manifest and use `bloath check FILE.oath`.
2. Provide the required [roles](PROOFS.md#short-attachments) and run `prove`
   with `--proof FILE.proof --budget 0 --costs`. A slice caller may also
   need `--callee-proof`. Keep the `.ocs`/`.ocp` or `.ogs`/`.ogp` pair together.
3. Use **linked** `replay` to check the binding to the program. Unsupported
   translation, an incomplete proof and a resource refusal all give
   `UNKNOWN`. Only a confirmed violation gives `REFUTED`.

See the [BIR bridge](BRIDGE.md) for precise restrictions and the
[verification report](PROGRESS.md#proved-in-lean) for independent Lean
coverage. Ordinary source Replay relies on faithful lowering. Only a
separate final-binary check connects the supported source and machine
semantics. The Blood implementation and actual runtime resources remain
[trusted](PROGRESS.md#what-you-trust).
