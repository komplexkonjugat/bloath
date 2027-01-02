---
name: bloath
description: Use Bloath to check Blood functions marked with @oath or pinned in oath.lock, prove rewrites, edit declarative .proof files, diagnose open goals, and replay certificates or counterexamples.
---

# Bloath

## Start with the claim

Work from the Blood package root. Read the selected function, its contract,
`oath.lock` if present, and its sibling `.proof` before editing. Record the
qualified function name, input domain and expected result or exit behavior.

- **Existing oath:** preserve the pinned reference and oath hash. Edit the
  implementation or proof. Never refresh a pin to make a mismatch disappear.
- **New rewrite:** use `bloath pin` on the approved reference **before**
  replacing it. Review the function, signature, domain and baseline captured
  in `oath.lock`. Keep the lock with the rewrite.
- **New source check:** put `@oath` immediately above the selected Blood
  function or its attributes. Keep the source valid under stock Blood 0.0.30.
  Leave unrelated functions alone. Only marked or pinned roots and their
  transitive callees are in scope for verification and optimization.

```sh
bloath guide
bloath check --json
```

Confirm the target appears. An ordinary Blood check alone gives no proof.

## Check, prove, replay, build

Try this in [frame_samples](../../release-examples/ecosystem/frame_samples/).
The original packet decoder is already pinned. The implementation uses two
packed lookups. Its oath covers normal return and agreement on all 256 bytes.

```sh
bloath diagnose . example.frame_samples --json
bloath prove . --budget 0
bloath check . --json
bloath prove . example.frame_samples --out frame.okc --json
bloath replay --budget 0 . example.frame_samples frame.okc --json
bloath build
```

Before building, inspect each target's `name`, `mode`, `pinned`, `oath_hash`
and `verdict` in `targets[]`. Stop on an open target. Time rewrites separately.

- **Check** reconstructs the claim from the consumer's inputs and checks the
  proof. **Replay** checks supplied material against the consumer's claim.
  Keep the source, target, reference and mode consistent across both.
- `bloath prove PATH [FUNCTION] --out FILE.okp` writes a certificate. Use
  `FILE.okc` for the other format. Repeat any `--proof FILE.proof` on Replay.
- `--budget 0` disables automatic discovery. Explicit proof steps still run.
  Even a cache hit requires a fresh kernel check against the fixed signature.
  A proof, a cache entry or a certificate cannot supply its own authority.

For **safety alone**, repeat `--safety` as in the guide's `reverse.blood` example:

```sh
bloath prove reverse.blood modular.bit_reverse --safety --out reverse.okp
bloath replay reverse.blood modular.bit_reverse reverse.okp --safety --budget 0
```

Keep `--safety` separate from `.proof` input, `--proof`, `--reference`,
`--mode` and `--goal`. A safety result alone cannot establish equivalence.

To inspect linked BIR v33, use `bloath emit [PATH] FUNCTION --out FILE.bir`.
The path defaults to `.`. Select one unambiguous function. Export also works
without a marker or proof and gives no verification verdict.

```sh
bloath emit . example.frame_samples --out frame.bir --json
```

## Fill one goal at a time

In the decoder package, inspect the scaffold on stdout. For a new attachment,
save it as a sibling `.proof` with the source stem. Preserve existing work.

```sh
bloath scaffold . example.frame_samples
bloath goals frame_samples.proof --json
```

Set the shell variable `ID` to the current `targets[].goals[].id` of the
authored step. Use the `finish` goal for this `exits` example.

```sh
bloath search frame_samples.proof --goal "$ID" --limit 5 --json
bloath try frame_samples.proof --goal "$ID" --by exits --json
bloath explain frame_samples.proof --goal "$ID" --json
```

1. Read `at`, `vars`, `given` and `need`. Follow `blocked` to the first open
   prerequisite. Use `deps` to see which earlier facts the step uses.
2. Read `matches` by `rank`. Exact matches precede `near_miss` candidates.
   For a near miss, prove the one `unmet` premise. Check `requires_import`
   and `cost_preview` before adding a module from `math/`.
3. Give `--by` exactly one reason, without the leading `by` or final `;`.
   Quote reasons containing spaces. `try` changes only an in-memory copy.
   `explain` reads the saved proof. Persist the successful edit yourself.
4. Refresh goal IDs after edits. Compare `obligation_key` to see whether
   the claim changed. Apply a suggested patch only to its matching `rev`.
5. Run a full Check. Focused success (`scope: "focus"`) has a null target
   verdict. Even one unused hole keeps the complete proof `UNKNOWN`.

```sh
bloath check frame_samples.proof --json
bloath check . --json
```

Use `--source PATH` for detached attachments. Check standalone lemmas directly.

## Write this, not that

Use headerless declarative `.proof` files. Start an attachment with optional
`prelude words_v1`, then any `import` lines, then `attach ROLE { ... }`.
Copy the roles and their order from `scaffold`. The consumer owns the claims.

| Write | Avoid |
| --- | --- |
| `attach entry { finish by ?result; }` | A version header, assignment or `fn(v, h) =>` |
| `finish by ?;` or `finish by ?name;` | `sorry`, `admit`, or guessed assumptions |
| `have fits: 64 <= math.pow2(6) by word;` | Unscoped arithmetic tactics |
| `finish by order.le_refl { slot: nil, a: x };` after `import order` | Positional lemma arguments |
| `calc` with a reason for each equality | Chains of `refl` for unequal expressions |

The complete [decoder proof](../../release-examples/ecosystem/frame_samples/frame_samples.proof)
uses the linked exits, including the arithmetic guards:

```text
attach entry { finish by exits; }
```

The [varint proof](../../release-examples/ecosystem/varint_len/varint_len.proof)
names a recurrence on the pinned reference and uses it to check the rewrite:

```text
attach entry {
    summarize ref.loop `while x >= 128u64` as length
        by shift_count { stride: 7, steps: 6, samples: 9 };
    finish by lanes using [length];
}
```

Copy the selector from the linked site. `ref` selects the reference and
`impl` the implementation. The counts must match the linked computation.
For `candidate.shape`, remove guessed counts and inspect the linked image.

For a site-specific claim, use `at` with a nested block. For example, when
the consumer exposes the `first.busy` projection in `utilization`:

```text
attach entry {
    summarize ref.expr `first.busy` within `utilization` as field by compute;
    at ref.expr `first.busy` { finish by exact using [field]; }
    rewrite field forward at ref.expr `first.busy`;
    finish by refl;
}
```

Use `within` to disambiguate a site. Choose `forward` or `backward` explicitly.
A rewrite can also target `lhs`, `rhs` or `goal`. Use `refl` when the two
sides already coincide. A stale or unmapped selector needs a fresh scaffold.

Put standalone lemmas in a separate file, without `prelude` or `attach`.
Name premises with `requires`, state the claim with `ensures`, and close
each branch. A terminal `split` replaces the enclosing `finish`.

```text
lemma active(b: bool) requires live: b; ensures b; { finish by live; }

lemma elapsed(x) ensures left(fork(x,nil)) == x; {
    calc same { from left(fork(x,nil)); == x by compute; }
    finish by same;
}

lemma busy_guard(active: bool) ensures active || !active; {
    split active {
        true => { finish by logic; }
        false => { finish by logic; }
    }
}
```

## Triage a result

Read the full target verdict before interpreting goal status or process exit.
Inspection commands can succeed with open goals.

| Verdict | Action |
| --- | --- |
| `PROVED` | Report the exact checked claim, target, domain and pin if present. |
| `REFUTED` | Preserve the consumer-replayed counterexample and reproduce it on the same target. |
| `UNKNOWN` | Report the first unresolved goal, unsupported construct or limit. Keep the claim open. |
| `CONDITIONAL` | List the outstanding assumptions and discharge them before claiming unconditional success. |

Read `blame_layer` and `fix` on the goal. Inside `result`, inspect `status`
and any `code`, `detail`, `diff` and `hints`.

| `blame_layer` | First repair |
| --- | --- |
| `script_error` | Fix syntax, roles, names, sorts or selectors at the reported span. |
| `tactic_incomplete` | Close blocked prerequisites, split a large step or supply a named lemma. |
| `frontend_lowering` | Check target selection, linked signatures and capture profile with `diagnose`. |
| `kernel_reject` | Discard the refused derivation. Recheck from source and retain a reproducible failure. |

Read `triage`, `comparison`, `witness` and `context` together:

- `false_optimization`: reproduce the differing reference and implementation
  behavior on the reported input. Fix the rewrite and preserve the pin.
- `false_step`: repair the local fact, summary or invariant. A `falsified`
  step alone leaves the target `UNKNOWN`.
- For an ICE transition witness, compare `before`, `transition` and `after`.
  An inductive invariant must include the successor of any state it admits
  under that transition. Check `reachable`: an unknown value gives no trace
  from entry.

For a pinned rewrite, run `bloath check --json` or `bloath prove --json`
and inspect falsified goals for `false_optimization` witnesses.

Use `bloath refute PATH FUNCTION --out FILE.ocv --json` only for an unpinned
`@oath` contract. If it produces a counterexample, replay it with
`bloath refute PATH FUNCTION --replay FILE.ocv --json`.
Failure to find a counterexample leaves the proof obligation open.

## Scope and limits

Bloath supports selected linked BIR profiles: typed word and Boolean
operations, guarded arithmetic and branches, and specific loop shapes such
as scans and shift counts. Check `capture_profile`, exits and requirements.
Arbitrary loops, effects or calls outside the selected profile, unsupported
translations, missing proofs and exhausted bounds stay `UNKNOWN`.

The 620-line `oath_kernel` has hard limits of 65,535 rows per frame and
16,000,000 ticks. Inspect `jobs[].total` and `result.bill` separately from
`search.ticks`. Extract smaller lemmas and reduce direct dependencies.
Never weaken the claim or raise a limit to obtain a verdict.

## Independent Replay

Evidence consists of certificates (`.okp` or `.okc`) and counterexamples
(`.ocv`). Keep the consumer's statement (`.oks`) and current subject separate.
Use the target's `replay` arguments when supplied. For Lean `oath-replay`,
select the mode matching the artifact:

| Input | Mode |
| --- | --- |
| Certificate | `--okp1` or `--okc1` |
| Counterexample | `--ocv` |
| Native Wasm32 or x86-64 ground bundle | `--wasm` or `--x64` |
| Static source-to-binary ground replay | `--wasm-ground` or `--native-ground` |

Neither `oath-replay` nor `bloath-e2ev` executes the binary.

Bloath has five independent checkers across six configurations. Report which
checks actually ran, their inputs and verdicts, and any remaining assumptions.
