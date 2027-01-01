# Bloath offline checks

For Linux x86-64, verify the release archive against a checksum you trust
before extracting it:

```sh
archive=bloath-0.9.0-blood-0.0.29-x86_64-unknown-linux-gnu.tar.gz
sha256sum -c "$archive.sha256" || exit 1
tar -xzf "$archive" || exit 1
cd bloath
```

Run the following checks from that directory. Keep the executable with
`bin/std-store-oath` and unset `BLOOD_STD_STORE` so it uses the bundled
library. The archive contains everything needed for standalone Certificate
Check and source Replay. `--version --json` should report Bloath `0.9.0`, Blood
`0.0.29` (revision `e81cbcb1b714fe58b5f7105029795fb684385674`) and BIR
version `33`. Regenerate linked Certificates, Counterexamples and caches
when changing compiler images. When upgrading from a pre-v33 compiler,
review and pin Blood references again. Use `oath`, `--oath`, `--right-oath`
and `--expect-oath` for oath manifests and oath hashes.

Replay checks a Certificate against the Blood source or reproduces a
Counterexample. Standalone Check (`proof replay` with a pair of binary
files) checks the supplied mathematics. For programs with a pinned oath,
review the Blood reference or the definitions and oath manifest first.
Protect the reviewed `oath.lock` independently of
the program and proof. The examples below use `--hash-only` and explicit
oath hashes to reproduce the bundled reports without writing a lock.
Run the shell examples in order. File utilities such as `cmp` and
`sha256sum` are used for comparisons. To isolate one source Replay
from system tools, run `env -i PATH="$PWD/bin" bloath replay examples
example.midpoint proofs/midpoint.ocp --json`. The examples create files in the
extracted directory and leave the bundled copies in `proofs/` intact.

```sh
unset BLOOD_STD_STORE
sha256sum -c proofs/SHA256SUMS proofs/LINKED.sha256 proofs/GRAPHS.sha256
bin/bloath --version --json
bin/bloath replay examples example.midpoint proofs/midpoint.ocp --dump
bin/bloath replay examples example.midpoint_u32 proofs/midpoint_u32.ocp --dump
bin/bloath replay examples example.first proofs/first.ocp --dump
bin/bloath replay examples/remaining.blood demo.remaining proofs/remaining.ocp --dump
bin/bloath replay examples/countdown.blood demo.countdown proofs/countdown.ocp --dump
bin/bloath replay examples/recede.blood demo.recede proofs/recede.ocp --dump
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
bin/bloath replay examples/oaths/double.blood demo.double proofs/double.ogp \
  --oath examples/oaths/double.oath --expect-oath "$approved" --dump
bin/bloath replay examples/oaths/repeated.blood demo.repeated proofs/repeated.ogp \
  --oath examples/oaths/repeated.oath --expect-oath "$approved" --dump
bin/bloath equiv examples/oaths/repeated.blood demo.repeated examples/oaths/double.blood demo.double \
  --oath examples/oaths/repeated.oath --right-oath examples/oaths/double.oath \
  --expect-oath "$approved" --replay proofs/equiv.ogp --dump
for name in bisect split; do
  bin/bloath replay "examples/oaths/$name.blood" "demo.$name" "proofs/$name.ogp" \
    --oath "examples/oaths/$name.oath" --expect-oath "$approved" --dump
done
bin/bloath equiv examples/oaths/bisect.blood demo.bisect examples/oaths/split.blood demo.split \
  --oath examples/oaths/bisect.oath --right-oath examples/oaths/split.oath \
  --expect-oath "$approved" --replay proofs/bisect-split.ogp --dump
bin/bloath proof check math/foundations.proof
bin/bloath proof replay math/index.proof proofs/index.ocp
bin/bloath proof replay proofs/index.ocs proofs/index.ocp --json
bin/bloath proof replay math/combined.proof proofs/combined.ogp --dag
bin/bloath proof replay proofs/combined.ogs proofs/combined.ogp --dag --json
bin/bloath proof replay proofs/compute.ogs proofs/compute.ogp --dag
bin/bloath proof replay proofs/transfer.ogs proofs/transfer.ogp --dag
bin/bloath proof replay proofs/views.ogs proofs/views.ogp --dag
bin/bloath proof replay proofs/primes.ogs proofs/primes.ogp --dag
bin/bloath proof replay proofs/words.ogs proofs/words.ogp --dag
bin/bloath proof replay proofs/equiv.ogs proofs/equiv.ogp --dag
```

The first six replays link the functions again and reconstruct their
obligations. Both midpoints admit exactly `lo < hi` and return the floor
average in `[lo, hi)`. The `u32` contract classifies all 2⁶⁴ input pairs.
`first` returns the first true position, or 8 if all flags are false.
`remaining` admits exactly the byte pairs with `x + y ≤ 60` and returns
`60 - x - y`. `countdown` returns zero for every positive byte and excludes
zero. The recursive `recede` returns one for every positive byte and
excludes zero. Contract attachments already have the labels for this build.
The dumps show all linked obligations after the indicated library prefix.
Use `--json` without `--dump` to reproduce the reports in `midpoint.json`,
`midpoint_u32.json`, `first.json`, `remaining.json`, `countdown.json`,
`recede.json`, `double.json`, `repeated.json`, `equiv.json`,
`bisect.json`, `split.json` and `bisect-split.json`.

The pinned oath uses `examples/oaths/spec.proof`: for each natural
`x ≤ 1000000`, `double`, `repeated`, `bisect` and `split` must return
`2*x` normally using nonnegative `i64` values. The admission witness is
at 3 for `repeated` and at 5 for the other three. Behavior outside
the domain is unconstrained. `equiv --replay` relinks both functions,
checks both admissions and checks the equality proof in a single graph.
Only the combined pair is needed for this command.
`bin/bloath oath examples/oaths/double.oath --json` computes a
candidate oath hash.

## Inspect a borrowed read and a string slice

These two local safety checks need only the extracted verifier. The first
function borrows a string from a vector. The second takes a range of bytes
from a string.

```sh
mkdir safety-example || exit 1
cat > safety-example/reads.blood <<'BLOOD'
@oath fn matches(v: Vec<str>, i: u64) -> bool {
    if i < v.len() { v[i] == "first" } else { false }
}
@oath fn width(s: str, lo: u64, hi: u64) -> u64 {
    s[lo..hi].len()
}
BLOOD
bin/bloath prove safety-example/reads.blood matches --safety --json || exit 1
bin/bloath goals safety-example/reads.blood width --safety --json && exit 1
test "$?" -eq 2 || exit 1
```

`matches` reports `PROVED` with one entry in `safety.inferred`. Bloath
independently proved the index bound that Blood had already inferred.
This result makes no edit and says nothing about which string was read.

`width` reports `UNKNOWN` (exit 2). Find `s[lo..hi]` in `safety.open_sites`.
The matching entry in `safety.remaining` requires `lo <= hi <= s.len()`
and both byte offsets to be UTF-8 character boundaries. For example,
`0..1` fits in the two bytes of `"é"` but splits the character.

## Use Blood as the reference

Read `examples/primes/reference.blood`. Its `@oath` function tries
divisors up to the square root, with `requires` limiting `n` to
0..10,000,000. `pin` computes a candidate oath hash and runs the
admission witness. The first Replay establishes that trial division
returns normally throughout that interval. The second proves the packed
sieve returns the same answer on every input in it. The last reproduces
`REFUTED` at 9: expected 4, observed 5. Its counterexample carries a
proof that the reference works on the whole interval.

```sh
p=examples/primes
trial=63e995392ccd1247ef783df76576b928d1bf0313f48c26460f114960c9e3e1f4
bin/bloath pin "$p/reference.blood" --hash-only --witness 6
bin/bloath equiv "$p/reference.blood" direct.trial "$p/reference.blood" direct.trial \
  --expect-oath "$trial" --witness 6 --replay proofs/direct-trial.ogp
bin/bloath equiv "$p/reference.blood" direct.trial "$p/packed.blood" demo.packed \
  --expect-oath "$trial" --witness 6 --replay proofs/direct-packed.ogp
bin/bloath equiv "$p/reference.blood" direct.trial "$p/mask.blood" demo.mask \
  --expect-oath "$trial" --witness 6 --replay proofs/direct-mask.ocv && exit 1
test "$?" -eq 1 || exit 1
```

For the same comparison with a named candidate, `--oath` selects the
Blood source. The sibling `demo.packed.proof` supplies the proof.
`--emit-bir` saves both linked programs in Blood's intermediate
representation (BIR).

```sh
bin/bloath prove "$p/packed.blood" demo.packed --oath "$p/reference.blood" \
  --expect-oath "$trial" --witness 6 --budget 0 --out direct-packed.ogp --emit-bir
for f in direct-packed.ogs direct-packed.ogp direct-packed.bir direct-packed.ref.bir; do
  cmp "$f" "proofs/$f" || exit 1
done
```

## Inspect a proposed optimization

The exported version uses `u32`. Review `release-examples/prime_count_reference.blood`
and its `requires n <= 10_000_000` contract. Check the pin, then Replay
the reference proof, the optimized algorithm's proof and the proof for
binary search on every represented slice and key. Repeat `--opt` for each
distinct site in one batch (O1). The old `--opt-site` option is gone.
Each JSON report below should
match the bundled copy, with `optimization.o1` set to `validated` and
`optimization.applied` set to `false`.

```sh
ref=release-examples/prime_count_reference.blood
pin=3a5cc25d8439c4da2da87cf6cd76056cbc633755e25e594c0d053cf16485b362
test "$(bin/bloath pin "$ref" --hash-only)" = "$pin" || exit 1
bin/bloath replay "$ref" direct.prime_count_reference proofs/prime-reference.ogp \
  --oath "$ref" --expect-oath "$pin" --opt 0.6.2 --json > prime-reference.check
bin/bloath replay release-examples/prime example.prime_count_efficient proofs/prime-count.ogp \
  --oath "$ref" --expect-oath "$pin" --opt 0.8.13 --json > prime-count.check
bin/bloath replay release-examples/search example.binary_search proofs/export-search.ogp \
  --opt 0.3.6 --json > export-search.check
for name in prime-reference prime-count export-search; do cmp "$name.check" "$name.json" || exit 1; done
```

For `prime_count_efficient`, both functions return normally and agree on the
permitted interval. On larger `u32` inputs, the original and edited
exports take the same entry `requires` trap. To inspect the available
sites directly from the source and its sibling proofs:

```sh
bin/bloath prove release-examples/prime --oath "$ref" --expect-oath "$pin" --explain-opt
```

For an ordinary project build, pin the reviewed reference once and
keep the resulting `release-examples/prime/oath.lock`:

```sh
bin/bloath pin "$ref" --as example.prime_count_efficient --project release-examples/prime
bin/bloath check release-examples/prime
(
  export PATH="$PWD/bin:$PATH"
  cd release-examples/prime || exit 1
  bloath build . --cdylib --release --explain -o prime.so
)
```

The project build needs an external compiler and linker. It checks the
pinned oath and removes the three proved checks together. Run it on a
working copy after the bundled Replay steps.
To compare just one edit (O2), select a site and add `--opt-out NEW_DIR`.
The selected `@export` supplies the symbol. This step requires Clang and
LLD for Linux x86-64, plus `wasm-ld` for `--target wasm32-unknown-unknown`.
The proof verdict controls the exit code. For a required build, also
check `optimization.stage == "complete"`, `optimization.applied == true`
and the expected target, symbol and output digest in `--json`.

Additional bundled checks cover the search function in `examples` and
two functions that return zero above 10,000,000 on a full `u32` domain:

```sh
guarded=cf41551b1372925bf366a60aa5f76fd9daf0642292f6b295a571f2b153d7b63f
bin/bloath replay examples example.binary_search proofs/total.ogp \
  --opt 0.3.6 --json > total.check
bin/bloath replay "$p/guarded.blood" direct.guarded proofs/guarded-trial.ogp \
  --oath "$p/guarded.blood" --expect-oath "$guarded" --witness 9 \
  --opt 0.9.2 --json > guarded-trial.check
bin/bloath replay release-examples/guarded example.prime_count proofs/guarded-packed.ogp \
  --oath "$p/guarded.blood" --expect-oath "$guarded" --witness 9 \
  --opt 0.18.17 --json > guarded-packed.check
for name in total guarded-trial guarded-packed; do cmp "$name.check" "$name.json" || exit 1; done
```

## Count primes

Review `examples/primes/spec.proof` and `million.proof` with the five
oath manifests. Both definitions count primes from 2 through `n` by
checking all ordered pairs of factors in `2..t` for each candidate `t`.
Trial division and the packed sieve agree on **0..10,000,000**. The byte
sieve has 1,000,001 cells and covers **0..1,000,000**. Its oath hash
cannot authorize the full-domain substitution.

```sh
p=examples/primes
full=50f2ff71d46ba4babba4d3de760abe4215d2a88dea2b18613197bac6ebc23430
million=78745bfe9442c28e1417a9d7f6e57cd5b08ee91e1b125de6bc498030ec08343b
bin/bloath replay "$p/trial.blood" demo.trial proofs/trial.ogp \
  --oath "$p/trial.oath" --expect-oath "$full"
bin/bloath replay "$p/packed.blood" demo.packed proofs/packed.ogp \
  --oath "$p/packed.oath" --expect-oath "$full"
bin/bloath equiv "$p/trial.blood" demo.trial "$p/packed.blood" demo.packed \
  --oath "$p/trial.oath" --right-oath "$p/packed.oath" \
  --expect-oath "$full" --replay proofs/trial-packed.ogp
bin/bloath replay "$p/sieve.blood" demo.sieve proofs/sieve.ogp \
  --oath "$p/sieve.oath" --expect-oath "$million"
bin/bloath replay "$p/mask.blood" demo.mask proofs/mask.ocv \
  --oath "$p/mask.oath" --expect-oath "$full" && exit 1
test "$?" -eq 1 || exit 1
bin/bloath replay "$p/stride.blood" demo.stride proofs/stride.ocv \
  --oath "$p/stride.oath" --expect-oath "$million" && exit 1
test "$?" -eq 1 || exit 1
```

The first four commands return `PROVED`. The last two return `REFUTED`
(exit 1). At 9 the wrong mask sets bit 1 and reads bit 4. The count is 5
instead of 4. At 6 the wrong stride skips 6 after marking 4. The count
is 4 instead of 3. In both cases the proof establishes domain membership
and the expected answer; Blood's evaluator reproduces the wrong result.

Rebuild the packed sieve certificate and compare it with the archived files:

```sh
bin/bloath prove "$p/packed.blood" demo.packed --oath "$p/packed.oath" \
  --expect-oath "$full" --proof "$p/packed.proof" --budget 0 \
  --out packed.ogp --emit-bir
for f in packed.ogs packed.ogp packed.bir; do cmp "$f" "proofs/$f" || exit 1; done
```

## Search and compare immutable slices

Review `examples/slices/search.proof` and `examples/slices/prefix.proof`.
The lower and upper searches return insertion positions: the length of
the prefix `< key` or `≤ key` respectively on sorted inputs. Both
terminate and return a position at most `xs.len` even on unsorted inputs,
through length `2³²−1`. The two `equiv` replays check that changing the
midpoint helper preserves the caller's result throughout that whole domain.
Each comparison needs only its combined `.ogs` and `.ogp` pair.

```sh
s=examples/slices
lower=5d5303db771ba803f3838d6caf732a8b542292f74e4b81808c5a531a2ca32d8a
upper=ccdd741c5fe3bc8eb9502088804d674dee189f2bcc99dec465a17ef1e39d7577
diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
for side in lower upper; do
  if [ "$side" = lower ]; then target=binary_search; pin=$lower
  else target=upper_bound; pin=$upper; fi
  for suffix in '' _alt; do
    name=$side$suffix
    bin/bloath replay examples "example.$target$suffix" "proofs/$name.ogp" \
      --oath "$s/$name.oath" --expect-oath "$pin" --json > "$name.check" || exit 1
    cmp "$name.check" "$name.json" || exit 1
  done
  bin/bloath equiv examples "example.$target" examples "example.${target}_alt" \
    --oath "$s/$side.oath" --right-oath "$s/${side}_alt.oath" \
    --expect-oath "$pin" --replay "proofs/${side}_swap.ogp" || exit 1
done
bin/bloath replay examples example.first_diff proofs/first_diff.ogp \
  --oath "$s/first_diff.oath" --expect-oath "$diff"
```

`first_diff` returns the first unequal index, or the shorter length
when the two views agree that far. Only the shorter length must fit `u32`.
The following four replays should each print `REFUTED` and exit **1**:

```sh
refute() {
  bin/bloath replay examples "example.$1" "proofs/$2.ocv" \
    --oath "$s/$2.oath" --expect-oath "$3" && return 1
  test "$?" -eq 1
}
refute upper_bound tie "$lower" || exit 1
refute missing_bounds bounds "$lower" || exit 1
refute binary_search_adjacent adjacent "$lower" || exit 1
refute first_diff_bug first_diff_bug "$diff" || exit 1
```

On `[1,1]`, key `1`, the upper search returns `2` where the lower
specification requires `0`. `missing_bounds` reads the empty slice.
`adjacent` rejects `(0,2)` inside the caller. The buggy comparison
returns `2` on `[1,3]` and `[1,2]`, whose first difference is at `1`.
To regenerate a search proof, supply the existing scalar certificate:

```sh
bin/bloath prove examples example.binary_search --oath "$s/lower.oath" \
  --expect-oath "$lower" --proof "$s/lower.proof" --callee-proof proofs/midpoint_u32.ocp \
  --budget 0 --out lower.ogp --emit-bir
for f in lower.ogs lower.ogp lower.bir; do cmp "$f" "proofs/$f" || exit 1; done
```

## Try a short attachment

The verifier supplies the obligations for `attach entry := ...` and
`attach live := ...`. The short `first_diff` attachment reproduces both
packaged files. `--costs` reports fuel, conversion, table sizes and
remaining budgets for the whole graph, each module and each declaration.
It adds `costs.checking` and `costs.elaboration` to JSON reports.

```sh
s=examples/slices
diff=a5df3ecd1c829b67dc0471a4427461602297671c116db162a6e53caca0abc10a
bin/bloath prove examples example.first_diff --oath "$s/first_diff.oath" \
  --expect-oath "$diff" --proof "$s/first_diff_short.proof" --budget 0 \
  --out first_diff.ogp --costs --json > first_diff.costs.json
for f in first_diff.ogs first_diff.ogp; do cmp "$f" "proofs/$f" || exit 1; done
```

The archive also includes a source exercise. Review `tally.proof`:
`count_lt` must count all words strictly below the key, in any order,
through length `2³²−1`. Generate its pair locally:

```sh
count=cc04f940b0e87f9d2578962b0c13e5157ead280836235a5e8912e34d66d271d8
bin/bloath prove "$s/count_lt.blood" audit.count_lt --oath "$s/count_lt.oath" \
  --expect-oath "$count" --proof "$s/count_lt_short.proof" --budget 0 \
  --out count_lt.ogp --costs --json > count_lt.costs.json
bin/bloath replay "$s/count_lt.blood" audit.count_lt count_lt.ogp \
  --oath "$s/count_lt.oath" --expect-oath "$count"
```

The `<=` variant returns 3 instead of 1. Its `attach domain` and
`attach expected` terms prove the pointwise premises. Both commands
below print `REFUTED` and exit 1.

```sh
bin/bloath prove "$s/count_lt.blood" audit.count_lt_bug --oath "$s/count_lt_bug.oath" \
  --expect-oath "$count" --proof "$s/count_lt_bug.proof" --budget 0 \
  --counterexample '[[2,1,2],2]:1' --out count_lt_bug.ocv && exit 1
test "$?" -eq 1 || exit 1
bin/bloath replay "$s/count_lt.blood" audit.count_lt_bug count_lt_bug.ocv \
  --oath "$s/count_lt_bug.oath" --expect-oath "$count" && exit 1
test "$?" -eq 1 || exit 1
```

## Regenerate the scalar examples

To rebuild the other eight scalar certificates with BIR companions and
compose both comparisons:

```sh
bin/bloath prove examples example.midpoint_u32 --out midpoint_u32.ocp --emit-bir
bin/bloath prove examples/remaining.blood demo.remaining \
  --proof examples/remaining.proof --budget 0 --out remaining.ocp --emit-bir
bin/bloath prove examples/countdown.blood demo.countdown \
  --proof examples/countdown.proof --budget 0 --out countdown.ocp --emit-bir
bin/bloath prove examples/recede.blood demo.recede \
  --proof examples/recede.proof --budget 0 --out recede.ocp --emit-bir
approved=ac355cc958c43a3dc1e861c8f068af595650cfcd9ab53d0f9b623d0ece13a8a3
bin/bloath prove examples/oaths/double.blood demo.double \
  --oath examples/oaths/double.oath --expect-oath "$approved" \
  --proof examples/oaths/double.proof --budget 0 --out double.ogp --emit-bir
bin/bloath prove examples/oaths/repeated.blood demo.repeated \
  --oath examples/oaths/repeated.oath --expect-oath "$approved" \
  --proof examples/oaths/repeated.proof --budget 0 --out repeated.ogp --emit-bir
bin/bloath equiv examples/oaths/repeated.blood demo.repeated examples/oaths/double.blood demo.double \
  --oath examples/oaths/repeated.oath --right-oath examples/oaths/double.oath \
  --expect-oath "$approved" --left-proof repeated.ogp --right-proof double.ogp \
  --budget 0 --out equiv.ogp
for name in bisect split; do
  bin/bloath prove "examples/oaths/$name.blood" "demo.$name" \
    --oath "examples/oaths/$name.oath" --expect-oath "$approved" \
    --proof "examples/oaths/$name.proof" --budget 0 --out "$name.ogp" --emit-bir
done
bin/bloath equiv examples/oaths/bisect.blood demo.bisect examples/oaths/split.blood demo.split \
  --oath examples/oaths/bisect.oath --right-oath examples/oaths/split.oath \
  --expect-oath "$approved" --left-proof bisect.ogp --right-proof split.ogp \
  --budget 0 --out bisect-split.ogp
for f in midpoint_u32.ocs midpoint_u32.ocp midpoint_u32.bir \
         remaining.ocs remaining.ocp remaining.bir countdown.ocs countdown.ocp countdown.bir \
         recede.ocs recede.ocp recede.bir bisect.ogs bisect.ogp bisect.bir \
         split.ogs split.ogp split.bir bisect-split.ogs bisect-split.ogp \
         double.ogs double.ogp double.bir repeated.ogs repeated.ogp repeated.bir equiv.ogs equiv.ogp; do
  cmp "$f" "proofs/$f" || exit 1
done
```

## Independent checks

The default release archive `bloath-0.9.0-blood-0.0.29-x86_64-unknown-linux-gnu.tar.gz`
is pure Blood and ships `bin/bloath` and `bin/bloath-e2ev` with no Lean
dependency. Verify `bin/bloath-e2ev` runs offline without host tools:

```sh
env -i PATH=/nonexistent bin/bloath-e2ev
```

It prints `usage: e2ev ...` and exits 2. For optional independent Lean
cross-checking, download the separate
`bloath-lean-0.9.0-blood-0.0.29-x86_64-unknown-linux-gnu.tar.gz` archive
(containing `bin/oath-replay`, `LICENSE` and `README.md`), verify its
`.sha256` file and extract it beside `bloath/`. Then check the combined
proof without installing Lean:

```sh
env -i PATH=/nonexistent ../bloath-lean/bin/oath-replay --dag proofs/combined.ogs proofs/combined.ogp
```

`--emit-bir` writes the linked v33 envelope beside an `.ocp`, `.ogp`
or `.ocv`. Direct comparisons also save `.ref.bir`. Blood
relinks the source on Replay. The separate Lean project checks the 38
exported BIR files against independently selected specifications, including
the ordered comparisons, both kinds of prime oath, the all-input search
and all seven Counterexamples. Running the full suite needs the matching
source checkout and its pinned Lean toolchain, separate from the archive.
From `lean/`:

```sh
lean --run Verify.lean --external /path/to/bloath/proofs
```

This builds the independent Lean reference checker (`oath-replay`) and
the pure Lean `oath-inventory`, runs standalone Checks and validates BIR. Lean and
`nanoda` check the independent soundness proofs, translator refusals and
small kernel examples.
Add `--full-artifacts` before the proof directory for the slower kernel
reductions of selected artifacts, including the eight scalar execution
proofs, the immutable library and eight literal bitwise controls. The
prime and slice programs receive compiled validation in both modes.
`lean --run Verify.lean --comparator` is a separate clean run. It needs
Linux sandbox support and checks 32 selected constructive statements with
six kernels. See `lean/README.md` in the source checkout for prerequisites.

### Check a delivered binary

Ordinary source Replay stops at BIR. To check a specific `.wasm` or Linux
x86-64 `.so`, you also need an independently approved target directory
(`PIN_DIR`) and a matching delivery (`BUNDLE_DIR`). These are separate
inputs. The archive's `proofs/` and a `build --translation` capture alone
cannot supply them. From the extracted archive, run the matching command
using the default pure-Blood `bin/bloath-e2ev` or substitute
`../bloath-lean/bin/oath-replay` for optional independent Lean
cross-checking:

- **Ground replay mode (`bloath-e2ev --native-ground|--wasm-ground`, invoked
  by `bloath --require-translation`):** covers single-argument unsigned word
  `compose` entries on `toolchain: "0.0.29"` (LLVM route for single-block
  32-bit safety entries such as `xorshift_next` on x86-64 and `run_start` on
  Wasm32; structural route for the three single-block-candidate reference
  ecosystem examples `varint_len`, `ilog`, `frame_samples`).
- **Direct BIR-to-artifact mode (`bloath-e2ev wasm32|x86_64 SYMBOL SUBJECT.bir
  ARTIFACT`):** covers all five ecosystem examples (`varint_len`, `ilog`,
  `value_size`, `frame_samples`, `slots_of`), `prime_count_efficient`,
  `tiles.frame`, and supported view (`is_gif`), record (`exit_code`), and
  optional-byte (`packed_nibble`) shapes on both x86-64 and Wasm32.
  This mode validates Blood 0.0.29 LLVM cdylibs including supported
  trapping contracts and their blame dispatcher, as well as Wasm modules.
  `value_size`, `slots_of`, and those view/record/optional-byte shapes are
  validated in direct mode, not in `--native-ground`/`--wasm-ground` ground
  replay.
- **Optional `bloath-lean` (`OATH_REPLAY=.../bin/oath-replay`):** supports
  multi-argument word entries (`scalar`, `control`, `numeric` and Wasm
  `aggregate`). For Blood 0.0.29, `oath-replay --native-ground` validates
  supported infallible LLVM cdylibs and the structural fallback. The new
  thread-local storage layout and split trap dispatcher still need Lean
  proofs. Use the default checker's direct mode for those trapping cdylibs.

```sh
bin/bloath-e2ev --wasm-ground "$wasm_pin" "$wasm_bundle"
bin/bloath-e2ev --native-ground "$native_pin" "$native_bundle"
```

Inspect the entry, route and installation requirements before using the
checked bytes. Each route checks the source closure, original BIR, authorized
batch, target release BIR and delivered file together. A declined LLVM
translation can use a separately checked structural result for the same
inputs. Only the selected file is covered. For a required project build,
use `-o NEW_DIR` with
`--require-translation wasm32 PIN_DIR BUNDLE_DIR` or
`--require-translation x86_64 PIN_DIR BUNDLE_DIR`. Repeat once for both.
`--require-translation` looks for `bloath-e2ev` beside `bloath` first,
then sibling `oath-replay`, then `bloath-e2ev` and `oath-replay` on `PATH`.
Setting `OATH_REPLAY` overrides all default locations (for example,
`OATH_REPLAY="$PWD/../bloath-lean/bin/oath-replay"`). An empty
or unusable override fails the check.
A refused required translation exits 2 and publishes no output.
See `docs/OPTIMIZATION.md` and the trust table in `docs/PROGRESS.md` in
the source checkout for the calling convention, memory and runtime limits.

## Counterexamples and mathematics

To see a counterexample, run the following commands separately. Both
should exit **1** and identify the overflowing addition in `example.naive`.
Exit **2** means the result is inconclusive or the invocation was invalid.

```sh
bin/bloath refute examples example.naive --out naive.ocv --emit-bir
bin/bloath replay examples example.naive naive.ocv
```

`refute` searches and deterministically shrinks a failing input. Blood's
evaluator confirms the failure. No confirmed input gives `UNKNOWN`.
The separate `oath-replay --ocv` mode (from the optional `bloath-lean` archive)
checks the recorded point against an independently selected BIR file, binding
and policy.

In `math/index.proof`, `lookup_build_index` states that a binary range
lookup on a stable sorted index recovers every matching original record
in input order. `lookup_insertion` uses the other sorting implementation.
For a concrete example see `math/examples.proof`. To inspect checking costs:

```sh
bin/bloath proof bench math/index.proof
```

`proofs/SHA256SUMS` covers the 18 mathematical specification (`.ocs`) and
certificate (`.ocp`) pairs, including the arithmetic and iteration libraries.
The three `counter_*` modules prove that specific defective implementations
fail their specifications. `math/rejected/append_length.proof` should
fail checking with exit 1. `proofs/LINKED.sha256` covers six contract
pairs, 25 linked graphs, seven `.ocv` files and 38 `.bir` files. The linked certificates
bind this compiler image, store, sources and linked intermediate code.

`proofs/GRAPHS.sha256` covers ten mathematical graph pairs (`.ogs`, `.ogp`):
`unsigned`, `mergesort`, `index`, `examples`, `combined`, `compute`, `transfer`,
`views`, `primes` and `words`. Use `--dag`
for these pairs. The combined example imports both the search and execution
libraries, including two distinct declarations each named `Run`, `Fits`
and `done`. Check it with `bin/bloath proof bench math/combined.proof --dag`.
`math/compute.proof` checks the sum of the first million squares by
induction, binary arithmetic and exact division. `math/transfer.proof`
proves that transferring a counter one unit at a time terminates and
returns the same value as returning the input directly.
`math/words.proof` proves bounds for fixed-width operations and shows that
setting a bit leaves every other bit unchanged. Checking against `.proof`
source reconstructs the ordered imports, obligations and definitions.
Standalone Check needs an independently selected `.ogs`
and checks every reachable module once, starting from the fixed signature.

Review the definitions and theorems in the source you intend to rely on.
`proof replay` with source skips theorem bodies. With an independently
chosen `.ocs`, it needs just the executable, that file and the matching
`.ocp`. The checksum list detects changed files; it cannot establish that
the theorems match your intent or that the executable is trustworthy.

For example, `bin/bloath proof replay proofs/midpoint.ocs proofs/midpoint.ocp`
checks just the supplied core statements. Use `replay examples ...` above to
also establish their binding to the selected function. Both routes check
the whole module from scratch in `oath_kernel`. The same distinction applies
to standalone `proof replay proofs/double.oks proofs/double.okp --dag` and
Replay under a pinned oath. These source results depend on faithful lowering
and translation of the linked intermediate code. A final-binary result
requires the additional target check above. Both rely on the intended
specification, faithful input capture, checker implementations and the
correspondence of formal definitions with the system used.
