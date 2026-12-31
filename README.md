# Bloath Publications & Formal Artifacts

Working drafts (2027-01-01) and self-contained Lean 4.37.1 / Blood 0.0.29 artifacts accompanying [komplexkonjugat/bloath](https://github.com/komplexkonjugat/bloath).

## White Paper

- **[Bloath Technical White Paper](https://raw.githubusercontent.com/komplexkonjugat/bloath/pub/whitepaper.pdf)** (8 pp.): Overview of Proof-Backed Rewriting, Proof-Directed Optimization, End-to-End Verification, and the 620-line pure-Blood proof kernel.

## Research Papers

Three formal papers and a companion note (Working Drafts, 2027-01-01):

| Paper | Description | Main result |
|---|---|---|
| [Exact proof-size bounds for existential invariant interfaces](https://raw.githubusercontent.com/komplexkonjugat/bloath/pub/kernel.pdf) (24 pp.) | The Lean reference checker is proved byte-sound. The 620-line pure-Blood checker is differentially tested against it. With clients and links fixed, adding `n` bytes to an assumption-free producer's proof adds just `n` bytes overall, regardless of fan-out. | For a family of 1-row projections `A ⊢ B`, let `H_d = ∃R₁…∃R_d.A`. Proving `A ⊢ H_d` and `H_d ⊢ B` as closed facts in one table takes at least **`2(d+1)` private rows** before answer selection, even with cuts, induction and DAG sharing. The bound is tight up to capacity. |
| [An ordinal classification of compositional predicate interfaces](https://raw.githubusercontent.com/komplexkonjugat/bloath/pub/interfaces.pdf) (25 pp.) | Predicate depth counts nested existential binders, ignoring data quantifiers and folds. Even at a fixed external predicate, a universal operator separates every strict rank increase. For depth-`k` tables (`k ≥ 1`), scope returns lift rank from `ω^(k-1)+1` to `ω^k`. | On finite binary trees, composing intuitionistic predicate interfaces is noncommutative. Depth `1` then `2` fits at depth `2` (`1+ω=ω`), but `2` then `1` can escape it (`ω+1>ω`). Class inclusion matches **ordinal order below `ω^ω`**; depth `i+1` adds `ω^i` on the right in execution order. |
| [From finite tests to strategies in weak simulation](https://raw.githubusercontent.com/komplexkonjugat/bloath/pub/simulation.pdf) (23 pp.) | In this binary model, matching all finite traces suffices for simulation if silent moves are never consecutive. With up to two in a row, indexed states and listed moves, extracting a response tree from finite tests is equivalent to weak König's lemma. | Against one-state bit broadcast (exits everywhere, ≤1 visible & ≤1 silent move per source state), `observations + all finite tests → simulation` is constructive for isolated silent moves. Allow **two in a row** and the rule is equivalent to **countable constant domains**. |
| [Supplementary note: Signed play, extraction, and graph coding](https://raw.githubusercontent.com/komplexkonjugat/bloath/pub/signed-games-note.pdf) (10 pp.) | One fixed simulation predicate captures first-order tree games. Under excluded middle, each stage can express more. If one first-order catalogue supplied strategy graphs for all viable states of all tree games, every finite stage would be first order. | For one fixed formula encoding first-order tree games, `positive signed viability → a strategy graph exists` is equivalent to **graph-valued dependent choice**. Over all formulas, `truth in some predicate extension → positive viability` is equivalent to **excluded middle**. |

## Companion Artifacts

- **[`lean/`](lean/):** Self-contained Lean 4.37.1 formalization (`OathKernel`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` with zero external packages, `Challenge*.lean`, `Solution*.lean`, `comparator-*.json`), 12 paired `Challenge`/`Solution` suites rechecked across six checker configurations permitting only `propext` and `Quot.sound`, with recursive propositions eliminated strictly into `Prop`. Run `LEAN_NUM_THREADS=1 lake build` inside `lean/` to verify all 12 pairs.
- **[`blood/`](blood/):** Self-contained pure-Blood 0.0.29 source of the 620-line proof kernel (`oath_kernel`: `package.blood` and 7 `.blood` files, 362 single-frame plus 258 proof-graph/job lines; differentially tested against the proved Lean reference checker).
