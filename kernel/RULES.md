# Proof Kernel Rules (`kernel/core/`)

The trusted proof kernel lives exclusively in the 7 locked files under `kernel/core/`
(620 non-blank, non-comment lines of pure Blood):

- `data.blood` (97 LoC): verdicts, row/cell tables, variable and relation masks
- `substitution.blood` (42 LoC): capture-avoiding substitution
- `compute.blood` (64 LoC): deterministic reduction steps
- `rules.blood` (97 LoC): primitive sequent and equality inference rules
- `check.blood` (62 LoC): single-frame proof checking
- `graph.blood` (232 LoC): multi-module proof graph preflight, scoping, and replay
- `job.blood` (26 LoC): consumer-pin binding, root comparison, and permission check

No file outside `kernel/core/` grants proof authority. Untrusted frontends
(including `.proof` elaboration and lowering in `proof/surface/` and
`proof/graph_lower.blood`) only emit candidate `OKP1`/`OKC1` streams (Codec D,
C, or Fixed) that `oath_kernel.check_job` replays from scratch against the
consumer's reconstructed pin and root.
