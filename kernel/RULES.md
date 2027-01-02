# Proof Kernel Rules (`kernel/core/`)

The trusted proof kernel lives exclusively in the 7 locked files under `kernel/core/`
(620 non-blank, non-comment lines of pure Blood):

- `data.blood` (97 lines of code): verdicts, row/cell tables, variable and relation masks
- `substitution.blood` (42 lines of code): capture-avoiding substitution
- `compute.blood` (64 lines of code): deterministic reduction steps
- `rules.blood` (97 lines of code): primitive sequent and equality inference rules
- `check.blood` (62 lines of code): single-frame proof checking
- `graph.blood` (232 lines of code): multi-module proof graph preflight, scoping, and replay
- `job.blood` (26 lines of code): consumer-pin binding, root comparison, and permission check

No file outside `kernel/core/` grants proof authority. The untrusted
`.proof` frontend in [`declarative/`](../declarative/) emits candidate
`OKP1`/`OKC1` streams. `oath_kernel.check_job` checks each expanded graph
from scratch against the consumer's reconstructed pin and root.
