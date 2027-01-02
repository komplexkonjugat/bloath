# Bloath Proof for Zed

Zed builds a parser from a Git revision containing generated C sources.
With Git, Node.js 20+ and the Tree-sitter CLI 0.26.9 on `PATH`, run this
from the repository root:

```sh
node editors/zed/prepare.mjs
```

In the command palette, run **zed: install dev extension** and select
`editors/zed/build/bloath-proof/`. Open [addition.proof](../../math/addition.proof)
and check the outline for `add`, `zero_add` and `add_zero`.

The command generates the parser, commits it in a separate local Git
repository in `editors/zed/build/parser/`, and pins that revision in the
development extension. Keep `build/` in place while using the extension.
After changing the grammar or queries, rerun the command and rebuild the
extension in Zed.
