# Local VS Code support for `.proof`

This declarative TextMate extension adds `.proof` syntax highlighting, `//` line comments, and bracket matching (`{}`, `()`) with no runtime dependencies. The grammar follows [docs/PROOFS.md](../../docs/PROOFS.md) and [proof/parser.blood](../../proof/parser.blood).

From the repository root, link the extension into VS Code's local extensions directory, then run `Developer: Reload Window`:

```sh
mkdir -p "$HOME/.vscode/extensions"
ln -s "$PWD/editors/vscode" "$HOME/.vscode/extensions/bloath-proof-language"
```

## Token Scopes & Typical Colors

Mappings in [syntaxes/proof.tmLanguage.json](syntaxes/proof.tmLanguage.json) (typical VS Code Dark Modern colors):

| Construct | Examples | TextMate Scope | Typical Color |
|---|---|---|---|
| **Comments** | `// ...` | `comment.line.double-slash.oath-proof` | Green / muted |
| **Imports & control keywords** | `import`, `fn`, `forall`, `let`, `cases`, `induction` | `keyword.control.import.oath-proof` / `keyword.control.oath-proof` | Purple / pink |
| **Linked proof headers** | `derive double`, `derive scale`, `derive finite 3` | `keyword.control.derive.oath-proof` / `entity.name.namespace.oath-proof` | Purple / teal |
| **Declaration keywords** | `def`, `theorem`, `attach`, `infix` | `keyword.declaration.oath-proof` | Blue |
| **Attach roles** | `entry`, `live`, `domain`, `expected` | `support.variable.role.oath-proof` | Light blue |
| **Built-in types & universes** | `Type`, `Nat`, `Vector`, `Id`, `Sigma`, `Bool`, `List` | `support.type.oath-proof` | Teal / cyan |
| **Module / namespace names** | `import loops`, `machine.guard` (`machine`) | `entity.name.namespace.oath-proof` | Teal / cyan |
| **Declared names & calls** | `theorem foo`, `halving_count(...)`, `machine.guard(...)` | `entity.name.function.oath-proof` / `entity.name.function.call.oath-proof` | Yellow |
| **Tactics, combinators & eliminators** | `by_bv`, `by_word`, `by_finite`, `by_lanes`, `by_poly`, `rw`, `refl`, `cong`, `symm`, `NatElim` | `support.function.*.oath-proof` | Yellow |
| **Built-in constructors** | `Zero`, `Succ`, `True`, `False`, `Refl`, `Pair`, `Nil`, `Cons`, `Empty`, `Link` | `constant.language.constructor.oath-proof` | Blue |
| **Numbers (decimal & hex)** | `64`, `0xff`, `0x0102040810204081` | `constant.numeric.*.oath-proof` | Light green |
| **Holes & wildcards** | `?`, `_` | `constant.other.placeholder.hole.oath-proof` / `variable.language.wildcard.oath-proof` | Blue |
| **Plain variables / binders** | `x`, `h`, `fit` | default foreground | Light gray / white |
| **Operators & punctuation** | `->`, `=>`, `==`, `:=`, `+`, `-`, `*`, `:`, `;` | `keyword.operator.*.oath-proof` / `punctuation.*.oath-proof` | White / gray |
