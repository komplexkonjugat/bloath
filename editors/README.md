# Editing Bloath proofs

These packages recognize headerless declarative `.proof` files. Try
[addition.proof](../math/addition.proof) for a library or
[varint_len.proof](../release-examples/ecosystem/varint_len/varint_len.proof)
for an attachment.
The [Bloath parser](../declarative/parser.blood) defines the syntax.
Highlighting does not check proofs.

| Editor | Features | Setup |
| --- | --- | --- |
| VS Code, Cursor, Windsurf, VSCodium | Highlighting, bracket pairs, `//` comments | [Link the extension](vscode/README.md) |
| Zed | Highlighting, bracket pairs, comments, indentation, outline | [Prepare and install a dev extension](zed/README.md) |
| Neovim | Filetype, comments, indentation, Tree-sitter highlighting and folds | [Install the Lua plugin and build the parser](nvim/README.md) |
| Sublime Text | TextMate highlighting | [Copy the grammar](sublime/README.md) |
| Vim | Filetype, comments and regex highlighting | [Install the Vim package](vim/README.md) |

## Maintaining the grammars

Edit [the TextMate JSON](vscode/syntaxes/proof.tmLanguage.json) for VS Code
and [regenerate the Sublime Text plist](sublime/README.md#regenerate).
Keep the [Vim syntax](vim/syntax/bloathproof.vim) in sync with those rules.

The [Tree-sitter grammar](tree-sitter/grammar.js) supplies Zed and Neovim.
With Node.js, a C compiler and Tree-sitter CLI 0.26.9 on `PATH`, run from
the repository root:

```sh
cd editors/tree-sitter
tree-sitter generate
tree-sitter test
tree-sitter parse -q -s '../../release-examples/ecosystem/**/*.proof' ../../math/addition.proof
```

Generated parser sources stay local. Rebuild the editor parsers after
changing the grammar.

## Query sync

Edit the files in [tree-sitter/queries](tree-sitter/queries/) first.
Copy `highlights.scm`, `indents.scm` and `outline.scm` into Zed, and
`highlights.scm` and `folds.scm` into Neovim. Use plain files so the
packages work without symlinks. Verify byte equality from the repository root:

```sh
for query in highlights indents outline; do
  diff "editors/tree-sitter/queries/$query.scm" "editors/zed/languages/bloath-proof/$query.scm" || exit 1
done
for query in highlights folds; do
  diff "editors/tree-sitter/queries/$query.scm" "editors/nvim/queries/bloath_proof/$query.scm" || exit 1
done
```
