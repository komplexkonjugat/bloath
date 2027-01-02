# Bloath Proof for VS Code, Cursor, Windsurf and VSCodium

The [TextMate grammar](syntaxes/proof.tmLanguage.json) highlights
headerless `2027.1.0` proof files. It recognizes declarations, proof
steps, qualified names, numeric suffixes, `//` comments, selectors
in backticks and holes such as `?` and `?bound`. The extension also
pairs braces, parentheses and square brackets.

From the repository root, link the extension into VS Code's local
extensions directory:

```sh
mkdir -p "$HOME/.vscode/extensions"
ln -s "$PWD/editors/vscode" "$HOME/.vscode/extensions/bloath-proof-language"
```

For Cursor, Windsurf or VSCodium, use `~/.cursor/extensions`,
`~/.windsurf/extensions` or `~/.vscode-oss/extensions` respectively.

Run `Developer: Reload Window` and open
[varint_len.proof](../../release-examples/ecosystem/varint_len/varint_len.proof).
The language mode should be `Bloath Proof`. To see how the current
theme colors a token, use `Developer: Inspect Editor Tokens and Scopes`.

The [parser](../../declarative/parser.blood) specifies the accepted syntax.
Highlighting runs locally and does not check the proof.
