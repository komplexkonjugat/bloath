# Local VS Code support for `.proof`

The [TextMate grammar](syntaxes/proof.tmLanguage.json) highlights
headerless `0.10.0` proof files. It recognizes declarations, proof
steps, qualified names, numeric suffixes, `//` comments, selectors
in backticks and holes such as `?` and `?bound`. The extension also
pairs braces, parentheses and square brackets.

From the repository root, link the extension into VS Code's local
extensions directory:

```sh
mkdir -p "$HOME/.vscode/extensions"
ln -s "$PWD/editors/vscode" "$HOME/.vscode/extensions/bloath-proof-language"
```

Run `Developer: Reload Window` and open [an example](../../native-math/addition.proof).
The language mode should be `Bloath Proof`. To see how the current
theme colors a token, use `Developer: Inspect Editor Tokens and Scopes`.

The [parser](../../declarative/parser.blood) specifies the accepted syntax.
Highlighting runs locally and does not check the proof.
