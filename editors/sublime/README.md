# Bloath Proof for Sublime Text

## Install

Choose **Preferences > Browse Packages** and copy
[bloath-proof.tmLanguage](bloath-proof.tmLanguage) into `User/`.
Open [frame_samples.proof](../../release-examples/ecosystem/frame_samples/frame_samples.proof)
and check that the syntax menu shows **Bloath Proof**.

## Regenerate

The [VS Code grammar](../vscode/syntaxes/proof.tmLanguage.json) defines the
TextMate scopes and `.proof` association. From the repository root, convert
it to an XML property list with Python 3:

```sh
python3 -c '
import json, pathlib, plistlib
root = pathlib.Path("editors")
grammar = json.loads((root / "vscode/syntaxes/proof.tmLanguage.json").read_text())
target = root / "sublime/bloath-proof.tmLanguage"
target.write_bytes(plistlib.dumps(grammar, sort_keys=False))
assert plistlib.loads(target.read_bytes()) == grammar
'
```
