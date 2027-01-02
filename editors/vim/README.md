# Bloath Proof for Vim

The Vim 8+ and Neovim package recognizes headerless `2027.1.0` `.proof`
files. It sets `//` comments and highlights declarations, qualified names,
proof steps, selectors in backticks, and holes such as `?` and `?bound`.
See the [parser](../../declarative/parser.blood) for the syntax.

## Install (no plugin manager needed)

Run the commands for your editor from the repository root, then restart the editor.

For Vim 8+:

```sh
mkdir -p "$HOME/.vim/pack/local/start"
ln -s "$PWD/editors/vim" "$HOME/.vim/pack/local/start/bloath-proof"
```

For Neovim, use the [Lua plugin](../nvim/README.md) for indentation and
Tree-sitter support, or install this Vim package alone for regex highlighting:

```sh
mkdir -p "$HOME/.config/nvim/pack/local/start"
ln -s "$PWD/editors/vim" "$HOME/.config/nvim/pack/local/start/bloath-proof"
```

Make sure `syntax on` and `filetype plugin on` are enabled in your config (note `vim.tiny` is built without `+syntax`; full `vim` or `nvim` is required).

Open [addition.proof](../../math/addition.proof) and run
`:set filetype?` to confirm that Vim reports `bloathproof`.
