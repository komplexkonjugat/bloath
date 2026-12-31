# Local Vim & Neovim support for `.proof`

Native Vim 8+ / Neovim package providing filetype detection (`*.proof`), `//` comments, and syntax highlighting.

## Install (no plugin manager needed)

Run the commands for your editor from the repository root, then restart the editor.

For Vim 8+:

```sh
mkdir -p "$HOME/.vim/pack/local/start"
ln -s "$PWD/editors/vim" "$HOME/.vim/pack/local/start/bloath-proof"
```

For Neovim:

```sh
mkdir -p "$HOME/.config/nvim/pack/local/start"
ln -s "$PWD/editors/vim" "$HOME/.config/nvim/pack/local/start/bloath-proof"
```

Make sure `syntax on` and `filetype plugin on` are enabled in your config (note `vim.tiny` is built without `+syntax`; full `vim` or `nvim` is required).
