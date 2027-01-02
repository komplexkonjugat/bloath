# Bloath Proof for Neovim

## Install

Use this plugin on its own, without the [Vim package](../vim/README.md).
From the repository root, install it as a start package:

```sh
mkdir -p "$HOME/.config/nvim/pack/local/start"
ln -s "$PWD/editors/nvim" "$HOME/.config/nvim/pack/local/start/bloath-proof"
```

Restart Neovim, open
[varint_len.proof](../../release-examples/ecosystem/varint_len/varint_len.proof)
and check `:set filetype?` for `bloath_proof`. Comment toggling (`gc`)
and four-space indentation (`gg=G`) work without a parser.

## Tree-sitter highlighting and folding

With Neovim 0.11+ (Tree-sitter ABI 15), Node.js, the Tree-sitter CLI
0.26.9 and a C compiler, build the local parser. On Linux:

```sh
cd editors/tree-sitter
tree-sitter generate
mkdir -p "$HOME/.config/nvim/parser"
cc -O2 -shared -fPIC -Isrc src/parser.c -o "$HOME/.config/nvim/parser/bloath_proof.so"
```

Add this to `init.lua` and restart Neovim:

```lua
vim.api.nvim_create_autocmd("FileType", {
  pattern = "bloath_proof",
  callback = function()
    vim.treesitter.start()
    vim.wo[0][0].foldmethod = "expr"
    vim.wo[0][0].foldexpr = "v:lua.vim.treesitter.foldexpr()"
    vim.wo[0][0].foldlevel = 99
  end,
})
```

## Test indentation

From the repository root:

```sh
nvim --clean --headless --cmd 'set rtp^=editors/nvim' -l editors/nvim/test/indent.lua
```
