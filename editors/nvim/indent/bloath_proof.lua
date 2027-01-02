if vim.b.did_indent then return end
vim.b.did_indent = 1

vim.bo.indentexpr = "v:lua.require'bloath_proof.indent'.get(v:lnum)"
vim.bo.indentkeys = "0{,0},0),0],!^F,o,O,0=by ,0=using ,0=where ,0=within "
vim.bo.preserveindent = true
vim.b.undo_indent = "setlocal indentexpr< indentkeys< preserveindent<"
