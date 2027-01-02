if vim.b.did_ftplugin then return end
vim.b.did_ftplugin = 1

vim.bo.shiftwidth = 4
vim.bo.softtabstop = 4
vim.bo.expandtab = true
vim.bo.comments = "://"
vim.bo.commentstring = "// %s"
vim.bo.iskeyword = "@,48-57,_"
vim.b.undo_ftplugin = "setlocal shiftwidth< softtabstop< expandtab< comments< commentstring< iskeyword<"
