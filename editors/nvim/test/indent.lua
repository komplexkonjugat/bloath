-- Run from the repository root with the command in editors/nvim/README.md.
vim.cmd("filetype plugin indent on")
local proof = "release-examples/ecosystem/varint_len/varint_len.proof"
assert(vim.fn.filereadable(proof) == 1, proof)
vim.cmd.edit(proof)
assert(vim.bo.filetype == "bloath_proof", vim.bo.filetype)
assert(vim.bo.commentstring == "// %s")
assert(vim.bo.indentexpr:find("bloath_proof", 1, true))

local function check(text)
  local expected = vim.split(text, "\n")
  local input = {}
  for i, line in ipairs(expected) do input[i] = vim.trim(line) end
  vim.api.nvim_buf_set_lines(0, 0, -1, false, input)
  vim.cmd("silent normal! gg=G")
  local got = vim.api.nvim_buf_get_lines(0, 0, -1, false)
  assert(vim.deep_equal(expected, got), vim.diff(text, table.concat(got, "\n")))
end

check(table.concat(vim.api.nvim_buf_get_lines(0, 0, -1, false), "\n"))

check([[
lemma guard(slot,x) ensures run.neg(order.le(one,x)) == positive(x); {
    rewrite order.bit forward at lhs;
    induction x {
        nil => { finish by compute; }
        fork(a,b) => {
            calc step {
                from positive(x);
                == run.bit(x) by compute;
            }
            finish by step;
        }
    }
}]])

check([[
prelude words_v1
attach entry {
    summarize ref.expr `last.total - first.total` within `utilization` as diff
        by shift_count {
            steps: 1 + 2
        } using [] where {
            fit by ?bound;
        };
    // } and ` inside a comment
    at impl.expr `busy `` // {
* 100` {
        finish by word using [
            diff
        ];
    }
    split busy > elapsed {
        true => { finish by ?; }
        false => { finish by bv; }
    }
}]])

check([[
lemma busy_cases(busy: u8)
requires covered: busy == 0 ||
    busy == 1;
ensures busy == busy; {
    finish by enumerate busy in 0..=1 by
        refl;
}]])

check([[
fn total(
    x: u64,
    y: u64) -> u64 {
    x + y
}]])

check([[
attach entry {
    finish by elapsed.scale {
        a: 1, b: 2} where {
        fit by ?bound;
    };
}]])

check([[
lemma busy_guard(a: bool, b: bool) ensures a && b || !(a && b); {
    split (a &&
        b) {
        true => { finish by logic; }
        false => { finish by logic; }
    }
}]])

-- An earlier edit changes the indent of all following lines.
vim.api.nvim_buf_set_lines(0, 0, -1, false, { "attach entry {", "finish by ?;" })
local indent = require("bloath_proof.indent")
assert(indent.get(2) == 4)
vim.api.nvim_buf_set_lines(0, 0, 1, false, { "attach entry { finish by ?; }" })
assert(indent.get(2) == 0)
print("Bloath proof indentation passed")
