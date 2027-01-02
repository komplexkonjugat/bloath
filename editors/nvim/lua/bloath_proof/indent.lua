-- Work on incomplete proofs too, without requiring the Tree-sitter parser.
local M = {}
local buffers = {}
local clauses = { by = true, using = true, where = true, within = true }
local operators = "[-+*/%~!=<>^&|:.]"

-- Only delimiters outside selectors and line comments affect indentation.
-- Leave a marker for each selector so a preceding operator ends there.
local function scan(line, quoted)
  local code, i = {}, 1
  while i <= #line do
    if quoted then
      local tick = line:find("`", i, true)
      if not tick then break end
      quoted = line:sub(tick + 1, tick + 1) == "`"
      i = tick + (quoted and 2 or 1)
    else
      local at = line:find("[/`]", i) or #line + 1
      table.insert(code, line:sub(i, at - 1))
      if line:sub(at, at + 1) == "//" then break end
      quoted = line:sub(at, at) == "`"
      table.insert(code, line:sub(at, at))
      i = at + 1
    end
  end
  return vim.trim(table.concat(code)), quoted
end

local function advance(state, line)
  local code, quoted = scan(line, state.quoted)
  local top = state.top
  local depth = top.depth
  local leading = code:match("^[})%]]*")
  for _ = 1, #leading do
    depth = math.max(0, top.depth - 1)
    top = top.parent or top
  end
  local first = code:match("^[%a_][%w_]*")
  if leading == "" and (state.more or clauses[first]
      or (state.open and code:find("^" .. operators))) then
    depth = depth + 1
  end

  -- Several brackets opened on the same line share one hanging indent.
  local base, opened = depth, 0
  for bracket in code:sub(#leading + 1):gmatch("[{}()%[%]]") do
    if bracket:find("[{(%[]") then
      -- A continued ensures clause can end on the lemma's opening brace.
      local anchor = bracket == "{" and code:find(";%s*{$") and top.depth or base
      top = { parent = top, depth = anchor + 1 }
      opened = opened + 1
    else
      top = top.parent or top
      if opened > 0 then
        opened = opened - 1
      else
        -- Closing an earlier line's bracket changes the base for a
        -- following block, but leaves this line's own indent intact.
        base = top.depth
      end
    end
  end
  local next_state = { top = top, quoted = quoted }
  if code == "" then
    next_state.open, next_state.more = state.open, state.more
  elseif opened == 0 then
    -- An unmatched opener already indents the next line after `split (a &&`.
    next_state.open = not code:find("[;{(%[,]$")
    next_state.more = code:find(operators .. "$") or code:find("%f[%w_]by$")
  end
  return state.quoted and -1 or depth * vim.fn.shiftwidth(), next_state
end

-- Keep the state before each line. An edit invalidates only its suffix.
function M.get(lnum)
  local buf = vim.api.nvim_get_current_buf()
  local states = buffers[buf]
  if not states then
    states = { { top = { depth = 0 } } }
    buffers[buf] = states
    vim.api.nvim_buf_attach(buf, false, {
      on_lines = function(_, _, _, first)
        for i = #states, first + 2, -1 do states[i] = nil end
      end,
      on_detach = function() buffers[buf] = nil end,
    })
  end
  for i = #states, lnum - 1 do
    local _, after = advance(states[i], vim.fn.getline(i))
    states[i + 1] = after
  end
  local indent = advance(states[lnum], vim.fn.getline(lnum))
  return indent
end

return M
