import Oath.BIR.Pin
import Oath.BIR.Validate
import Oath.BIR.Files
import Lean.Data.Json

namespace Oath.BIR.Validate
open Lean (Json)

-- Only unsigned integer tokens occur outside the strings of a manifest.
-- In particular, do not normalize an exponent to a witness, or spend time
-- computing its (possibly very large) power in the general JSON parser.
def manifestJson (text : String) (maxDepth := 3) : Except String Json := do
  let mut quoted := false
  let mut escaped := false
  let mut depth := 0
  let mut digits := 0
  for c in text.toList do
    if escaped then escaped := false
    else if quoted && c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted then
      if c == '[' || c == '{' then depth := depth + 1
      if c == ']' || c == '}' then depth := depth - 1
      digits := if c.isDigit then digits + 1 else 0
      if depth > maxDepth || digits > 20 || (!c.isDigit && !" \r\n\t{}[],:".contains c) then
        throw "expected a manifest with unsigned integer fields"
  Json.parse text

def compactLimit : Nat := 65536

end Oath.BIR.Validate
