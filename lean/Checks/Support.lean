namespace Checks

def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"failed: {name}")

-- Shared fixtures also go to stock Blood. Opt in just the verification
-- root, in the temporary source passed to bloath.
def Source.writeMarked (path : System.FilePath) (text name : String) : IO Unit := do
  let head := s!"pub fn {name}("
  let [before,after] := text.splitOn head | throw (IO.userError s!"expected one {head}")
  IO.FS.writeFile path (before ++ "@oath\n" ++ head ++ after)

structure Runner where
  dir : System.FilePath
  executables : Option (String × String)

end Checks
