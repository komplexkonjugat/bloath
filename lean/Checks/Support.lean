namespace Checks

def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"failed: {name}")

structure Runner where
  dir : System.FilePath
  executables : Option (String × String)

end Checks
