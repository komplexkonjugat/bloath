import Oath.Module

/- Test runner state and term builder shared by the BIR, Source, Wasm and
   x86-64 test suites. -/
namespace Checks
open Oath

def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"failed: {name}")

structure Runner where
  dir : System.FilePath
  executables : Option (String × String)
  count : IO.Ref Nat

def emit : Term → Array Node → Array Node
  | .var i, a => a.push (.var i)
  | .con c, a => a.push (.con c)
  | .univ i, a => a.push (.univ i)
  | .glob i, a => a.push (.glob i)
  | .pi A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.pi (l.size-1) (b.size-1))
  | .lam A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.lam (l.size-1) (b.size-1))
  | .app A B, a =>
    let l := emit A a
    let b := emit B l
    b.push (.app (l.size-1) (b.size-1))

end Checks
