/- Bounded binary file and unsigned LEB128 readers shared by the
   standalone BIR, counterexample and ground-replay CLI adapters. -/
namespace Oath.BIR.Files

def maxBytes := 524288
def maxGraphBytes := 4194304

private abbrev Read := StateT (ByteArray × Nat) Option

private def byte : Read Nat := do
  let (data,pos) ← get
  let some b := data[pos]? | failure
  set (data,pos+1)
  return b.toNat

private def uint (limit : Nat := 0xffffffff) : Read Nat := do
  let mut n := 0
  for i in [:5] do
    let b ← byte
    guard (i == 0 || b != 0)
    n := n + ((b % 128) <<< (7*i))
    guard (n ≤ limit)
    if b < 128 then return n
  failure

def uintAt (bytes : ByteArray) (pos limit : Nat) : Option (Nat × Nat) := do
  let (value,(_,next)) ← (uint limit).run (bytes,pos)
  return (value,next)

def readFile (path : System.FilePath) (limit := maxBytes) : IO ByteArray :=
  IO.FS.withFile path .read fun h => do
    let mut bytes := ByteArray.empty
    for _ in [:limit+1] do
      let chunk ← h.read (min 65536 (limit+1-bytes.size)).toUSize
      if chunk.isEmpty then break
      bytes := bytes ++ chunk
      if bytes.size > limit then throw (IO.userError s!"{path}: file exceeds {limit} bytes")
    return bytes

def graphFiles (statements evidence : System.FilePath) : IO (ByteArray × ByteArray) := do
  let s ← readFile statements maxGraphBytes
  let p ← readFile evidence (maxGraphBytes-s.size)
  return (s,p)

end Oath.BIR.Files
