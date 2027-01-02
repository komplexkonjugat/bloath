import Oath.BIR.Generic.CounterExecution
import OathKernel.LoopsAdequacy.Ranked

/- Shared fixture decoders and mutations of linked BIR. -/
namespace Checks
open Oath
set_option backward.match.sparseCases false

def unhex (s : String) : IO ByteArray := do
  let bytes := s.toUTF8
  let digit := fun (c : UInt8) => if c ≤ 57 then c-48 else c-87
  unless !s.isEmpty && bytes.size % 2 == 0 &&
      s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "invalid hexadecimal test frame")
  let mut result := ByteArray.empty
  for i in [:bytes.size:2] do
    result := result.push (16 * digit bytes[i]! + digit bytes[i+1]!)
  return result

def faultBytes (name : String) : IO (List Nat) := do
  let s ← IO.FS.readFile s!"Checks/{name}-bir.hex"
  return (← unhex s.trimAscii.toString).data.toList.map UInt8.toNat

-- Repack the checked x+x instruction as x*x, preserving its origin
-- and both operand registers. Match the return as well as the operation.
def squareBytes : List Nat → List Nat
  | 0::1::0::5::2::1::0::0::1::0::0::3::2::1::0::rest =>
    0::1::0::5::2::1::2::0::1::0::0::3::2::1::0::rest
  | x::xs => x :: squareBytes xs
  | [] => []

open Oath.BIR

-- Runtime changes can move the early DropSlot in memory.buffers. Its
-- ownership annotation and operand must both name slot 3 before mutation.
def bufferDropOffsets (wire : List Nat) (m : Generic.V31.Module) : IO (Nat × Nat) := do
  let some i := Generic.fetch m.image.code ⟨m.entry,2,0⟩
    | throw (IO.userError "buffers: missing early drop")
  let owner := i.stop - 8
  let slot := i.stop - 1
  unless i.action == .drop 3 && i.first ≤ owner &&
      wire[owner]? == some 3 && wire[slot]? == some 3 do
    throw (IO.userError "buffers: expected drop of slot 3")
  return (owner,slot)

-- A point claim quantifies over arbitrary strings. Preserve its list of
-- code points even for non-ASCII names. String guarantees valid UTF-8.
private def codePoints (s : String) : List Nat :=
  let push (rev : List Nat) (byte : UInt8) :=
    let b := byte.toNat
    if b < 128 then b :: rev
    else if b < 192 then
      match rev with
      | n :: rest => (64*n + b%64) :: rest
      | [] => []
    else (if b < 224 then b%32 else if b < 240 then b%16 else b%8) :: rev
  (s.toUTF8.data.toList.foldl push []).reverse

structure PointClaim where
  name : List Nat
  input : Nat
  expected : Nat

def pointClaim (name : String) (x answer : Nat) : PointClaim :=
  ⟨codePoints ("oath_input:demo." ++ name),x,answer⟩

def frozen (a : Generic.Recursion.Side) (x : Nat) :=
  OathKernel.LoopsAdequacy.Report.run .frozen (Generic.Scalar.Bounded.inputs x) 0 a

open Generic Generic.Recursion

def omitGuard : Side → Option Side
  | .scalar l (.guard _ _ t) => some (.scalar l t)
  | _ => none

def flipBranch : List Nat → List Nat
  | 1::2::1::11::1::144::78::1::0::rest => 1::2::11::1::1::144::78::1::0::rest
  | x::xs => x :: flipBranch xs
  | [] => []

end Checks
