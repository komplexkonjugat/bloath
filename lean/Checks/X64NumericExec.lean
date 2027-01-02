import Checks.X64Numeric
import Checks.Support
import Checks.Translator

/- Blood 0.0.28 Library links of Checks/numeric/numeric.blood. Each
   entry was linked separately with AllowWithProof, Refuse, OmitImplicit.
   The words below are encodings, including for XMM arguments. -/
namespace Checks.X64NumericExec
open Oath.X64 Oath.X64.Structural
open Checks.X64Numeric
open Checks.X64Structural (base)

def fixtures : List (String × List (List Nat × Nat)) := [
  ("neutral", (List.range 4).map fun i => ([sn,i],0x7fc00000)),
  ("exact",[([0xfff0000000000042,0],0x7ff0000000000042),
    ([0xfff0000000000042,1],0x7ff0000000000042),([0xfff0000000000042,2],0xfff0000000000042)]),
  ("compare",[([0x80000000,0],0),([0,0x80000000],0x80000000),([sn,0],sn)]),
  ("clamp",[([0xfff0000000000042,0],0),([0x7ff0000000000000,1],2^63-1),
    ([0xfff0000000000000,1],2^63),([0x43f0000000000000,0],2^64-1),
    ([0x43efffffffffffff,0],2^64-2048),([0x4012000000000000,0],4),
    ([0xc060500000000000,2],128),([0x40f0000800000000,3],65535),([0xc006000000000000,4],2^32-2)]),
  ("convert",[([7],0x402c000000000000),([2^63],0),([2^63+2^39+1],0x4278000000000000)]),
  ("roots",[([1,0],0x1e60000000000000),([0xc002000000000000,1],0xc008000000000000),
    ([0x400e000000000000,2],0x4010000000000000),([2^63,3],2^63)]),
  ("round32",[([1,0],0x1a3504f3),([0xc0100000,1],0xc0400000),([1,2],0x3f800000),
    ([0xc0100000,3],0xc0000000)]),
  ("scale_probe",[([0x3f800000,0x40000000],0x41800000),([0xbf800000,0xc0000000],0x42300000),
    ([sn,0x40000000],0x7fc00000)]),
  ("order",[([0x4360000000000000,0xc360000000000000],0x4008000000000000)]),
  ("min_pair",[([2^63,0],0),([0,2^63],2^63),([0xfff0000000000042,0],0)]),
  ("mask",[([0x4000000000000000,0x4010000000000000],0x3ff0000000000000),
    ([0x4010000000000000,0x4000000000000000],0x4010000000000000)])]

def replaceAt (xs : Octets) (off : Nat) (bs : Octets) :=
  xs.take off ++ bs ++ xs.drop (off+bs.length)

-- Require rejection both by whole-image binding and by replay with
-- a fresh, internally consistent decoder view of the mutated image.
def mutated (bir : List Nat) (p : Numeric.Plan) (t : Numeric.Binary) (args : List Nat)
    (bytes : Octets) :=
  (Numeric.decode base bytes).any fun pieces =>
    let book := {t.listing with bytes,expected := pieces.map Numeric.Piece.boundary}
    let other : Numeric.Binary := ⟨⟨book,pieces.filterMap Numeric.Piece.line?⟩,pieces⟩
    let h := host p other args
    !Numeric.matchesCode base p bytes && (Numeric.certify base bir h 192 600).isNone &&
      (Numeric.verify base p other h 192 600 []).isNone

def offset (t : Numeric.Binary) (bytes : Octets) : Option Nat := do
  let l ← t.pieces.find? fun l => l.bytes == bytes
  return l.boundary.addr-base

def mutation (bir : List Nat) (p : Numeric.Plan) (t : Numeric.Binary) (name : String) : Bool :=
  let bytes := t.listing.bytes
  let reject := mutated bir p t
  match name with
  | "neutral" => [0x59,0x58,0x5c,0x5e].zipIdx.all fun (op,i) =>
    (offset t [0xc5,0xfa,op,0xc1]).any fun j =>
      reject [sn,i] (replaceAt bytes j [0x90,0x90,0x90,0x90])
  | "exact" =>
    (offset t ([0x48,0xb9] ++ Codec.emit (2^63) 8)).any fun j =>
      reject [0xfff0000000000042,0] (bytes.set (j+8) 8)
  | "clamp" =>
    (t.pieces.find? fun l => l.bytes.take 2 == [0x0f,0x8a]).any fun l =>
      reject [0x4012000000000000,0] (bytes.set (l.boundary.addr-base+1) 0x8b)
  | "scale_probe" =>
    (offset t [0xc5,0xfc,0x59,0xc1]).any fun j =>
      reject [0x3f800000,0x40000000] (bytes.set (j+2) 0x58)
  | "min_pair" =>
    -- Swap the destination registers of the two preceding VMOVSDs.
    (offset t (Numeric.Special.extremum false).bytes).any fun j =>
      reject [0,2^63] ((bytes.set (j-15) 0x8c).set (j-6) 0x84)
  | "order" =>
    -- Fold a,b,1,3 instead of a,1,b,3. Keep all three ADDs.
    (offset t [0xc5,0xfb,0x58,0xc1]).any fun j =>
      let a := (bytes.drop (j-4)).take 4
      let b := (bytes.drop (j+9)).take 4
      reject [0x4360000000000000,0xc360000000000000]
        (replaceAt (replaceAt bytes (j-4) b) (j+9) a)
  | _ => true

def tests : IO Unit := do
  require "x86-64 arithmetic and transport refusals"
    (elided && exact && reversed && reassociated && invalidClamp && scalarMutation && vectorMutation)
  for (name,cases) in fixtures do
    let bir ← faultBytes s!"numeric/{name}"
    let some p := Numeric.read bir | throw (IO.userError s!"numeric layout: {name}")
    let some t := Numeric.emit base p | throw (IO.userError s!"numeric encoding: {name}")
    require s!"numeric mutation: {name}" (mutation bir p t name)
    for (args,value) in cases do
      let h := host p t args
      let some r := Numeric.certify base bir h 192 600 | throw (IO.userError s!"numeric replay: {name} {args}")
      require s!"numeric result: {name} {args}"
        (decide (r.result.answer = .normal value) && r.result.out.mxcsr/64 == 0x7e &&
          r.single == (value != 0x7fc00000))
      if name == "neutral" || (name == "scale_probe" && args.head? == some sn) then
        let tape := List.replicate 600 (Numeric.prefer (some quiet))
        require s!"numeric chosen arithmetic payload: {name}"
          ((Numeric.certify base bir h 192 600 tape).any fun q =>
            !q.single && decide (q.result.answer = .normal quiet) && q.result.out.mxcsr%2 == 1)
      if name == "roots" then
        let bad := {h with start := {h.start with mxcsr := 0x9f80}}
        require "numeric MXCSR control refusal" (Numeric.certify base bir bad 192 600).isNone
  IO.println "Checked structural x86-64 scalar floats, saturation, SIMD masks, extrema and ordered reductions"

end Checks.X64NumericExec
