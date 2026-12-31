import Checks.Translator

/- The common witness for the raw proof mutation and the machine trace. -/
namespace Checks.WordCases
open Oath.BIR
set_option backward.match.sparseCases false

structure Case where
  label : String
  wire : String
  name : String
  x : Nat
  wrong : Nat
  actual : Outcome
  steps : Nat

def Case.claim (c : Case) := pointClaim c.name c.x c.wrong

def width : Case := ⟨"width","clip","clip",1,0,.normal 256,7⟩
def mask : Case := ⟨"mask","left","left",16,0,.normal 1,12⟩
def arithmetic : Case := ⟨"arithmetic","right","right",1,1,.normal 0,13⟩
def checked : Case := ⟨"checked","count","count",8,0,.trap .shiftOutOfBounds (some 1),4⟩
def inferred : Case := ⟨"inferred","inferred","count",9,0,.proofGap (some 1),4⟩
def andOr : Case := ⟨"and","parity","parity",0,0,.normal 1,12⟩
def neighbor : Case := ⟨"neighbor","paint","paint",0,1,.normal 3,22⟩
def proved : Case := ⟨"proved","proved","paint",2,2,.proofGap (some 4),17⟩

def all := [width,mask,arithmetic,checked,inferred,andOr,neighbor,proved]

open Generic Generic.Recursion

-- Mutate the recovered certificate, retaining its original coordinates,
-- layout, and branch continuations. The graph check below pins both
-- roots to the result of this mutation.
private def wrongWord (label : String) : Scalar.Num → Option Scalar.Num
  | .narrow 16 a => if label = "width" then some (.narrow 8 a) else none
  | .shl 8 a (.lit 4) => if label = "mask" then some (.mul a (.lit 16)) else none
  | .shr (.lit 255) _ => if label = "arithmetic" then some (.lit 255) else none
  | .zip false 8 a b => if label = "and" then some (.zip true 8 a b) else none
  | _ => none

private def scalarFault (label : String) : Scalar.Path → Option Scalar.Path
  | .guard k c t => return .guard k c (← scalarFault label t)
  | .branch k (.eq a b) t f => return .branch k (.eq (← wrongWord label a) b) t f
  | .returned k (.num a) => return .returned k (.num (← wrongWord label a))
  | _ => none

private def byteFault (skip : Bool) : Loops.Path → Option Loops.Path
  | .branch k c t f => return .branch k c (← byteFault skip t) f
  | .guard k c t => do
    if skip && k.block == 1 && k.pc == 11 then return t
    return .guard k c (← byteFault skip t)
  | .returned k (.num (.scalar op (.load (.put a i _) j) r)) =>
    return .returned k (.num (.scalar op (.load (.put a i (.lit 1)) j) r))
  | _ => none

def Case.alter (c : Case) : Side → Option Side
  | .scalar l t =>
    if decide (c.label = "checked") || decide (c.label = "inferred") then omitGuard (.scalar l t)
    else (scalarFault c.label t).map (.scalar l)
  | .loop l t => (byteFault (decide (c.label = "proved")) t).map (.loop l)
  | _ => none

def Case.answer (c : Case) : Scalar.Answer :=
  match c.actual with
  | .normal n => .returned n
  | .denied => .denied
  | _ => .fault

def Case.symbolic (c : Case) (wire : List Nat) :=
  (Side.recover wire c.claim.name 256).any fun a =>
    (c.alter a).any fun b =>
      decide (a.frozen.run (Scalar.Bounded.inputs c.x) 0 = c.answer ∧
        b.frozen.run (Scalar.Bounded.inputs c.x) 0 = .returned c.wrong ∧
        (a.roots c.claim).entry ≠ (b.roots c.claim).entry)

end Checks.WordCases
