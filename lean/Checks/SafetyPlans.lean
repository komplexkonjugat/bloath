import Oath.BIR.Generic.SafetyRefusal
import Checks.Scalars

/- A small loop control. The header has two predecessors. The body
   increments the cursor and subtracts it from a variable bound. Both
   subtraction operands have range [1,255]; only the transported
   difference proves that the subtraction succeeds. -/
namespace Checks.SafetyPlans
open Oath.BIR.Generic Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def byteTy : Integer := ⟨8,false⟩
def layout : Safety.Layout := ⟨2,[byteTy,byteTy,byteTy,byteTy,⟨1,false⟩,byteTy,byteTy,byteTy]⟩

def rows (b : Nat) (ops : List Action) : Code :=
  ops.zipIdx.map fun (act,pc) => (⟨0,b,pc⟩,{action := act})

def loop (overwrite := false) : FrameCode where
  entry := 0
  layout := layout
  params := [(.slot 0,byteTy)]
  lengths := [2,3,7,1]
  code :=
    rows 0 [.literal 0 0,.copy (.slot 1) (.reg 0) false,.jump 1] ++
    rows 1 [.copy (.reg 0) (.slot 1) false,.copy (.reg 1) (.slot 0) false,
      .binary 2 byteTy 23 0 1,.branch 2 2 3] ++
    rows 2 [.copy (.reg 0) (.slot 1) false,.copy (.reg 1) (.slot 0) false,.literal 3 1,
      .guard (.arithmetic 4 byteTy .add 0 3) .checked,
      if overwrite then .literal 0 255 else .copy (.reg 0) (.reg 4) false,
      .guard (.arithmetic 5 byteTy .sub 1 0) .checked,.copy (.slot 1) (.reg 0) false,.jump 1] ++
    rows 3 [.copy (.reg 0) (.slot 1) false,.ret 0]

def targets : List Site := [⟨0,2,3⟩,⟨0,2,5⟩]

def cuts (hi := 255) (related := true) : List Head :=
  [⟨[(.slot 0,⟨0,255⟩)],[]⟩,
   ⟨[(.slot 0,⟨0,255⟩),(.slot 1,⟨0,hi⟩)],[]⟩,
   ⟨[(.slot 0,⟨1,255⟩),(.slot 1,⟨0,254⟩)],if related then [⟨.slot 1,.slot 0,1⟩] else []⟩,
   ⟨[(.slot 0,⟨0,255⟩),(.slot 1,⟨0,255⟩)],[⟨.slot 0,.slot 1,0⟩]⟩]

def ranges (sumHi := 255) : List (List Interval) :=
  [[⟨0,0⟩,⟨0,0⟩],[⟨0,255⟩,⟨0,255⟩,⟨0,1⟩],
   [⟨0,254⟩,⟨1,255⟩,⟨1,1⟩,⟨1,sumHi⟩,⟨1,255⟩,⟨0,254⟩,⟨1,255⟩],[⟨0,255⟩]]

def plan : Plan := ⟨layout,cuts,ranges,targets⟩

def changed (t : Integer) : Plan :=
  {plan with layout := {layout with cells := layout.cells.set 2 t}}

def visit (n : Nat) : Option Site := do
  let (.run s,_) ← Multisite.walk (loop false).code (Scalars.start 0 [2] .frozen) n | none
  return point s

theorem accepted : check (loop false) targets plan = true := by decide +kernel

theorem visits : visit 12 = some ⟨0,2,5⟩ ∧ visit 24 = some ⟨0,2,5⟩ := by decide +kernel

theorem all_visits (input : (loop false).Input s) (w : World) :
    Safe (loop false).code targets (.run s,w) := sound accepted input w

end Checks.SafetyPlans
