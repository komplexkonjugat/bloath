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
def layout : Safety.Layout :=
  ⟨2,[byteTy,byteTy,byteTy,byteTy,⟨1,false⟩,byteTy,byteTy,byteTy].map (⟨·,none,none⟩)⟩

def rows (b : Nat) (ops : List Action) : Code :=
  ops.zipIdx.map fun (act,pc) => (⟨0,b,pc⟩,{action := act})

def loop (overwrite := false) : FrameCode where
  entry := 0
  layout := layout
  params := [(.slot 0,⟨byteTy,none,none⟩)]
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
  [⟨[(.slot 0,⟨0,255⟩)],[],[]⟩,
   ⟨[(.slot 0,⟨0,255⟩),(.slot 1,⟨0,hi⟩)],[],[]⟩,
   ⟨[(.slot 0,⟨1,255⟩),(.slot 1,⟨0,254⟩)],if related then [⟨.slot 1,.slot 0,1⟩] else [],[]⟩,
   ⟨[(.slot 0,⟨0,255⟩),(.slot 1,⟨0,255⟩)],[⟨.slot 0,.slot 1,0⟩],[]⟩]

def ranges (sumHi := 255) : List (List Interval) :=
  [[⟨0,0⟩,⟨0,0⟩],[⟨0,255⟩,⟨0,255⟩,⟨0,1⟩],
   [⟨0,254⟩,⟨1,255⟩,⟨1,1⟩,⟨1,sumHi⟩,⟨1,255⟩,⟨0,254⟩,⟨1,255⟩],[⟨0,255⟩]]

def plan : Plan := ⟨layout,cuts,ranges,targets,false⟩

def changed (t : Integer) : Plan :=
  {plan with layout := {layout with cells := layout.cells.set 2 ⟨t,none,none⟩}}

def visit (n : Nat) : Option Site := do
  let (.run s,_) ← Multisite.walk (loop false).code (Scalars.start 0 [2] .frozen) n | none
  return point s

theorem accepted : check (loop false) targets plan = true := by decide +kernel

theorem visits : visit 12 = some ⟨0,2,5⟩ ∧ visit 24 = some ⟨0,2,5⟩ := by decide +kernel

theorem all_visits (w : World) (input : (loop false).Input s w.memory) :
    Safe (loop false).code targets (.run s,w) := sound accepted input

-- Both buffers have the same interval. Only the length read from slot 0
-- establishes a bound there. The body admits an intervening operation
-- so the refusal suite can check what survives a mutation or a move.
def sizeTy : Integer := ⟨64,false⟩
def bufferTy : CellType := ⟨byteTy,some (.buf 8 false),none⟩
def sizes := full sizeTy
def byteRange := full byteTy
def zero : Interval := ⟨0,0⟩
def buf : Object := ⟨.buf 8 false,sizes⟩
def bufferLayout : Safety.Layout :=
  ⟨3,[bufferTy,bufferTy,⟨sizeTy,none,none⟩,⟨sizeTy,none,none⟩,⟨sizeTy,none,none⟩,⟨⟨1,false⟩,none,none⟩,
      ⟨byteTy,none,none⟩,⟨sizeTy,none,none⟩,bufferTy]⟩

def memory (change : Action) (slot := 0) : FrameCode where
  entry := 0
  layout := bufferLayout
  params := [(.slot 0,bufferTy),(.slot 1,bufferTy),(.slot 2,⟨sizeTy,none,none⟩)]
  lengths := [3,4,1]
  code :=
    rows 0 [.copy (.reg 0) (.slot 2) false,.bufLen 1 0 (.word 8),
      .binary 2 sizeTy 23 0 1,.branch 2 1 2] ++
    rows 1 [.copy (.reg 0) (.slot 2) false,.literal 4 0,change,
      .guard (.bufGet 3 slot 0 8) .checked,.ret 3] ++
    rows 2 [.literal 3 0,.ret 3]

def indexSites : List Site := [⟨0,1,3⟩]
def bufferPlan (result : Interval) (gap := 1) : Plan :=
  let objects : List (Oath.BIR.Loc × Object) := [(.slot 0,buf),(.slot 1,buf)]
  let head : Head := ⟨[(.slot 2,sizes)],[],objects⟩
  let body := {head with differences := [⟨.slot 2,.slot 0,gap⟩]}
  ⟨bufferLayout,[head,body,⟨[],[],[]⟩],
    [[sizes,sizes,⟨0,1⟩],[sizes,zero,result,byteRange],[zero]],indexSites,false⟩

def keepLength := Action.bufLen 1 1 (.word 8)

theorem live_index :
    check (memory keepLength) indexSites (bufferPlan sizes) = true ∧
    check (memory (.resize (.truncate 1 4 8))) indexSites (bufferPlan zero) = true := by
  decide +kernel

open Multisite in
def ownedLayout := {vecLayout with slotKinds := [0]}

open Multisite in
theorem resize_rows :
    row [0,0,52,0,1,0,2,0,0] ownedLayout = some (.resize (.filled 0 1 2 8),[]) ∧
    row ([0,0,56] ++ vecField ++ [2,0,0]) ownedLayout = some (.resize (.push 0 2 8),[]) ∧
    row ([0,0,57,2] ++ vecField ++ [0,0,0]) ownedLayout =
      some (.guard (.bufPop 2 0 8) .checked,[⟨9,10,.bounds⟩]) ∧
    row ([0,0,58] ++ vecField ++ [1,0,0]) ownedLayout = some (.resize (.truncate 0 1 8),[]) := by
  decide +kernel

-- v31 CopyReg (Inspect r4) followed by Copy r5 r4. The destination
-- names a vector type, while MakeTuple produced a fixed-size array.
def arrayLayout (w n : Nat) : V31.Layout :=
  {types := [.unit,.float w,.array 1 n,.floatLanes w 4],regs := [1,1,1,1,2,3,1],
    slots := [],frame := 0,stop := 0}

def arrayCopy := [1,3,5,0,4,0,3,5,4,0,0]

open Multisite in
theorem array_rows :
    row arrayCopy (arrayLayout 32 4) =
      some (.simd (.reg 5) ⟨.f32,4⟩ (.fromArray 4) (arrayCopy.take 9),[]) ∧
    row arrayCopy (arrayLayout 64 4) =
      some (.simd (.reg 5) ⟨.f64,4⟩ (.fromArray 4) (arrayCopy.take 9),[]) := by
  decide +kernel

open Multisite in
theorem float_buffers :
    let l := {ownedLayout with types := vecTypes.set 0 (.float 32)}
    let r := {ownedLayout with types := vecTypes.set 0 (.float 64)}
    row vecGet l = some (.guard (.bufGet 2 0 1 32) .checked,[⟨12,13,.bounds⟩]) ∧
    row vecSet l = some (.guard (.bufSet 0 1 2 32) .checked,[⟨11,12,.bounds⟩]) ∧
    row vecGet r = some (.guard (.bufGet 2 0 1 64) .checked,[⟨12,13,.bounds⟩]) ∧
    row vecSet r = some (.guard (.bufSet 0 1 2 64) .checked,[⟨11,12,.bounds⟩]) := by
  decide +kernel

end Checks.SafetyPlans
