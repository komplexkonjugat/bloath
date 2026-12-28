import Oath.BIR.Generic.SafetyRefusal
import Oath.BIR.Generic.SafetyAuthorization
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

theorem wide_visits (w : World) (input : (loop false).Input s w.memory) :
    Keeps (Wide (loop false).code) (Covered (loop false) targets) (.run s,w) :=
  (root_proof accepted input (fun _ _ visit => inductive_plan accepted input visit)
    (wide_guards accepted input)).keeps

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

def emptyState : State := ⟨0,⟨0,0,fun _ => none⟩,[]⟩

def small (code : Code) (lengths : List Nat) (t : Integer) : FrameCode where
  entry := 0
  layout := ⟨0,List.replicate 6 ⟨t,none,none⟩⟩
  params := []
  lengths := lengths
  code := code

theorem empty_input (code lengths t) :
    (small code lengths t).Input emptyState Multisite.context.memory :=
  ⟨rfl,rfl,(fun _ _ h => nomatch h),(fun _ _ h => nomatch h),fun _ _ h => nomatch h⟩

-- A real back edge revisits a single division with 2, 1, then 0.
def countdown := small (rows 0 [.literal 0 2,.literal 1 1,.jump 1] ++
  rows 1 [.guard (.arithmetic 2 byteTy .div 1 0) .checked,.binary 0 byteTy 6 0 1,.jump 1]) [2,2] byteTy
def division : Batch.Request := ⟨⟨0,1,0⟩,0,.arithmetic 2 byteTy .div 1 0,none,[]⟩
def beginRun : Config := (.run emptyState,Multisite.context)

theorem third_visit :
    Multisite.observe countdown.code beginRun 3 division = some (division.site,true) ∧
    Multisite.observe countdown.code beginRun 6 division = some (division.site,true) ∧
    Multisite.observe countdown.code beginRun 9 division = some (division.site,false) ∧
    ∀ pl, check countdown [division.site] pl = false := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro pl
  obtain ⟨s,w,seen,bad⟩ := Multisite.visit (p := countdown.code) (entry := beginRun)
    (n := 9) (r := division) (valid := false) rfl
  exact unsafe_visit (empty_input _ _ _) (.head _) seen
    (i := {action := .guard division.check .checked}) rfl rfl
    (fun pass => Bool.false_ne_true (bad.mp pass)) pl

def word32 : Integer := ⟨32,false⟩
def nan := FP.f32.nan
def twice := small (rows 0 [.literal 0 nan,.fp (.reg 1) (.binary .f32 16 0 0),
    .fp (.reg 2) (.binary .f32 16 1 0),.fp (.reg 3) (.bitcast .f32 2),
    .literal 4 (nan+2),.binary 3 word32 6 3 4,
    .guard (.arithmetic 5 word32 .div 4 3) .checked,.ret 5]) [7] word32
def afterFirst := write (write emptyState 0 nan) 1 (nan+1)
def afterSecond := write afterFirst 2 (nan+2)
def atDivision := write (write (write afterSecond 3 (nan+2)) 4 (nan+2)) 3 0

-- Two distinct choices are made on consecutive arithmetic writes. The
-- second consumes the first. Its bitcast has to keep the chosen word.
theorem successive :
    WideReachable twice.code beginRun (.run atDivision,Multisite.context) ∧
    word atDivision 1 = some (nan+1) ∧ word atDivision 2 = some (nan+2) ∧
    word atDivision 3 = some 0 := by
  have first : WideReachable twice.code beginRun (.run (write emptyState 0 nan),Multisite.context) :=
    (Multisite.walk_reachable (n := 1) rfl).wide
  have next : WideReachable twice.code beginRun (.run afterFirst,Multisite.context) :=
    first.step (.scalar (i := {action := .fp (.reg 1) (.binary .f32 16 0 0)})
      rfl rfl (a := nan) rfl (Produced.alternative .f32).1)
  have again : WideReachable twice.code beginRun (.run afterSecond,Multisite.context) :=
    next.step (.scalar (i := {action := .fp (.reg 2) (.binary .f32 16 1 0)})
      rfl rfl (a := nan) rfl (Produced.quiet.mpr (by constructor <;> decide : Quiet .f32 (nan+2))))
  exact ⟨WideReachable.append again (Multisite.walk_reachable (n := 3) rfl).wide,rfl,rfl,rfl⟩

def premises := small (rows 0 [.guard (.bufPop 1 0 8) .proved,
    .guard (.arithmetic 2 byteTy .add 1 1) .proved,
    .guard (.load 3 0 2 ⟨8,.owned 2⟩) (.indexMax 1),
    .guard (.arithmetic 4 byteTy .div 1 2) .proved,
    .guard (.arithmetic 5 byteTy .shl 4 2) .proved,
    .guard (.arithmetic 1 byteTy .sub 4 5) .checked,.ret 1]) [6] byteTy

theorem inventory :
    premises.inventory true = [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩] ∧
    premises.inventory false = [⟨0,0,5⟩] ∧ premises.mixed := ⟨rfl,rfl,rfl⟩

def callback := small (rows 0 [.guard division.check .checked,.effect [],.ret 2]) [2] byteTy
def caller : State := ⟨0,⟨0,0,fun _ => some (.word 1)⟩,[]⟩
def reenter : Reply := ⟨.invoke 0 2 caller.frame.get (fun _ => some (.word 0)),Memory.empty.heap,[],[]⟩

theorem callback_refused (pl : Plan) : check callback [⟨0,0,0⟩] pl = false := by
  let w := Multisite.context
  have safe : WideReachable callback.code (.run caller,w) (.run (write caller 2 1),w) :=
    (Multisite.walk_reachable (n := 1) rfl).wide
  have visit := safe.step (Wide.external (i := {action := .effect []}) rfl rfl w reenter)
  exact zero_divisor (p := callback) (s := caller) (w := w)
    ⟨rfl,rfl,(fun _ _ h => nomatch h),(fun _ _ h => nomatch h),fun _ _ h => nomatch h⟩
    (.head _) visit (i := {action := .guard division.check .checked}) rfl rfl rfl pl

end Checks.SafetyPlans
