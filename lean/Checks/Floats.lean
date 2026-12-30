import Checks.Storage
import Oath.BIR.Generic.FloatSteps

/- Run the v33 reader and packet machine on the bit patterns used by
   Blood 0.0.27's interpreter and on rounding boundaries. The expected
   words are literals, including for noncanonical NaNs and negative zero. -/
namespace Checks.Floats
open Oath.BIR.Generic Oath.BIR.Generic.Batch Multisite
set_option backward.match.sparseCases false

def binary (w k x y : Nat) :=
  Scalars.row [.float w,.boolean] (if 21 ≤ k then 1 else 0) [5,2,0,k,0,1] x y 2

def neg (w x : Nat) := Scalars.row [.float w] 0 [4,2,0,2,0] x 0 2

def math (w k x : Nat) :=
  Scalars.row [.float w] 0 [7,2,if w = 32 then 8 else 9,k,0] x 0 2

def cast (a b : V31.Kind) (k x : Nat) := Scalars.row [a,b] 1 [6,2,0,1,k,0] x 0 2

def exceptional : Bool := decide (
  neg 32 0 = some (.word 0x80000000) ∧ neg 64 0xfff0000000000042 = some (.word 0x7ff0000000000042) ∧
  binary 32 16 0x80000000 0x80000000 = some (.word 0x80000000) ∧
  binary 64 17 0x8000000000000000 0 = some (.word 0x8000000000000000) ∧
  binary 32 17 0xbf800000 0xbf800000 = some (.word 0) ∧
  binary 32 18 0 0x7f800000 = some (.word 0x7fc00000) ∧
  binary 32 19 0 0 = some (.word 0x7fc00000) ∧
  binary 64 16 0xfff8000000000042 0 = some (.word 0x7ff8000000000000) ∧
  binary 64 17 0x7ff0000000000000 0x7ff0000000000000 = some (.word 0x7ff8000000000000) ∧
  binary 64 19 0x3ff0000000000000 0x8000000000000000 = some (.word 0xfff0000000000000) ∧
  binary 32 19 0x3f800000 0xff800000 = some (.word 0x80000000))

def rounded : Bool := decide (
  binary 32 16 0x4b800000 0x3f800000 = some (.word 0x4b800000) ∧
  binary 32 16 0x4b800001 0x3f800000 = some (.word 0x4b800002) ∧
  binary 64 16 0x4340000000000001 0x3ff0000000000000 = some (.word 0x4340000000000002) ∧
  binary 32 16 0x007fffff 1 = some (.word 0x00800000) ∧
  binary 64 17 0x0010000000000000 1 = some (.word 0x000fffffffffffff) ∧
  binary 32 18 0x7f7fffff 0x40000000 = some (.word 0x7f800000) ∧
  binary 64 18 0x8000000000000001 0x3fe0000000000000 = some (.word 0x8000000000000000) ∧
  binary 32 19 3 0x40000000 = some (.word 2) ∧
  binary 64 19 0x3ff0000000000000 0x4008000000000000 = some (.word 0x3fd5555555555555))

def predicates (w x y : Nat) :=
  [21,22,23,24,25,26].mapM fun k => do
    let .word bit ← binary w k x y | none
    return bit

def ordered : Bool := decide (
  predicates 32 0 0x80000000 = some [1,0,0,1,0,1] ∧
  predicates 64 0xc008000000000000 0xc000000000000000 = some [0,1,1,1,0,0] ∧
  predicates 32 0x7f800000 0xff800000 = some [0,1,0,0,1,1] ∧
  predicates 32 0x7fc00042 0x7fc00042 = some [0,1,0,0,0,0] ∧
  predicates 64 0 0xfff0000000000042 = some [0,1,0,0,0,0])

def unary : Bool := decide (
  math 32 0 0xbf800000 = some (.word 0x7fc00000) ∧
  math 64 0 0x8000000000000000 = some (.word 0x8000000000000000) ∧
  math 64 0 0x4022000000000000 = some (.word 0x4008000000000000) ∧
  math 64 0 0x4000000000000000 = some (.word 0x3ff6a09e667f3bcd) ∧
  math 32 0 0x40000000 = some (.word 0x3fb504f3) ∧
  math 32 1 0xffa00042 = some (.word 0x7fa00042) ∧
  math 64 2 0xc004000000000000 = some (.word 0xc008000000000000) ∧
  math 32 3 0xbf000000 = some (.word 0x80000000) ∧
  math 64 4 0xc004000000000000 = some (.word 0xc000000000000000) ∧
  math 32 2 0xffa00042 = some (.word 0x7fc00000) ∧
  math 64 3 1 = some (.word 0x3ff0000000000000) ∧
  math 32 4 0xff800000 = some (.word 0xff800000))

-- 2^63 + 2^39 + 1 is just above a binary32 midpoint. Converting
-- through binary64 would round down instead of up.
def conversions : Bool := decide (
  cast (.number ⟨8,true⟩) (.float 32) 3 255 = some (.word 0xbf800000) ∧
  cast (.number ⟨64,true⟩) (.float 64) 3 (2^63) = some (.word 0xc3e0000000000000) ∧
  cast (.number ⟨64,false⟩) (.float 32) 4 (2^64-1) = some (.word 0x5f800000) ∧
  cast (.number ⟨64,false⟩) (.float 32) 4 (2^63+2^39+1) = some (.word 0x5f000001) ∧
  cast (.float 32) (.float 64) 7 0x80000000 = some (.word 0x8000000000000000) ∧
  cast (.float 32) (.float 64) 7 1 = some (.word 0x36a0000000000000) ∧
  cast (.float 32) (.float 64) 7 0xffa00042 = some (.word 0x7ff8000000000000) ∧
  cast (.float 64) (.float 32) 8 0x3ff0000010000000 = some (.word 0x3f800000) ∧
  cast (.float 64) (.float 32) 8 0x3ff0000030000000 = some (.word 0x3f800002) ∧
  cast (.float 64) (.float 32) 8 0x3690000000000000 = some (.word 0) ∧
  cast (.float 64) (.float 32) 8 0x36a8000000000000 = some (.word 2) ∧
  cast (.float 64) (.float 32) 8 0x7fefffffffffffff = some (.word 0x7f800000))

def saturation : Bool := decide (
  cast (.float 64) (.number ⟨8,true⟩) 5 0x4079000000000000 = some (.word 127) ∧
  cast (.float 32) (.number ⟨8,true⟩) 5 0xff800000 = some (.word 128) ∧
  cast (.float 32) (.number ⟨16,false⟩) 6 0x7fc00000 = some (.word 0) ∧
  cast (.float 32) (.number ⟨16,true⟩) 5 0xc0200000 = some (.word 65534) ∧
  cast (.float 64) (.number ⟨32,false⟩) 6 0xbff0000000000000 = some (.word 0) ∧
  cast (.float 64) (.number ⟨32,true⟩) 5 0x41e0000000000000 = some (.word 0x7fffffff) ∧
  cast (.float 64) (.number ⟨64,true⟩) 5 0xfff0000000000000 = some (.word (2^63)) ∧
  cast (.float 64) (.number ⟨64,false⟩) 6 0x7ff0000000000000 = some (.word (2^64-1)))

theorem arithmetic : exceptional = true ∧ rounded = true := by decide +kernel
theorem comparisons : ordered = true := by decide +kernel
theorem math_results : unary = true := by decide +kernel
theorem cast_results : conversions = true ∧ saturation = true := by decide +kernel

-- Run consecutive rows with the same local id checks and absolute
-- span offsets as in a frame. A missing or extra byte fails the read.
def code (layout : V31.Layout) (rows : List (List Nat)) : Code :=
  let bytes := rows.flatten
  let l := {layout with stop := bytes.length}
  let reader := Oath.BIR.Wire.many rows.length (V31.instruction l l.locals)
  match Oath.BIR.Wire.exactRead reader bytes with
  | some parsed => parsed.zipIdx.map fun (r,j) => (⟨0,0,j⟩,r.instruction)
  | none => []

def moves (w : Nat) (signed : Bool) : V31.Layout :=
  {types := [.float w,.number ⟨w,signed⟩],slots := [0],slotKinds := [0],regs := [0,0,0,0,1],
   frame := 0,stop := 0}

def signaling := [0,0,0,0,2,8,194,128,128,253,7,0,0]
def negativeZero := [0,0,0,0,2,9,128,128,128,128,128,128,128,128,128,1,0,0]
def copyReg := [1,3,1,2,0,0,3,1,0,0,0]
def consume := [1,7,0,0,0,1,1,0,35,0,0,1,0,0]

def transport (w : Nat) (signed : Bool) (literal : List Nat) (raw : Nat) : Bool := Id.run do
  let p := code (moves w signed)
    [literal,copyReg,consume,Arrays.loadWhole,(Arrays.takeWhole.set 2 3).set 8 3,
      [0,0,6,4,0,1,9,3,0,0],[0,0,6,3,1,0,9,4,0,0]]
  let some (.run s,u) := walk p (Arrays.start 0 []) 7 | return false
  return p.all (fun (_,i) => i.fields.isEmpty) && u.history.isEmpty &&
    (s.frame.get (.slot 0)).isNone && (s.frame.get (.reg 1)).isNone &&
    [0,2,3,4].all (fun r => word s r == some raw)

def bitPatterns : Bool :=
  [false,true].all fun signed =>
    transport 32 signed signaling 0x7fa00042 && transport 64 signed negativeZero 0x8000000000000000

theorem transport_bits : bitPatterns = true := by decide +kernel

-- Check the linked scalar prefix and the exact words it splats.
def scalarPrefix (data : List Nat) : Bool := Id.run do
  let some b := laneBody data | return false
  let some (.run s,_) := walk b.code (Arrays.start 0 [.word 0x40800000]) 4 | return false
  let some (.lanes .f32 xs) := s.frame.get (.reg 3) | return false
  return decide (word s 1 = some 0x40800000 ∧ word s 2 = some 0x40000000) &&
    xs == List.replicate 8 0x40000000 &&
    (walk b.code (Arrays.start 0 [.word (2^32)]) 2 matches some (.stop _ .unsupported,_))

-- Replace track's widening opcode with narrowing, and separately
-- replace its division with the unsupported remainder operation.
def openTrack (data : List Nat) : Bool :=
  let check := fun (bytes : List Nat) pc => (recordFrame bytes).any fun b =>
    (fetch b.code ⟨0,2,pc⟩).any fun i =>
      let payload := (bytes.drop i.first).take (i.stop-i.first)
      decide (i.action = .effect payload) && i.fields.isEmpty && !V31.supported [] i
  check (data.set 423 8) 2 && check (data.set 487 20) 6

def layout (w kind : Nat) (container : V31.Kind := .array 0 2) : V31.Layout :=
  {Arrays.arrayLayout with types := [.float w,.number ⟨64,false⟩,container,.view 2], slotKinds := [kind]}

def borrowed (container : V31.Kind) := {layout 32 4 container with slots := [3]}
def viewPlace := [0,2,3,2,0,2,0,0,0]
def viewRow := [1,2,1,0] ++ viewPlace ++ [0,34,1] ++ viewPlace ++ [0,0]
def viewLen := [0,0,64,0,0,1,3,2,0,0,0]
def provedRow := (indexRow.set 9 1).set 18 1

def shapes : Bool := decide (
  row Arrays.fillRow (layout 32 0) = some (.fill 2 2 1 32,[]) ∧
  row [0,0,25,2,2,2,1,1,0,0] (layout 64 0) = some (.array 2 (some 64) [1,1],[]) ∧
  row Arrays.storeRow (layout 64 5 (.slice 0)) =
    some (.guard (.store 0 0 1 ⟨64,.loan none⟩) .checked,[⟨8,9,.bounds⟩]) ∧
  row provedRow (layout 64 4) = some (.guard (.load 1 0 0 ⟨64,.slice (some 2)⟩) .proved,
    [⟨9,10,.ownership⟩,⟨18,19,.bounds⟩]) ∧
  row viewRow (borrowed (.array 0 2)) = some (.guard (.load 1 0 0 ⟨32,.slice (some 2)⟩) .checked,
    [⟨12,13,.ownership⟩,⟨24,25,.bounds⟩]) ∧
  row viewLen (borrowed (.slice 0)) = some (.length 0 0 (some ⟨32,.slice none⟩),[]) ∧
  (layout 32 4).input 0 = some (.leaf (.word 32)) ∧
  (layout 64 4).input 2 = some (.slice 64 (some 2)) ∧
  (layout 16 4).input 0 = none ∧ (layout 16 4).input 2 = none)

def owned : Bool := Id.run do
  let p := code (layout 32 0)
    [Arrays.fillRow,Arrays.bindRow,[0,0,4,1,0,2,1,0,0],Arrays.storeRow,provedRow]
  let some (.run s,_) := walk p (.run (Arrays.sample (.word 0) 1 0x7fa00042),context) 5
    | return false
  let some (.owned 32 2 a) := s.frame.get (.slot 0) | return false
  let some (.owned 32 2 original) := s.frame.get (.reg 2) | return false
  return decide (a 0 = 0x7fa00042 ∧ a 1 = 0xffa00042 ∧ original 1 = 0x7fa00042 ∧
    word s 1 = some 0xffa00042)

def loan : Memory := ⟨id,⟨1,.single ⟨16,2,64,0,.sequence⟩,[]⟩,[]⟩

def shared : Bool := Id.run do
  let p := code (layout 64 5) [Arrays.storeRow.set 8 1,[0,0,4,1,0,2,1,0,0],indexRow,Arrays.lenRow]
  let s := Arrays.sample (.loan 0) 1 0x8000000000000000
  let some (.run t,u) := walk p (.run s,{memory := loan}) 4 | return false
  return decide (word t 0 = some 2 ∧ word t 1 = some 0x8000000000000000 ∧ u.memory.heap 16 = 16 ∧
    u.memory.heap 17 = 0x8000000000000000 ∧ u.memory.heap 18 = 18 ∧
    u.memory.region 0 0 .sequence = loan.region 0 0 .sequence)

def views : Bool := Id.run do
  let p := code (borrowed (.slice 0)) [viewRow,viewLen]
  let s := Arrays.sample (.slice 32 [0,0xffa00042]) 1 0
  let some (.run t,_) := walk p (.run s,context) 2 | return false
  let outside := (Control.run (Arrays.sample (.owned 32 2 id) 2 0),context)
  let access := fun bytes => Scalars.run (code (layout 32 0) [bytes]) outside 1
  return decide (word t 0 = some 2 ∧ word t 1 = some 0xffa00042 ∧
    access indexRow = some (.trap 3 none) ∧ access provedRow = some (.gap none) ∧
    access Arrays.storeRow = some (.trap 3 none) ∧ access (Arrays.storeRow.set 8 1) = some (.gap none))

theorem memory : shapes = true ∧ owned = true ∧ shared = true ∧ views = true := by
  repeat' apply And.intro
  all_goals decide +kernel

-- Compare the complete request, excluding just the two final zero
-- offsets. No bounds, arithmetic or ownership span may survive.
def deferred (l : V31.Layout) (bytes : List Nat) : Bool :=
  decide (row bytes l = some (.effect (bytes.take (bytes.length-2)),[]))

def badScalars : Bool :=
  let l := moves 32 false
  let half := moves 16 false
  [signaling.set 10 16,signaling.set 5 9,copyReg.set 3 1,copyReg.set 2 0,
   consume.set 5 0,consume.set 6 0,[0,0,4,0,0,1,1,0,0],[0,0,5,0,0,20,0,1,0,0],
   [0,0,5,0,0,23,0,1,0,0],[0,0,5,4,0,16,0,1,0,0],[0,0,6,0,0,0,7,1,0,0],
   [0,0,6,4,0,1,5,0,0,0],[0,0,7,4,8,2,0,0,0]].all (deferred l) &&
  [[0,0,0,0,2,10,1,0,0],copyReg,consume,Arrays.loadWhole,Arrays.takeWhole,
    [0,0,4,0,0,2,1,0,0],[0,0,6,4,0,1,9,0,0,0]].all (deferred half) &&
  (row [0,0,7,0,8,5,1,0,0] l).isNone && (code l [[0,0,4,0,0,2,5,0,0]]).isEmpty

def badShapes : Bool :=
  let a := layout 32 0
  let v := borrowed (.slice 0)
  let sameSize := {a with types := a.types ++ [.number ⟨32,false⟩],regs := [1,4,2]}
  (row Arrays.storeRow (layout 32 4)).isNone && (row Arrays.storeRow (layout 64 0 (.slice 0))).isNone &&
  deferred sameSize indexRow && deferred sameSize Arrays.storeRow &&
  deferred (layout 16 0) Arrays.fillRow && deferred (layout 16 0) Arrays.storeRow &&
  deferred a [0,0,35,0,1,2,0,0,2,5,1,0,0] &&
  deferred (layout 32 5) Arrays.bindRow && deferred (layout 64 5) Arrays.takeWhole &&
  [indexRow,viewRow.set 7 0,viewRow.set 8 1,viewRow.set 12 1,viewRow.set 23 1,
    [0,0,35] ++ viewPlace ++ [1,0,0]].all (deferred v) &&
  deferred {v with slotKinds := [5]} viewRow && deferred (borrowed (.array 0 2)) viewLen

def badValues : Bool :=
  let invalid := fun op => Storage.unsupported (Arrays.sample (.text []) (2^32) 0) .empty (.fp (.reg 2) op)
  let load := fun t => Action.guard (.load 1 0 0 t) .checked
  let put := fun t => Action.guard (.store 0 0 1 t) .proved
  let fixed := Shape.mk 64 (.loan (some 2))
  let ticket := Arrays.sample (.loan 0) 1 0
  [FP.Op.move .f32 (.slot 0) false,.bitcast .f32 0,.neg .f32 0,.binary .f32 16 1 0,
    .binary .f64 20 1 1,.math .f64 5 1,.math .f32 0 0,.fromInt .f32 ⟨8,true⟩ 0,
    .toInt .f32 ⟨64,false⟩ 0,.convert .f32 .f64 0,.convert .f64 .f64 1].all invalid &&
  Arrays.rejected (.slice 32 [2^32]) 0 0 (load ⟨32,.slice none⟩) &&
  Arrays.rejected (.slice 32 [0]) 0 0 (load ⟨32,.slice (some 2)⟩) &&
  Arrays.rejected (.slice 64 [0]) 0 0 (put ⟨64,.slice none⟩) &&
  Arrays.rejected (.owned 32 2 id) (2^64) 0 (load ⟨32,.owned 2⟩) &&
  Arrays.rejected (.owned 32 2 id) 0 (2^32) (put ⟨32,.owned 2⟩) &&
  Storage.unsupported ticket .empty (load fixed) &&
  Storage.unsupported ticket loan (put ⟨32,.loan (some 2)⟩) &&
  Storage.unsupported ticket loan (load ⟨64,.loan (some 1)⟩) &&
  Storage.unsupported (Arrays.sample (.loan 1) 0 0) loan (put fixed)

theorem malformed : badScalars = true ∧ badShapes = true ∧ badValues = true := by
  repeat' apply And.intro
  all_goals decide +kernel

-- A signed saturation opcode paired with u64 must stay open. Even a
-- reply changing only the index can invalidate the next checked load.
def indexCast (tag : Nat) := [0,0,6,0,0,1,tag,1,0,0]
def accessCode (tag : Nat) := code (layout 32 4 (.slice 0)) [indexCast tag,indexRow]
def nextLoad : Request :=
  ⟨⟨0,0,1⟩,0,.load 1 0 0 ⟨32,.slice none⟩,none,[⟨19,20,.ownership⟩,⟨28,29,.bounds⟩]⟩
def initialState (i : Nat) := Arrays.sample (.slice 32 [0x80000000]) i 0x3f800000
def entry : Config := (.run (initialState 0),context)
def requestBytes := (indexCast 5).take 8
def badCode := accessCode 5

theorem open_guard :
    (fetch badCode ⟨0,0,0⟩).map (fun i => (i.action,i.fields)) = some (.effect requestBytes,[]) ∧
    (fetch badCode nextLoad.site).map (fun i => (i.action,i.fields)) =
      some (.guard nextLoad.check .checked,nextLoad.fields) ∧
    Visited badCode entry nextLoad false ∧ ¬ Authorized badCode [nextLoad] entry := by
  have req : dispatch badCode (.run (initialState 0),context) = Packets.Op.request requestBytes := rfl
  let answer : Reply := ⟨.resume (initialState 1).frame.get,context.memory.heap,[],[]⟩
  have bad : Reachable badCode entry
      (.run (advance (initialState 1)),{context with history := [.interaction ⟨0,0,0⟩ requestBytes []]}) :=
    .step .start (request_step req answer)
  refine ⟨by decide +kernel,by decide +kernel,⟨_,_,⟨bad,rfl⟩,?_⟩,
    request_refuses_next .start req (.head _) rfl⟩
  exact passes_iff.symm

-- With the correct opcode 1.0 becomes index one deterministically.
-- Replacing the guard changes its trap to a proof gap.
theorem converted_index :
    ¬ Authorized (accessCode 6) [nextLoad] entry ∧
    isGap (accessCode 6) entry 2 = some (false,none) ∧
    isGap (rewrite (accessCode 6) [nextLoad.site]) entry 2 = some (true,none) := by
  have miss : Visited (accessCode 6) entry nextLoad false := visit (n := 1) (by decide +kernel)
  exact ⟨refused miss (.head _),by decide +kernel,by decide +kernel⟩

def tests (load : String → IO (List Nat)) : IO Unit := do
  require "scalar float arithmetic, rounding, comparison and math" (exceptional && rounded && ordered && unary)
  require "float bit patterns, transport and numeric casts" (bitPatterns && conversions && saturation)
  require "float slices, arrays, views and loans" (shapes && owned && shared && views)
  require "malformed float instructions, values and ownership" (badScalars && badShapes && badValues)
  require "linked bitcast, square root and splat" (scalarPrefix (← load "lanes"))
  require "linked width and opcode refusals" (openTrack (← load "track"))
  require "open cast and out-of-bounds converted index"
    (deferred (layout 32 4 (.slice 0)) (indexCast 5) &&
      decide (isGap (accessCode 6) entry 2 = some (false,none) ∧
        isGap (rewrite (accessCode 6) [nextLoad.site]) entry 2 = some (true,none)))
  IO.println "Checked generic binary32 and binary64 words, casts, guarded access and refusal"

end Checks.Floats
