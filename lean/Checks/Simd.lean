import Checks.Floats
import Oath.BIR.Generic.Simd

/- Run register-only v33 rows through the reader and dispatcher. Expected
   words and masks are literals, independent of the scalar implementation.
   The complete Library link at the end uses the same function as lanes. -/
namespace Checks.Simd
open Oath.BIR.Generic Oath.BIR.Generic.Batch Multisite
set_option backward.match.sparseCases false

def layout (w n : Nat) : V31.Layout :=
  { types := [.float w,.floatLanes w n,.boolean,.array 2 n,.number ⟨64,false⟩],
    regs := [1,1,1,3,0,4],slots := [1,3],slotKinds := [0,0],frame := 0,stop := 0 }

def splat := [0,0,10,0,1,4,0,0]
def bin (k : Nat) := [0,0,9,if 21 ≤ k then 3 else 2,1,k,0,1,0,0]
def choose := [0,0,105,1,2,1,4,3,3,0,1,0,1,0,0]
def sum := [0,0,105,1,4,1,10,1,0,0,1,0,0]

def state (x y : Datum) (m : Datum := .other []) (raw : Nat := 0) : State :=
  ⟨0,⟨0,0,fun
    | .reg 0 => some x
    | .reg 1 => some y
    | .reg 3 => some m
    | .reg 4 => some (.word raw)
    | _ => none⟩,[]⟩

def run (l : V31.Layout) (rows : List (List Nat)) (s : State) : Option State := do
  let p := Floats.code l rows
  guard (p.all fun (_,i) => i.fields.isEmpty && V31.supported [] i)
  let (.run t,u) ← walk p (.run s,context) rows.length | none
  guard u.history.isEmpty
  return t

def vector (f : FP) (s : State) (r : Nat) : Option (List Nat) := do
  let .lanes g xs ← s.frame.get (.reg r) | none
  guard (f = g)
  return xs

def binary (f : FP) (k : Nat) (xs ys : List Nat) : Option (List Nat) := do
  let t ← run (layout f.width xs.length) [bin k] (state (.lanes f xs) (.lanes f ys))
  if 21 ≤ k then
    let .owned 1 n get ← t.frame.get (.reg 3) | none
    return (List.range n).map get
  vector f t 2

def arithmetic32 : Bool := decide (
  binary .f32 16 [0x4b800000,0x4b800001,0x80000000,0x007fffff] [0x3f800000,0x3f800000,0x80000000,1] =
    some [0x4b800000,0x4b800002,0x80000000,0x00800000] ∧
  binary .f32 17 [0x40800000,0x3f800000,0xffa00042] [0x3f800000,0x40800000,0] =
    some [0x40400000,0xc0400000,0x7fc00000] ∧
  binary .f32 18 [0,0x7f7fffff,0x80000000] [0x7f800000,0x40000000,0xbf800000] =
    some [0x7fc00000,0x7f800000,0] ∧
  binary .f32 19 [3,0,0x3f800000,0x3f800000] [0x40000000,0,0x80000000,0x40400000] =
    some [2,0x7fc00000,0xff800000,0x3eaaaaab])

def arithmetic64 : Bool := decide (
  binary .f64 16 [0x4340000000000001,0xfff0000000000042] [0x3ff0000000000000,0] =
    some [0x4340000000000002,0x7ff8000000000000] ∧
  binary .f64 17 [0x0010000000000000,0x8000000000000000] [1,0] =
    some [0x000fffffffffffff,0x8000000000000000] ∧
  binary .f64 18 [0x8000000000000001,0xc000000000000000] [0x3fe0000000000000,0x4008000000000000] =
    some [0x8000000000000000,0xc018000000000000] ∧
  binary .f64 19 [0x3ff0000000000000,0x7ff0000000000000] [0x4008000000000000,0x7ff0000000000000] =
    some [0x3fd5555555555555,0x7ff8000000000000])

theorem arithmetic : arithmetic32 = true ∧ arithmetic64 = true := by decide +kernel

-- Columns: equal zeros, unordered, less, greater. In the first row
-- even the payloads of the two NaNs agree. Only Ne accepts that lane.
def comparisons (f : FP) (xs ys : List Nat) : Bool :=
  decide ([21,22,23,24,25,26].mapM (fun k => binary f k xs ys) =
    some [[1,0,0,0],[0,1,1,1],[0,0,1,0],[1,0,1,0],[0,0,0,1],[1,0,0,1]])

def masks : Bool :=
  comparisons .f32 [0,0x7fc00042,0xff800000,1] [0x80000000,0x7fc00042,0,0] &&
  comparisons .f64 [0x8000000000000000,0,0xc008000000000000,0x7ff0000000000000]
    [0,0xfff0000000000042,0xc000000000000000,0x3ff0000000000000]

-- Save the Gt mask to an ordinary array slot, overwrite its register
-- with Lt, reload the saved array, and select. A false lane copies the
-- original NaN or negative zero without canonicalizing either word.
def selection : Bool := Id.run do
  let x := Datum.lanes .f32 [0x40000000,0,1,0]
  let y := Datum.lanes .f32 [0x3f800000,0xffa00042,0,0x80000000]
  let save := [0,0,35,1,0,3,0,0]
  let load := [1,2,3,0,1,0,0,34,3,1,0,0,0]
  let some t := run (layout 32 4) [bin 25,save,bin 23,load,choose] (state x y) | return false
  let some (.owned 1 4 mask) := t.frame.get (.slot 1) | return false
  let a := Datum.lanes .f64 [0xfff0000000000042,0]
  let b := Datum.lanes .f64 [0,0x8000000000000000]
  let some u := run (layout 64 2) [choose] (state a b (.slice 1 [1,0])) | return false
  return decide ((List.range 4).map mask = [1,0,1,0] ∧
    vector .f32 t 2 = some [0x40000000,0xffa00042,1,0x80000000] ∧
    vector .f64 u 2 = some [0xfff0000000000042,0x8000000000000000])

theorem mask_select : masks = true ∧ selection = true := by decide +kernel

def reduce (f : FP) (xs : List Nat) : Option Nat := do
  let t ← run (layout f.width xs.length) [sum] (state (.lanes f xs) (.other []))
  word t 4

-- At the precision boundary (big + 1) - big rounds to zero. Reversing
-- the order of the last two lanes gives one. A zero seed would change
-- an all-negative-zero sum and would quiet a singleton signaling NaN.
def reductions : Bool := decide (
  reduce .f32 [0x4b800000,0x3f800000,0xcb800000] = some 0 ∧
  reduce .f32 [0x4b800000,0xcb800000,0x3f800000] = some 0x3f800000 ∧
  reduce .f64 [0x4340000000000000,0x3ff0000000000000,0xc340000000000000] = some 0 ∧
  reduce .f64 [0x4340000000000000,0xc340000000000000,0x3ff0000000000000] = some 0x3ff0000000000000 ∧
  reduce .f32 [0x80000000,0x80000000] = some 0x80000000 ∧
  reduce .f64 [0xfff0000000000042] = some 0xfff0000000000042 ∧
  reduce .f32 [0x7f800000,0xff800000] = some 0x7fc00000 ∧
  reduce .f64 [0xfff0000000000042,0] = some 0x7ff8000000000000)

theorem reduction_order : reductions = true := by decide +kernel

def transport (f : FP) (n raw : Nat) : Bool := Id.run do
  let l := layout f.width n
  let p := Floats.code l [splat,Floats.copyReg,Floats.consume,Arrays.loadWhole,
    (Arrays.takeWhole.set 2 1).set 8 1]
  let some (.run s,w) := walk p (.run (state (.other []) (.other []) (.other []) raw),context) 3
    | return false
  let some (.lanes g saved) := s.frame.get (.slot 0) | return false
  let some (.run t,u) := walk p (.run s,w) 2 | return false
  return p.all (fun (_,i) => i.fields.isEmpty && (i.action matches .simd ..)) &&
    (s.frame.get (.reg 1)).isNone && (t.frame.get (.slot 0)).isNone && u.history.isEmpty &&
    decide (g = f ∧ saved = List.replicate n raw) && [0,1,2].all fun r => vector f t r == some saved

theorem transport_bits : transport .f32 64 0xffa00042 = true ∧
    transport .f64 1 0x8000000000000000 = true := by decide +kernel

-- Every parsed refusal retains the complete opcode and ownership row.
-- An invalid local ID or an unknown wire discriminant fails the reader.
def badShapes : Bool :=
  let l := layout 32 2
  let integer := {l with types := [.number ⟨32,false⟩,.lanes ⟨32,false⟩ 2,.boolean,.array 2 2]}
  let badMask := fun elem n => {l with types := l.types.set 3 (.array elem n)}
  let mismatch := {l with types := l.types ++ [.floatLanes 32 2],regs := l.regs.set 1 5}
  [layout 32 0,layout 64 65,layout 16 2,integer].all (fun ty =>
    [splat,bin 18,bin 25,choose,sum,Floats.copyReg,Floats.consume,Arrays.loadWhole,Arrays.takeWhole].all
      (Floats.deferred ty)) &&
  [badMask 0 2,badMask 2 1,badMask 2 3].all (fun ty =>
    Floats.deferred ty (bin 25) && Floats.deferred ty choose) &&
  [bin 16,bin 21,choose,Floats.copyReg].all (Floats.deferred mismatch) &&
  [splat.set 5 0,(bin 18).set 3 3,(bin 25).set 3 2,choose.set 8 0,sum.set 4 2,
    Floats.copyReg.set 3 1,Floats.consume.set 5 0,Arrays.loadWhole.set 2 1,Arrays.takeWhole.set 4 1].all
      (Floats.deferred l) &&
  [splat.set 5 6,choose.set 5 5,choose.set 6 22,(bin 16).set 5 40].all fun bytes =>
    (Floats.code l [bytes]).isEmpty

def badOps : Bool :=
  let l := layout 32 2
  let load := [0,0,105,1,2,1,0,1,5,1,0,0,1,0,0]
  let store := [0,0,105,0,1,2,2,5,0,1,0,0,1,0,0]
  let indexed := [0,0,11,4,1,0,5,0,0,0]
  let placed := choose.take 11 ++ [1,0,0,1,0,0]
  let bounded := sum.take 10 ++ [2,1,0,0]
  [0,12,13,14,15,20,32,33,34,35].all (fun k => Floats.deferred l (bin k)) &&
  [load,store,indexed,indexed.set 7 1,placed,bounded,choose.set 12 0,sum.set 10 0,
    choose.set 6 5,choose.set 6 7,sum.set 6 3,
    [0,0,105,1,2,1,4,2,3,0,0,1,0,0],[0,0,105,1,4,1,10,2,0,1,0,1,0,0],
    [1,3,0,2,4,0,10,0,1,4,0,0]].all (Floats.deferred l)

def requested (l : V31.Layout) (bytes : List Nat) (s : State) : Bool := Id.run do
  let p := Floats.code l [bytes]
  let some i := fetch p (point s) | return false
  let .simd _ _ _ raw := i.action | return false
  let .request payload := dispatch p (.run s,context) | return false
  return i.fields.isEmpty && raw == bytes.take (bytes.length-2) && payload == raw

def badValues : Bool :=
  let bad := requested (layout 32 2)
  let x := Datum.lanes .f32 [0,1]
  let zero := Datum.owned 1 2 (fun _ => 0)
  let huge := Datum.lanes .f32 [0,2^32]
  [Datum.word 1,.lanes .f64 [0,1],.lanes .f32 [0],.lanes .f32 [0,1,2],huge].all (fun v =>
    bad (bin 16) (state x v) && bad (bin 21) (state v x) && bad sum (state v x) &&
    bad choose (state v x zero) && bad Floats.copyReg (state v x)) &&
  [Datum.lanes .f32 [0,1],.owned 1 1 id,.owned 8 2 id,.owned 1 2 (fun i => 2*i),
    .slice 1 [0,2],.slice 1 [1],.slice 32 [0,1]].all (fun m => bad choose (state x x m)) &&
  bad splat (state x x zero (2^32)) && bad Floats.consume (state x huge) &&
  bad Arrays.loadWhole (Arrays.sample huge 0 0) && bad Arrays.takeWhole (Arrays.sample huge 0 0) &&
  requested (layout 64 2) sum (state (.lanes .f64 [2^64,0]) x)

theorem malformed : badShapes = true ∧ badOps = true ∧ badValues = true := by
  repeat' apply And.intro
  all_goals decide +kernel

-- The original index is in bounds. A checked LaneOp, a non-Boolean
-- mask or an oversized word in the unselected vector opens a request
-- immediately before that load. The reply need not preserve the index.
def beforeLoad (mode : Nat) := ((choose.set 9 4).set 10 5).set 12 mode
def payload (mode : Nat) := (beforeLoad mode).take 13
def guardCode (mode : Nat) :=
  let l := layout 32 2
  let ty := {l with types := l.types ++ [.slice 0],slots := [5],slotKinds := [4],regs := [4,0,1,3,1,1]}
  Floats.code ty [beforeLoad mode,indexRow]

def nextLoad : Request :=
  ⟨⟨0,0,1⟩,0,.load 1 0 0 ⟨32,.slice none⟩,none,[⟨24,25,.ownership⟩,⟨33,34,.bounds⟩]⟩

def initial (bit raw : Nat) : State :=
  ⟨0,⟨0,0,fun
    | .slot 0 => some (.slice 32 [0])
    | .reg 0 => some (.word 0)
    | .reg 3 => some (.owned 1 2 (fun _ => bit))
    | .reg 4 => some (.lanes .f32 [0,raw])
    | .reg 5 => some (.lanes .f32 [0,1])
    | _ => none⟩,[]⟩

def entry (bit raw : Nat) : Config := (.run (initial bit raw),context)
def nextGuard (mode : Nat) :=
  (fetch (guardCode mode) nextLoad.site).map (fun i => (i.action,i.fields)) =
    some (.guard nextLoad.check .checked,nextLoad.fields)

theorem open_guard :
    (fetch (guardCode 0) ⟨0,0,0⟩).map (fun i => (i.action,i.fields)) = some (.effect (payload 0),[]) ∧
    (fetch (guardCode 1) ⟨0,0,0⟩).map (fun i => (i.action,i.fields)) =
      some (.simd (.reg 2) ⟨.f32,2⟩ (.select 3 4 5) (payload 1),[]) ∧
    nextGuard 0 ∧ nextGuard 1 ∧ Visited (guardCode 1) (entry 0 1) nextLoad true ∧
    ¬ Authorized (guardCode 0) [nextLoad] (entry 0 1) ∧
    ¬ Authorized (guardCode 1) [nextLoad] (entry 2 1) ∧
    ¬ Authorized (guardCode 1) [nextLoad] (entry 0 (2^32)) := by
  have checked : dispatch (guardCode 0) (.run (initial 0 1),context) = Packets.Op.request (payload 0) := rfl
  have mask : dispatch (guardCode 1) (.run (initial 2 1),context) = Packets.Op.request (payload 1) := rfl
  have lane : dispatch (guardCode 1) (.run (initial 0 (2^32)),context) = Packets.Op.request (payload 1) := rfl
  exact ⟨by decide +kernel,by decide +kernel,by unfold nextGuard; decide +kernel,
    by unfold nextGuard; decide +kernel,visit (n := 1) (by decide +kernel),
    request_refuses_next .start checked (.head _) rfl,request_refuses_next .start mask (.head _) rfl,
    request_refuses_next .start lane (.head _) rfl⟩

-- Blood 0.0.27 Library entry f(n: u32) -> u32 from the floating SIMD
-- safety test. The complete link contains exactly the existing type
-- table and frame, separated by the intervening v33 tables.
def fragment (bytes : List Nat) : Bool :=
  (laneBody bytes).any fun b =>
    let result := fun n => Scalars.run b.code (Arrays.start 0 [.word n]) 18
    decide (result 0x40800000 = some (.word 0x42000000) ∧ result 0xbf800000 = some (.word 0x7fc00000))

def linked (bytes frame : List Nat) : Bool :=
  decide ((bytes.drop 101).take 13 ++ (bytes.drop 124).take 495 = frame ∧
    Scalars.linked bytes [0x40800000] 18 = some (.word 0x42000000) ∧
    Scalars.linked bytes [0x3e800000] 18 = some (.word 0x40800000) ∧
    Scalars.linked bytes [0x80000000] 18 = some (.word 0x80000000) ∧
    Scalars.linked bytes [0xbf800000] 18 = some (.word 0x7fc00000))

def openLink (bytes : List Nat) : Bool :=
  let changed := fun index tag pc =>
    let b := bytes.set index tag
    (V31.decode b).any fun m => (fetch m.code ⟨m.entry,0,pc⟩).any fun i =>
      let raw := (b.drop i.first).take (i.stop-i.first)
      decide (i.action = .effect raw ∧ i.fields = []) && (Scalars.linked b [0x40800000] 18).isNone
  -- FloatRem, short mask type, checked Select, checked ReduceAdd.
  changed 415 20 7 && changed 113 4 11 && changed 509 0 14 && changed 523 0 15

def tests (load : String → IO (List Nat)) : IO Unit := do
  require "SIMD arithmetic, masks and selection" (arithmetic32 && arithmetic64 && masks && selection)
  require "SIMD left fold and whole-vector transfers"
    (reductions && transport .f32 64 0xffa00042 && transport .f64 1 0x8000000000000000)
  require "SIMD operands, wire rows and trailing checked load"
    (badShapes && badOps && badValues && observe (guardCode 1) (entry 0 1) 1 nextLoad == some (nextLoad.site,true))
  let frame ← load "lanes"
  let bytes ← load "simd"
  require "linked register SIMD and mutations" (fragment frame && linked bytes frame && openLink bytes)
  IO.println "Checked generic register SIMD, Boolean masks, selection, ordered sums and refusal"

end Checks.Simd
