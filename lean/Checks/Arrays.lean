import Checks.Scalars
import Oath.BIR.Generic.Arrays

/- Run the linked code, including the two-word leaf reached by the slice
   fixtures and the unary callees in split and bisect. The only reply to an open
   request is an invocation with the operands of that exact call row.
   Each callee produces its own result via the ordinary return packet. -/
namespace Checks.Arrays
open Oath.BIR.Generic
set_option backward.match.sparseCases false

def start (id : Nat) (args : List Datum) : Config :=
  let slots : Values := fun | .slot i => V31.nth args i | _ => none
  (.run ⟨id,⟨0,0,slots⟩,[]⟩,Scalars.contract)

def invoke (link : V31.Module) (s : State) (w : World) (bytes : List Nat) : Option Reply := do
  let caller ← link.frames.find? (·.fn.id == s.id)
  let block ← V31.nth caller.fn.blocks s.frame.block
  let row ← V31.nth block.rows s.frame.pc
  if let .Call d id [.value x 0] := row.op then
    let callee ← link.frames.find? (·.fn.id == id)
    let [u] := callee.fn.params | none
    guard (u.convention == 0 && V31.nth link.types u.ty == some (.number ⟨64,true⟩) &&
      V31.nth caller.fn.regs x == some u.ty && V31.nth caller.fn.regs d == some callee.fn.result)
    let width := if u.ty = callee.fn.result then 64 else 0
    guard (width = 64 ∨ V31.nth link.types callee.fn.result = some (.tuple [u.ty,u.ty]))
    guard (row.instruction.action = .direct d width id 1 bytes)
    let a ← operand s 64 x
    let args : Values := fun loc => if loc = .slot u.slot then some (.word a) else none
    return ⟨.invoke id d s.frame.get args,w.memory.heap,[],[]⟩
  let .Call d id [.value x 0,.value y 0] := row.op | none
  guard (row.instruction.action = .direct d 32 id 2 bytes)
  let leaf ← link.frames.find? (·.fn.id == id)
  let [u,v] := leaf.fn.params | none
  let wordType := fun ty => V31.nth link.types ty == some (.number ⟨32,false⟩)
  guard (u.slot != v.slot && u.convention == 0 && v.convention == 0 &&
    wordType u.ty && wordType v.ty && wordType leaf.fn.result &&
    V31.nth caller.fn.regs x == some u.ty && V31.nth caller.fn.regs y == some v.ty &&
    V31.nth caller.fn.regs d == some leaf.fn.result)
  let a ← operand s 32 x
  let b ← operand s 32 y
  let args : Values := fun
    | .slot j => if j = u.slot then some (.word a) else if j = v.slot then some (.word b) else none
    | _ => none
  return ⟨.invoke id d s.frame.get args,w.memory.heap,[],[]⟩

def answer (link : V31.Module) (s : State) (w : World) :
    (op : Packets.Op (.run s)) → Option (Packets.Answer op)
  | .tick .. => some ()
  | .request bytes => invoke link s w bytes
  | .assign .. | .interrupt _ => none

def drive (link : V31.Module) (p : Code) : Nat → Config → Option Config
  | 0,c => some c
  | _+1,(.stop s e,w) => some (.stop s e,w)
  | n+1,(.run s,w) => do
    let op := dispatch p (.run s,w)
    let r ← answer link s w op
    drive link p n (Packets.machine.next (i := (.run s,w)) op r)

theorem drive_reached (path : Reachable p entry c) (h : drive link p n c = some j) :
    Reachable p entry j := by
  induction n generalizing c with
  | zero => cases h; exact path
  | succ n ih =>
    obtain ⟨ctl,w⟩ := c
    cases ctl with
    | stop => cases h; exact path
    | run s =>
      rw [drive] at h
      obtain ⟨r,_,next⟩ := Option.bind_eq_some_iff.mp h
      exact ih (.step path ⟨r,rfl⟩) next

def run (link : V31.Module) (args : List Datum) (n : Nat) : Option Scalars.Answer := do
  let image := link.image
  let last ← drive link image.code n (start image.entry args)
  Scalars.run image.code last 0

def linked (bytes : List Nat) (args : List Datum) (n : Nat) :=
  (V31.decodeModule bytes).bind fun link => run link args n

def Executes (bytes : List Nat) (args : List Datum) (result : Scalars.Answer) :=
  ∃ image, V31.decode bytes = some image ∧
    ∃ s w, Reachable image.code (start image.entry args) (.stop s result.exit,w)

theorem linked_reached (h : linked bytes args n = some result) : Executes bytes args result := by
  obtain ⟨link,decoded,seen⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨last,path,observed⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨s,w,fin⟩ := Scalars.reached observed
  refine ⟨link.image,Option.map_eq_some_iff.mpr ⟨link,decoded,rfl⟩,s,w,?_⟩
  have append {j} (tail : Reachable link.image.code last j) :
      Reachable link.image.code (start link.entry args) j := by
    induction tail with
    | start => exact drive_reached .start path
    | step _ op ih => exact .step ih op
  exact append fin

def unsupported (bytes : List Nat) (args : List Datum) : Bool :=
  (V31.decodeModule bytes).any fun link =>
    drive link link.image.code 32 (start link.entry args) matches some (.stop _ .unsupported,_)

-- A real, discarded LoadPlace. A maximum adds a byte to both copies
-- of Index and two bytes to the length of the containing BirFrame.
def atTwo (bytes : List Nat) := bytes.set 228 2

def bounded (bytes : List Nat) (max : Nat) :=
  let b := atTwo bytes
  (b.take 240 ++ [2,max] ++ (b.drop 241).take 9 ++ [2,max] ++ b.drop 251).set 120 206

def proved (bytes : List Nat) := ((atTwo bytes).set 240 1).set 250 1

-- Change the following whole-slot assignment to xs[r0] = r1.
def writeView (bytes : List Nat) :=
  (bytes.take 257 ++ [0,1,2,0,1,0] ++ bytes.drop 259).set 120 208

def staticArgs (i : Nat) : List Datum := [.slice 32 [8,5],.word i,.slice 32 [9,5],.word 17]

def arrayLayout : V31.Layout :=
  {types := [.number ⟨8,false⟩,.number ⟨64,false⟩,.array 0 2],
    regs := [1,0,2],slots := [2],slotKinds := [0],frame := 0,stop := 0}

def sliceLayout := {arrayLayout with types := arrayLayout.types.set 2 (.slice 0)}
def storeRow := [0,0,35,0,1,2,0,0,0,1,0,0]
def bindRow := [0,0,35,0,0,2,0,0]
def loadWhole := [1,2,2,0,0,0,0,34,2,0,0,0,0]
def takeWhole := [1,1,2,0,0,0,0,37,2,0,0,0]
def fillRow := [0,0,26,2,0,2,1,0,0]
def lenRow := [0,0,64,0,0,0,0,0]

open Multisite in
theorem rows :
    row fillRow arrayLayout = some (.fill 2 2 1 8,[]) ∧
    row storeRow arrayLayout = some (.guard (.store 0 0 1 bytes2) .checked,[⟨8,9,.bounds⟩]) ∧
    row indexRow {arrayLayout with slotKinds := [4]} =
      some (.guard (.load 1 0 0 ⟨8,.slice (some 2)⟩) .checked,[⟨9,10,.ownership⟩,⟨18,19,.bounds⟩]) ∧
    row lenRow sliceLayout = some (.length 0 0 (some ⟨8,.slice none⟩),[]) ∧
    row lenRow arrayLayout = some (.length 0 0 (some bytes2),[]) := by decide +kernel

-- Both copies and element stores go through the wire reader. A refused
-- write has no row, whereas a deferred one retains its exact payload.
open Multisite in
def slotWrites : Bool :=
  ([0,1,2,3].all fun k =>
    let l := {sliceLayout with slotKinds := [k]}
    decide (row bindRow l = some (.copy (.slot 0) (.reg 2) false,[]) ∧ row storeRow l = none)) &&
  ([(arrayLayout,some 2),(sliceLayout,none)].all fun (l,extent) =>
    let borrowed := {l with slotKinds := [4]}
    let shared := {l with slotKinds := [5]}
    let shape : Shape := ⟨8,.loan extent⟩
    decide (row bindRow borrowed = none ∧ row storeRow borrowed = none ∧
      row bindRow shared = some (.effect (bindRow.take 6),[]) ∧
      row storeRow shared = some (.guard (.store 0 0 1 shape) .checked,[⟨8,9,.bounds⟩]) ∧
      row indexRow shared = some (.guard (.load 1 0 0 shape) .checked,
        [⟨9,10,.ownership⟩,⟨18,19,.bounds⟩]) ∧ row lenRow shared = some (.length 0 0 (some shape),[])) &&
    [loadWhole,takeWhole].all (fun bytes => openRow bytes shared))

theorem slot_writes : slotWrites = true := by decide +kernel

open Multisite in
theorem malformed :
    row storeRow sliceLayout = none ∧ row storeRow {arrayLayout with slotKinds := [4]} = none ∧
    openRow (fillRow.set 5 3) arrayLayout ∧ openRow (fillRow.set 6 0) arrayLayout ∧
    openRow (storeRow.set 9 0) arrayLayout ∧ openRow (lenRow.set 3 1) sliceLayout ∧
    openRow indexRow {sliceLayout with regs := [1,1,2]} ∧
    openRow (indexRow.set 7 1) arrayLayout ∧ openRow (indexRow.set 9 1) sliceLayout := by
  repeat' apply And.intro
  all_goals decide +kernel

def sample (v : Datum) (i x : Nat) : State :=
  ⟨0,⟨0,0,fun
    | .slot 0 => some v
    | .reg 0 => some (.word i)
    | .reg 1 => some (.word x)
    | _ => none⟩,[]⟩

def rejected (v : Datum) (i x : Nat) (a : Action) : Bool :=
  execute [] .contract (sample v i x) .empty {action := a} matches .tick (.stop _ .unsupported) _

def invalid : Bool :=
  let owned := Datum.owned 8 2 (fun _ => 0)
  let slice := Datum.slice 8 [2,3]
  let shape := Shape.mk 8 (.slice none)
  let load := fun t => Action.guard (.load 2 0 0 t) .checked
  let store := fun t => Action.guard (.store 0 0 1 t) .checked
  rejected owned 0 256 (.fill 2 2 1 8) &&
  rejected owned 0 256 (store Multisite.bytes2) &&
  rejected owned (2^64) 1 (load Multisite.bytes2) &&
  rejected owned (2^64) 1 (store Multisite.bytes2) &&
  rejected owned 0 1 (load ⟨8,.owned 1⟩) && rejected owned 0 1 (store ⟨16,.owned 2⟩) &&
  rejected (.owned 8 2 (fun _ => 256)) 0 1 (load Multisite.bytes2) &&
  rejected slice 0 1 (store shape) && rejected slice 0 1 (store Multisite.bytes2) &&
  rejected slice 0 1 (store ⟨8,.loan⟩) && rejected slice 0 1 (load ⟨8,.slice (some 1)⟩) &&
  rejected slice 0 1 (.length 2 0 (some ⟨16,.slice none⟩)) &&
  rejected (.slice 8 [256]) 0 1 (load shape) && rejected slice (2^64) 1 (load shape)

-- The same register is overwritten between two reads of a live view.
def stale (b : Oath.BIR.Bounds) : Option Scalars.Answer :=
  let c := Check.load 2 0 0 ⟨8,.slice none⟩
  let p : Code := [(⟨0,0,0⟩,{action := .guard c .checked}),
    (⟨0,0,1⟩,{action := .literal 0 2}), (⟨0,0,2⟩,{action := .guard c b,origin := some 7})]
  Scalars.run p (.run (sample (.slice 8 [8,9]) 1 0),Scalars.contract) 3

theorem refusals :
    invalid = true ∧ stale .checked = some (.trap 3 (some 7)) ∧
    stale .proved = some (.gap (some 7)) ∧ stale (.indexMax 1) = some (.gap (some 7)) ∧
    stale (.indexMax 2) = some (.trap 3 (some 7)) := by decide +kernel

def loanStore (bytes : List Nat) (site : Site) (shape : Shape) : Bool :=
  (V31.decode bytes).any fun image => (fetch image.code site).any fun i =>
    match i.action with
    | .guard (.store _ _ _ t) .checked => decide (t = shape ∧ i.fields.map (·.role) = [.bounds])
    | _ => false

def tests : IO Unit := do
  let cells ← faultBytes "owned/cells"
  let nest ← faultBytes "owned/nest"
  let paint ← faultBytes "words/paint"
  require "owned array: initialized neighbor, hit, store and load bounds"
    (decide (linked cells [.word 1] 21 = some (.word 0) ∧
      linked cells [.word 3] 21 = some (.word 1) ∧
      linked cells [.word 4] 13 = some (.trap 3 (some 4)) ∧
      linked cells [.word 2] 19 = some (.trap 3 (some 13)) ∧
      linked (cells.set 473 1) [.word 4] 13 = some (.gap (some 4)) ∧
      linked ((cells.set 540 1).set 550 1) [.word 2] 19 = some (.gap (some 13))))
  require "nested writes: later iteration leaves the live array"
    (decide (linked nest [.word 2] 127 = some (.word 1) ∧
      linked nest [.word 3] 55 = some (.trap 3 (some 20)) ∧
      linked (nest.set 883 1) [.word 3] 55 = some (.gap (some 20))))
  require "packed array: independent read and write indices"
    (decide (linked paint [.word 0] 22 = some (.word 3) ∧ linked paint [.word 1] 22 = some (.word 2) ∧
      linked paint [.word 2] 17 = some (.trap 3 (some 4))))
  let read ← faultBytes "views/read"
  -- Change the array slot kind in cells and the parameter convention
  -- and slot kind in read. Only a live loan can satisfy either write.
  require "slice rebinding, borrowed writes and inout loan shapes"
    (slotWrites && loanStore (cells.set 305 5) ⟨0,1,7⟩ ⟨8,.loan (some 2)⟩ &&
      loanStore (writeView ((read.set 181 1).set 193 5)) ⟨0,0,2⟩ ⟨32,.loan none⟩)
  let words := [Datum.slice 32 [2,3,4]]
  require "immutable read: discarded load, maximum before bounds and immutable store"
    (decide (linked read [] 6 = none ∧ linked read [.slice 32 []] 2 = some (.trap 3 (some 1)) ∧
      linked (bounded read 1) words 2 = some (.gap (some 1)) ∧
      linked (bounded read 2) words 6 = some (.word 1) ∧
      linked (bounded read 2) [.slice 32 [2,3]] 2 = some (.trap 3 (some 1)) ∧
      linked (proved read) [.slice 32 [2,3]] 2 = some (.gap (some 1))) &&
      (V31.decode (writeView read)).isNone)
  let mixed ← faultBytes "views/mixed"
  require "borrowed fixed array and slice: different extents and element widths"
    (decide (linked mixed (staticArgs 0) 18 = some (.word 17) ∧
      linked mixed (staticArgs 1) 20 = some (.word 8) ∧ linked mixed (staticArgs 2) 11 = some (.word 2)) &&
      unsupported mixed ((staticArgs 0).set 0 (.slice 32 [5])) &&
      unsupported mixed ((staticArgs 0).set 0 (.owned 32 2 (fun _ => 5))) &&
      unsupported mixed ((staticArgs 0).set 2 (.slice 8 [9,5])) &&
      unsupported read [.slice 32 [2^32]])
  let call ← faultBytes "views/call"
  let good ← faultBytes "views/good"
  require "slice length: empty return and two distinct linked leaves"
    (decide (linked call [.slice 32 []] 9 = some (.word 1) ∧
      linked call words 31 = some (.word 0) ∧ linked good words 64 = some (.word 1)))
  require "out-of-range words, stale subscripts and wrong storage"
    (invalid && decide (stale .proved = some (.gap (some 7))))
  IO.println "Checked generic owned arrays, immutable views, linked leaves and bounds failures"

-- These larger links live in the distributed proof corpus.
def distribution (dir : System.FilePath) : IO Unit := do
  let load := fun name => do
    let b ← Oath.Frame.readFile (dir / s!"{name}.bir") 65536
    return b.data.toList.map UInt8.toNat
  let sieve ← load "sieve"
  let lower ← load "lower"
  let diff ← load "first_diff"
  let split ← load "split"
  let bisect ← load "bisect"
  let countdown ← load "countdown"
  require "generic split pair, bisect calls and countdown loop"
    (decide (linked split [.word 5] 420 = some (.word 10) ∧
      linked bisect [.word 5] 420 = some (.word 10) ∧ linked countdown [.word 5] 420 = some (.word 0)))
  require "generic byte sieve: count primes through the square of three"
    (decide (linked sieve [.word 9] 347 = some (.word 4)))
  require "generic binary search: first occurrence via the linked midpoint"
    (decide (linked lower [.slice 32 [0,1,1,2,2,3],.word 2] 512 = some (.word 3)))
  require "generic first_diff: two independent slices and the shorter extent"
    (decide (linked diff [.slice 32 [0,1,2],.slice 32 [0,1,3]] 81 = some (.word 2) ∧
      linked diff [.slice 32 [0,1,2],.slice 32 [0]] 64 = some (.word 1)))
  IO.println "Checked generic split, bisect, countdown, byte sieve, binary search and first_diff"

end Checks.Arrays
