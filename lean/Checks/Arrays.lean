import Checks.Scalars
import Checks.X64StorageExec
import Oath.BIR.Generic.Arrays
import Oath.BIR.Files

/- Run the linked code, including recursive callees. This observer can
   follow deterministic packets only. It never answers open requests. -/
namespace Checks.Arrays
open Oath.BIR.Generic
set_option backward.match.sparseCases false

def start (id : Nat) (args : List Datum) : Config :=
  let slots : Values := fun | .slot i => V31.nth args i | _ => none
  (.run ⟨id,⟨0,0,slots⟩,[]⟩,Scalars.contract)

def answer {s : State} : (op : Packets.Op (.run s)) → Option (Packets.Answer op)
  | .tick .. | .interrupt _ => some ()
  | .request .. | .assign .. => none

def drive (p : Code) : Nat → Config → Option Config
  | 0,c => some c
  | _+1,(.stop s e,w) => some (.stop s e,w)
  | n+1,(.run s,w) => do
    let op := dispatch p (.run s,w)
    let r ← answer op
    drive p n (Packets.machine.next (i := (.run s,w)) op r)

theorem drive_reached (path : Reachable p entry c) (h : drive p n c = some j) :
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
  let last ← drive image.code n (start image.entry args)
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
    drive link.image.code 32 (start link.entry args) matches some (.stop _ .unsupported,_)

-- A real, discarded LoadPlace. A maximum adds a byte to both copies
-- of Index and two bytes to the length of the containing BirFrame.
def atTwo (bytes : List Nat) := bytes.set 228 2

def bounded (bytes : List Nat) (max : Nat) :=
  let b := atTwo bytes
  (b.take 240 ++ [2,max] ++ (b.drop 241).take 9 ++ [2,max] ++ b.drop 251).set 120 207

def proved (bytes : List Nat) := ((atTwo bytes).set 240 1).set 250 1

-- Change the following whole-slot assignment to xs[r0] = r1.
def writeView (bytes : List Nat) :=
  (bytes.take 257 ++ [0,1,2,0,1,0] ++ bytes.drop 259).set 120 209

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

-- Inspect the first self-call before either sibling can return. The two
-- suspended destinations belong to different activations.
def recursiveEntry (bytes : List Nat) (steps dst pc : Nat) : Bool := Id.run do
  let some m := V31.decodeModule bytes | return false
  let some (.run s,w) := drive m.image.code steps (start m.entry [.word 5]) | return false
  let [self,root] := s.saved | return false
  return decide (point s = ⟨1,0,0⟩ ∧ w.memory.callers.length = 2 ∧
      self.id = 1 ∧ self.frame.block = 4 ∧ self.frame.pc = pc ∧ self.dst = dst ∧
      root.id = 0 ∧ root.frame.pc = 1 ∧ root.dst = 1) &&
    (s.frame.get (.slot 0) matches some (.word 2)) && (s.frame.get (.reg 0)).isNone &&
    (self.frame.get (.slot 0) matches some (.word 5)) &&
    (V31.closeCalls m.eligible m.eligible.length).isEmpty

-- Prefer a supplied link. For examples outside the archive, export the
-- actual program into a private directory without changing the corpus.
def distribution (dir : System.FilePath) (bin : Option String) : IO Unit :=
    IO.FS.withTempDir fun tmp => do
  let load := fun (name source entry : String) => do
    let path := dir / s!"{name}.bir"
    let file ← if ← path.pathExists then pure path else do
      let some cmd := bin | throw (IO.userError s!"missing {path}; supply the bloath executable")
      let out := tmp / s!"{name}.bir"
      let r ← IO.Process.output {cmd, args := #["emit", source, entry, "--out", out.toString]}
      unless r.exitCode == 0 do
        throw (IO.userError s!"bloath emit {source} {entry}: {r.stderr}{r.stdout}")
      pure out
    let b ← Oath.BIR.Files.readFile file 65536
    return b.data.toList.map UInt8.toNat
  let sieve ← load "sieve" "../examples/primes/sieve.blood" "demo.sieve"
  -- binary_search.blood calls midpoint_u32 from midpoint.blood.
  let lower ← load "lower" "../examples" "example.binary_search"
  X64StorageExec.distribution sieve lower
  let diff ← load "first_diff" "../examples/first_diff.blood" "example.first_diff"
  let split ← load "split" "../examples/oaths/split.blood" "demo.split"
  let bisect ← load "bisect" "../examples/oaths/bisect.blood" "demo.bisect"
  let countdown ← load "countdown" "../examples/countdown.blood" "demo.countdown"
  require "recursive helper saves its own destination above the linked entry"
    (recursiveEntry bisect 17 10 6 && recursiveEntry split 15 11 4)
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
