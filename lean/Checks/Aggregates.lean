import Checks.Storage
import Oath.BIR.Generic.Constants
import Oath.BIR.Generic.LegacyPair
import Oath.BIR.Generic.Strings

/- fields, payload and seeds are complete v33 links. The string links
   also pull in the runtime. text retains its type prefix and entry frame;
   baked retains the entry frame and its transitive tables (8 types, 13
   pool nodes, one record and 6 constants), with unused definitions removed.
   The instruction and ownership bytes inside the frames are unchanged. -/
namespace Checks.Aggregates
open Oath.BIR.Generic Multisite
set_option backward.match.sparseCases false

-- A tuple in a record. The two copies of the path in Replace and Copy
-- must agree, including the type of the intermediate tuple.
def layout : V31.Layout :=
  {types := [.number ⟨8,false⟩,.tuple [0,0],.buffer 0,.record 7,.array 0 2],
   records := [(7,[1,2])],regs := [0,0,0,1,4],slots := [3,2],slotKinds := [0,0],
   frame := 0,stop := 0}

def inner := [0,2,1,0,1,1,1,0]
def replaceRow := [1,8,0] ++ inner ++ [1,0,0,35] ++ inner ++ [0,0,0]
def readRow := [1,2,2,0] ++ inner ++ [0,34,2] ++ inner ++ [0,0]
def path : FieldPath := [(.record 7,0),(.tuple,1)]

def paths : Bool :=
  let shared := {layout with slotKinds := [5,0]}
  let borrowed := {layout with slotKinds := [4,0]}
  let array := [0,0,25,4,4,2,0,1,0,0]
  decide (row replaceRow layout = some (.update 0 0 path true,[]) ∧
    row readRow layout = some (.extract 2 (.slot 0) path,[]) ∧
    row readRow borrowed = row readRow layout ∧ row replaceRow borrowed = none ∧
    row array layout = some (.array 4 (some 8) [0,1],[])) &&
    Storage.deferred readRow shared && Storage.deferred replaceRow shared &&
    Storage.deferred (replaceRow.set 9 0) layout && Storage.deferred (readRow.set 10 0) layout &&
    Storage.deferred ((readRow.set 8 3).set 19 3) layout &&
    Storage.deferred readRow {layout with compact := [7]} &&
    Storage.deferred (array.set 7 3) layout &&
    Storage.deferred array {layout with types := layout.types.set 4 (.array 0 1)}

-- Run the decoded pair of rows, including consumption of the source.
-- The sibling element, the neighboring buffer and a separate slot survive.
def nested : Bool := Id.run do
  let some (a,[]) := row replaceRow layout | return false
  let some (b,[]) := row readRow layout | return false
  let code : Code := [(⟨0,0,0⟩,{action := a}),(⟨0,0,1⟩,{action := b})]
  let datum := Datum.record 7 [.tuple [.word 9,.word 10],Storage.bytes 3]
  let slots : Values := fun
    | .slot 1 => some (Storage.bytes 4)
    | loc => (Arrays.sample datum 77 19).frame.get loc
  let s : State := ⟨0,⟨0,0,slots⟩,[]⟩
  let some (.run t,w) := walk code (.run s,Scalars.contract) 2 | return false
  let some (.buffer (.word 8) 3 f) := projectField t (.slot 0) [(.record 7,1)] | return false
  return decide (word t 2 = some 77 ∧ word t 0 = none ∧ word t 1 = some 19) &&
    (projectField t (.slot 0) [(.record 7,0),(.tuple,0)] matches some (.word 9)) &&
    (f 2 matches .word 12) && (t.frame.get (.slot 1) matches some (.buffer (.word 8) 4 _)) &&
    Storage.unsupported t w.memory a &&
    Storage.unsupported t w.memory (.extract 2 (.slot 0) [(.record 8,0)]) &&
    Storage.unsupported t w.memory (.update 0 1 [(.record 7,0),(.tuple,2)] false)

theorem field_rows : paths = true ∧ nested = true := ⟨by decide +kernel,by decide +kernel⟩

def fixed : Bool :=
  let run := fun (src : Nat) => arrayArgs (Arrays.sample (.word 0) 7 src) (some 8) [0,1]
  match run 255 with
  | some (.owned 8 2 read) => read 0 == 7 && read 1 == 255 && (run 256).isNone
  | _ => false

-- Check pool sharing, nested non-word arrays, unit and empty data.
-- An unreachable summary is harmless, a demanded one keeps the row open.
def pool : V31.Pool :=
  ⟨[.unit,.boolean,.text,.tuple [0,1,2],.array 3 2],[],[true,true,true,true,true],
    [.fnSummary,.unit,.boolean true,.text [0,195,169],.tuple [1,2,3],.array [4,4]]⟩

def constants : Bool := Id.run do
  let some c := pool.compile 5 4 | return false
  let some (.fixed [.tuple [.word 0,.word 1,.text xs],.tuple [.word 0,.word 1,.text ys]]) := c.eval
    | return false
  let missing := Initializer.mk 2 [(2,.make .tuple [0,1])]
  let ill := {dataLayout with consts := [⟨9,7,some missing⟩]}
  return c.rows.length == 5 && xs == [0,195,169] && ys == xs &&
    (pool.compile 0 0).isNone && (pool.compile 6 3).isNone &&
    (({pool with plain := pool.plain.set 3 false} : V31.Pool).compile 5 4).isNone &&
    (({pool with nodes := pool.nodes.set 3 (.text [256])} : V31.Pool).compile 5 4).isNone &&
    (({pool with nodes := pool.nodes.set 4 (.tuple [1,2])} : V31.Pool).compile 5 4).isNone &&
    (({pool with nodes := pool.nodes.set 4 (.tuple [1,1,3])} : V31.Pool).compile 5 4).isNone &&
    (({pool with nodes := pool.nodes.set 5 (.array [4,5])} : V31.Pool).compile 5 4).isNone &&
    Storage.deferred [0,0,1,7,9,0,0] ill

theorem baked_rows : fixed = true ∧ constants = true := ⟨by decide +kernel,by decide +kernel⟩

def badText : Bool :=
  let malformed := textState.write (.reg 9) (.text [1,256])
  let wrong := textState.write (.reg 9) (.slice 8 [195,169])
  let c := Check.strByte 2 9 1
  let wide := write textState 1 (2^64)
  [malformed,wrong].all (fun s =>
    Storage.unsupported s .empty (.strLen 3 9) && Storage.unsupported s .empty (.strEq 3 9 9) &&
      Storage.unsupported s .empty (.guard c .checked)) &&
    Storage.unsupported wide .empty (.guard c .checked) && Storage.unsupported wide .empty (.guard c .proved) &&
    Storage.unsupported textState .empty (.guard c (.indexMax 1)) &&
    decide (sameText (textState.write (.reg 2) (.text [195,168])) 2 9 = some 0 ∧
      sameText (textState.write (.reg 2) (.text [195,169,0])) 2 9 = some 0 ∧
      sameText (textState.write (.reg 2) (.text [])) 2 2 = some 1)

theorem string_rows : badText = true := by decide +kernel

def isOpen (bytes : List Nat) (block pc : Nat) : Bool := Id.run do
  let some image := V31.decode bytes | return false
  let some i := fetch image.code ⟨0,block,pc⟩ | return false
  let .effect raw := i.action | return false
  return !raw.isEmpty && raw == (bytes.take i.stop).drop i.first && i.fields.isEmpty

-- low starts at 17, high at 31. Write high = x, then destructure
-- (high, low). Observe both positions before the commutative xor.
def fields (bytes : List Nat) : Bool := Id.run do
  let some image := V31.decode bytes | return false
  let input := Arrays.start 0 [.word 42]
  let some (.run s,_) := walk image.code input 10 | return false
  return (s.frame.get (.slot 1) matches some (.record 1 [.word 17,.word 42])) &&
    (s.frame.get (.reg 7) matches some (.tuple [.word 42,.word 17])) &&
    decide (Scalars.run image.code input 22 = some (.word 59))

def wrongFields (b : List Nat) : Bool :=
  -- Borrowing the slot forbids either store; inout stays open. Next
  -- change the representation, field index, type, one copy, and tuple.
  (V31.decode (b.set 376 4)).isNone && isOpen (b.set 376 5) 0 5 &&
    isOpen (b.set 173 5) 0 2 && isOpen (b.set 175 1) 0 5 &&
    isOpen (b.set 518 2) 0 5 && isOpen (b.set 519 3) 0 5 &&
    isOpen (b.set 538 0) 0 7 && isOpen (b.set 576 2) 0 9 && isOpen (b.set 579 2) 0 9

def pick (k : Nat) := Arrays.start 0 [.variant 1 k
  (if k < 2 then [.record 2 [.text [97],.text [98,195,169]]] else [])]

def borrowed (bytes : List Nat) : Bool := Id.run do
  let some p := enumImage bytes | return false
  return decide (Scalars.run p.code (pick 0) 14 = some (.word 1) ∧
    Scalars.run p.code (pick 1) 14 = some (.word 3) ∧ Scalars.run p.code (pick 2) 11 = some (.word 0) ∧
    Scalars.run p.code (pick 3) 6 = some (.trap 8 none))

def inactive (bytes : List Nat) : Bool := Id.run do
  let other := (bytes.set 536 1).set 547 1
  let some p := enumImage other | return false
  let some (.run s,w) := walk p.code (pick 0) 5 | return false
  let .request payload := dispatch p.code (.run s,w) | return false
  let some original := enumImage bytes | return false
  let bad := fun v n => walk original.code (Arrays.start 0 [v]) n
  return payload == (other.take 550).drop 529 && (s.frame.get (.reg 9)).isNone &&
    (bad (.variant 2 0 []) 4 matches some (.stop _ .unsupported,_)) &&
    (bad (.variant 1 0 []) 6).isNone &&
    (bad (.variant 1 0 [.record 3 [.text [],.text []]]) 9 matches some (.stop _ .unsupported,_))

def copied (bytes : List Nat) : Bool := Id.run do
  let some p := enumImage bytes | return false
  let run := fun k => do
    let (.stop _ (.returned (.text xs)),_) ← walk p.code (Arrays.start 0 [.variant 1 k []]) 11 | none
    return xs
  return decide (run 0 = some [115,116,111,112] ∧ run 1 = some [119,97,105,116] ∧ run 2 = some [103,111])

def wrongPayload (b : List Nat) : Bool :=
  isOpen (b.set 461 1) 0 1 && isOpen (b.set 463 1) 0 1 &&
    [460,515,597].all (fun i => (V31.decode (b.set i 2)).isNone) &&
    (V31.decode (b.set 598 1)).isNone && (V31.decode (b.set 599 1)).isNone

def reordered (b : List Nat) :=
  b.take 389 ++ (b.drop 394).take 6 ++ (b.drop 389).take 5 ++ b.drop 400

def wrongConstants (b : List Nat) : Bool :=
  -- Child width, self-edge, array length, mismatched element, missing
  -- field name, non-plain record, invalid destination and field index.
  isOpen (b.set 352 0) 0 0 && (V31.decode (b.set 360 2)).isNone &&
    isOpen (b.set 345 2) 1 0 && isOpen (b.set 372 0) 1 0 &&
    isOpen (b.set 390 97) 5 0 && isOpen (b.set 423 1) 5 0 &&
    isOpen (b.set 1050 3) 0 0 && isOpen (b.set 1256 2) 5 1 &&
    -- Unbaked, failed, trap, blob and conflicting root respectively.
    isOpen (b.take 478 ++ [0] ++ b.drop 481) 0 0 &&
    isOpen (b.take 478 ++ [1,2,0] ++ b.drop 481) 0 0 &&
    isOpen (b.take 478 ++ [1,1,8,2,0] ++ b.drop 481) 0 0 &&
    isOpen (b.take 477 ++ [1,0,0,0,0] ++ b.drop 478) 0 0 &&
    (V31.decode (b.set 480 1)).isNone

def textFrame (bytes : List Nat) : Option V31.Body :=
  let read : Oath.BIR.Wire.Read V31.Body := do
    let types ← V31.typeTable
    let tables : V31.Tables := {types,droppable := V31.plainTypes types [] true}
    return (← V31.frameAt bytes.length tables 0 0).fn.body tables
  Oath.BIR.Wire.readExact V31.maxWireBytes read bytes

def byte (b : List Nat) (i n : Nat) : Option Scalars.Answer := do
  let f ← textFrame b
  Scalars.run f.code (Arrays.start 0 [.word i]) n

def Observes (b : List Nat) (i : Nat) (a : Scalars.Answer) :=
  ∃ f, textFrame b = some f ∧
    ∃ s w, Reachable f.code (Arrays.start 0 [.word i]) (.stop s a.exit,w)

theorem byte_reached (seen : byte b i n = some a) : Observes b i a := by
  obtain ⟨f,frame,run⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨f,frame,Scalars.reached run⟩

def textBounds (b : List Nat) : Bool := Id.run do
  let some f := textFrame b | return false
  let some i := fetch f.code ⟨0,4,2⟩ | return false
  let some (.stop _ .unsupported,_) := walk f.code (Arrays.start 0 [.word (2^64)]) 14 | return false
  return decide (i.action = .guard (.strByte 10 8 9) .checked ∧ i.fields = [⟨483,484,.bounds⟩] ∧
    byte b 3 14 = some (.trap 3 (some 14)) ∧ byte (b.set 483 1) 3 14 = some (.gap (some 14))) &&
    (textFrame ((Storage.maximum b 483).set 8 163)).isNone

def tests (load : String → IO (List Nat)) : IO Unit := do
  let f ← load "aggregates/fields"
  require "record update and tuple positions in local and owned slots"
    (fields f && fields (f.set 376 3) && paths && nested && fixed && wrongFields f)
  let e ← load "enum"
  let p ← load "aggregates/payload"
  require "enum construction, tag, register and place payloads, inactive arm and Copy switch"
    (decide (Arrays.linked p [.word 37] 16 = some (.word 37)) && wrongPayload p &&
      borrowed e && inactive e && copied (← load "light"))
  let seeds ← load "aggregates/seeds"
  let baked ← load "aggregates/baked"
  require "baked pool: tuple, array, bool, limit, record order and string equality"
    (constants && wrongConstants seeds &&
      decide (Arrays.linked seeds [.word 0] 28 = some (.word 16) ∧
        Arrays.linked (reordered seeds) [.word 1] 28 = some (.word 22) ∧
        Arrays.linked seeds [.word 3] 28 = some (.word 17) ∧
        Arrays.linked (seeds.set 376 0) [.word 0] 28 = some (.word 17) ∧
        Arrays.linked baked [.word 2] 36 = some (.word 20) ∧
        Arrays.linked (baked.set 385 97) [.word 2] 36 = some (.word 17)))
  let t ← load "aggregates/text"
  require "byte positions in bé, unequal bytes of equal length, bounds and invalid operands"
    (badText && textBounds t && decide (byte t 0 17 = some (.word 98) ∧
      byte t 1 17 = some (.word 195) ∧ byte t 2 17 = some (.word 169) ∧
      byte (t.set 308 170) 2 14 = some (.word 0) ∧ byte (t.set 483 1) 2 17 = some (.word 169)))
  IO.println "Checked generic tuples, records, enum arms, baked constants and string bytes"

end Checks.Aggregates
