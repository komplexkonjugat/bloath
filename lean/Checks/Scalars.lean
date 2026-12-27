import Checks.Multisite
import Oath.BIR.Generic.Scalar

/- The same observer drives compiled checks and closed kernel reductions.
   A missing instruction, open request or unfinished prefix cannot give
   an answer. In particular a trap must have the expected origin. -/
namespace Checks.Scalars
open Oath.BIR.Generic
set_option backward.match.sparseCases false

inductive Answer where
  | word (n : Nat)
  | trap (kind : Nat) (origin : Oath.BIR.Origin) (caller : Option Nat := none)
  | denied
  | gap (origin : Oath.BIR.Origin)
  deriving DecidableEq

def Answer.exit : Answer → Exit
  | .word n => .returned (.word n)
  | .trap k o caller => .trap k o caller
  | .denied => .denied
  | .gap o => .proofGap o

def run (p : Code) (entry : Config) (n : Nat) : Option Answer := do
  let (.stop _ e,_) ← Multisite.walk p entry n | none
  match e with
  | .returned (.word a) => return .word a
  | .trap k o caller => return .trap k o caller
  | .denied => return .denied
  | .proofGap o => return .gap o
  | _ => none

theorem reached (h : run p entry n = some answer) :
    ∃ s w, Reachable p entry (.stop s answer.exit,w) := by
  obtain ⟨⟨ctl,w⟩,walk,eq⟩ := Option.bind_eq_some_iff.mp h
  cases ctl with
  | run => contradiction
  | stop s e =>
    cases e with
    | returned v => cases v <;> cases eq; exact ⟨s,w,Multisite.walk_reachable walk⟩
    | _ => cases eq <;> exact ⟨s,w,Multisite.walk_reachable walk⟩

def contract : World := {memory := .empty,mode := .contract}

def start (id : Nat) (args : List Nat) (mode : Oath.BIR.Mode) : Config :=
  let slots : Values := fun
    | .slot i => (V31.nth args i).map Datum.word
    | _ => none
  (.run ⟨id,⟨0,0,slots⟩,[]⟩,{memory := .empty,mode})

def linked (bytes args : List Nat) (n : Nat) (mode : Oath.BIR.Mode := .contract) : Option Answer := do
  let image ← V31.decode bytes
  run image.code (start image.entry args mode) n

def Executes (bytes args : List Nat) (mode : Oath.BIR.Mode) (answer : Answer) :=
  ∃ image, V31.decode bytes = some image ∧
    ∃ s w, Reachable image.code (start image.entry args mode) (.stop s answer.exit,w)

theorem linked_reached (h : linked bytes args n mode = some answer) : Executes bytes args mode answer := by
  obtain ⟨image,decoded,observed⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨image,decoded,reached observed⟩

-- Single v31 rows followed by a return. r0 and r1 are inputs; r2 is
-- the destination. Each guard or unary operation has physical origin 17.
def row (types : List V31.Kind) (dst : Nat) (body : List Nat) (a b n : Nat) : Option Answer := do
  let bytes := [0,1,17] ++ body ++ [0,0]
  let layout : V31.Layout :=
    {types,slots := [],regs := [0,0,dst],frame := 0,stop := bytes.length}
  let (r,[]) ← (V31.instruction layout {}).run bytes | none
  let get : Values := fun | .reg 0 => some (.word a) | .reg 1 => some (.word b) | _ => none
  let p : Code := [(⟨0,0,0⟩,r.instruction),(⟨0,0,1⟩,{action := .ret 2})]
  run p (.run ⟨0,⟨0,0,get⟩,[]⟩,contract) n

def binary (sign : Bool) (tag a b : Nat) (n : Nat := 2) :=
  row [.number ⟨8,sign⟩,.boolean] (if 21 ≤ tag ∧ tag ≤ 26 then 1 else 0) [5,2,0,tag,0,1] a b n

def unary (tag a : Nat) (n : Nat := 2) := row [.number ⟨8,true⟩] 0 [4,2,0,tag,0] a 0 n

def cast (src dst : Integer) (tag a : Nat) :=
  row [.number src,.number dst] 1 [6,2,0,1,tag,0] a 0 2

def arithmeticCases : Bool := decide (
  binary true 0 127 1 1 = some (.trap 0 (some 17)) ∧
  binary true 5 127 1 = some (.word 128) ∧
  binary true 27 127 1 1 = some (.gap (some 17)) ∧
  binary false 0 127 1 = some (.word 128) ∧
  binary false 27 127 1 = some (.word 128) ∧
  binary false 6 0 1 = some (.word 255) ∧
  binary false 7 128 2 = some (.word 0) ∧
  unary 0 128 1 = some (.trap 0 (some 17)) ∧
  unary 1 128 = some (.word 128) ∧ unary 9 128 1 = some (.gap (some 17)))

def divisionCases : Bool := decide (
  binary true 3 128 255 1 = some (.trap 0 (some 17)) ∧
  binary true 4 128 255 1 = some (.trap 0 (some 17)) ∧
  binary true 31 128 255 1 = some (.gap (some 17)) ∧
  binary false 3 1 0 1 = some (.trap 1 (some 17)) ∧
  binary true 30 1 0 1 = some (.gap (some 17)) ∧
  binary true 3 253 2 = some (.word 255) ∧ binary true 4 253 2 = some (.word 255))

def bitCases : Bool := decide (
  binary true 13 253 1 = some (.word 254) ∧ binary false 13 253 1 = some (.word 126) ∧
  binary true 23 255 0 = some (.word 1) ∧ binary false 23 255 0 = some (.word 0) ∧
  binary true 13 253 8 1 = some (.trap 2 (some 17)) ∧
  binary true 33 253 8 1 = some (.gap (some 17)) ∧
  binary true 35 253 9 = some (.word 254) ∧ binary false 34 3 9 = some (.word 6) ∧
  binary false 9 165 15 = some (.word 5) ∧ binary false 10 165 15 = some (.word 175) ∧
  binary false 11 165 15 = some (.word 170) ∧ unary 4 165 = some (.word 90))

def castCases : Bool := decide (
  cast ⟨8,true⟩ ⟨16,false⟩ 0 128 = some (.word 65408) ∧
  cast ⟨8,false⟩ ⟨16,true⟩ 1 128 = some (.word 128) ∧
  cast ⟨16,true⟩ ⟨8,false⟩ 2 65409 = some (.word 129) ∧
  cast ⟨8,true⟩ ⟨8,false⟩ 9 255 = some (.word 255))

-- A wrong signedness, bogus narrowing, changing-width bitcast or
-- out-of-range register cannot be mistaken for an executable word.
def refused : Bool := decide (
  cast ⟨8,true⟩ ⟨16,true⟩ 1 128 = none ∧ cast ⟨8,false⟩ ⟨16,true⟩ 0 128 = none ∧
  cast ⟨8,true⟩ ⟨16,false⟩ 2 255 = none ∧ cast ⟨16,true⟩ ⟨8,false⟩ 9 255 = none ∧
  cast ⟨8,true⟩ ⟨16,true⟩ 0 256 = none ∧ unary 4 256 = none ∧
  binary false 5 256 0 = none ∧ binary false 9 0 256 = none ∧ binary true 27 256 0 = none)

def maxGap : Bool :=
  let c := Check.load 2 1 1 Multisite.bytes2
  let p : Code := [(⟨0,0,0⟩,{action := .guard c (.indexMax 0),origin := some 19})]
  Multisite.passes c Multisite.guardState contract &&
    decide (run p (.run Multisite.guardState,contract) 1 = some (.gap (some 19)))

theorem overflow : arithmeticCases = true ∧ divisionCases = true := by decide +kernel
theorem words : bitCases = true ∧ castCases = true := by decide +kernel
theorem invalid : refused = true ∧ maxGap = true := by decide +kernel

-- The transfer saves PC 4. The successor, entry and callee all have
-- different origins, so attributing blame to any of them is observable.
def empty : Values := fun _ => none
def parent : State := ⟨7,⟨3,4,empty⟩,[]⟩
def child : State := ⟨11,⟨0,0,empty⟩,[⟨7,parent.frame,2⟩]⟩
def invoke : Reply := ⟨.invoke 11 2 empty empty,contract.memory.heap,[],[]⟩
def nested : World :=
  ⟨invoke.update contract.memory,[.interaction (point parent) [41] []],contract.mode⟩
def calls (kind : Nat) : Code :=
  [(⟨7,0,0⟩,{action := .jump 3,origin := some 1}),
   (point parent,{action := .direct 2 8 11 0 [41],origin := some 23}),
   (⟨7,3,5⟩,{action := .ret 2,origin := some 24}),
   (point child,{action := .trap kind,origin := some 90})]

def blameCases : Bool := decide (
  run (calls 4) (.run child,nested) 1 = some (.trap 4 (some 23) (some 7)) ∧
  run (calls 5) (.run child,nested) 1 = some (.trap 5 (some 90)) ∧
  run (calls 4) (start 11 [] .contract) 1 = some .denied ∧
  run (calls 4) (start 11 [] .frozen) 1 = some (.trap 4 (some 90)))

theorem caller :
    Reachable (calls 4) (.run parent,contract)
      (.stop child (.trap 4 (some 23) (some 7)),{nested with memory := nested.memory.unwind}) ∧
    blameCases = true := by
  have seen : Reachable (calls 4) (.run parent,contract) (.run child,nested) :=
    .step .start (request_step (s := parent) (w := contract) (payload := [41]) rfl invoke)
  exact ⟨.step seen ⟨(),rfl⟩,by decide +kernel⟩

theorem wrong_blame :
    ∀ o w, ¬ Step (dispatch (calls 4)) (.run child,nested) (.stop child (.trap 4 o),w) ∧
      ¬ Step (dispatch (calls 4)) (.run child,nested) (.stop child .denied,w) := by
  intro o w
  have step := (caller_blame (p := calls 4) (s := child) (caller := ⟨7,parent.frame,2⟩)
    (rest := []) rfl (call := {action := .direct 2 8 11 0 [41],origin := some 23}) rfl
    (i := {action := .trap 4,origin := some 90}) rfl rfl nested).2
  simp only [step,Prod.mk.injEq,Control.stop.injEq,Exit.trap.injEq,reduceCtorEq]
  simp

def tests : IO Unit := do
  let mid ← faultBytes "midpoint_u32"
  require "generic v31 midpoint: high operands, both ensures and returned u32"
    (decide (linked mid [4294967290,4294967295] 44 = some (.word 4294967292)))
  require "generic v31 midpoint: entry denial only in contract mode"
    (decide (linked mid [3,3] 5 = some .denied ∧ linked mid [3,3] 5 .frozen = some (.trap 4 (some 0))))
  let parity ← faultBytes "words/parity"
  let clip ← faultBytes "words/clip"
  let right ← faultBytes "words/right"
  require "generic v31 bit operations, narrowing and excessive shift"
    (decide (linked parity [260] 12 = some (.word 1) ∧ linked clip [257] 7 = some (.word 256) ∧
      linked right [8] 4 = some (.trap 2 (some 2))))
  require "checked, wrapping and proved arithmetic" arithmeticCases
  require "division and remainder traps and truncation toward zero" divisionCases
  require "bitwise values, comparison signedness and shift counts" bitCases
  require "integer extension, truncation and bitcast" castCases
  require "wrong cast and out-of-range operands" refused
  require "IndexMax proof gap before an in-bounds read" maxGap
  require "callee requirement belongs to the suspended caller" blameCases

end Checks.Scalars
