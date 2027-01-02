import Checks.X64Storage
import Checks.Support
import Checks.Translator

namespace Checks.X64StorageExec
open Oath.X64 Oath.X64.Structural.Storage Checks.X64Storage
open Oath.BIR.Opt.Release (Arg)
open Checks.X64Structural (base sp tls)

abbrev Calls := List (List Arg × Outcome)

def mixed (i : Nat) : List Arg :=
  [.view 0x30000 [8,5],.word i,.view 0x31000 [9,5],.word 17]

def fixtures : List (String × Calls) := [
  ("owned/cells",[([.word 0],.trap 1),([.word 1],.normal 0),([.word 2],.trap 3),
    ([.word 3],.normal 1),([.word 4],.trap 3)]),
  ("owned/nest",[([.word 2],.normal 1),([.word 3],.trap 3)]),
  ("words/paint",[([.word 0],.normal 3),([.word 1],.normal 2),([.word 2],.trap 3)]),
  ("views/read",[([.view 0 []],.trap 3),([.view 0x30001 [2,3,4]],.normal 1)]),
  ("views/mixed",[(mixed 0,.normal 17),(mixed 1,.normal 8),(mixed 2,.normal 2)]),
  ("views/call",[([.view 0 []],.normal 1),([.view 0x30000 [2,3,4]],.normal 0)]),
  ("views/good",[([.view 0x30000 [2,3,4]],.normal 1)]),
  ("aggregates/fields",[([.word 42],.normal 59)]),
  ("aggregates/payload",[([.word 37],.normal 37)]),
  ("aggregates/seeds",[([.word 0],.normal 16),([.word 3],.normal 17)]),
  ("mut_move_param",[([.word 3],.normal 0),([.word 0],.trap 4)]),
  ("recede_move",[([.word 4],.normal 1),([.word 0],.trap 4)]),
  ("owned/mark",[([.word 9],.normal 4),([.word 17],.trap 3)]),
  ("owned/pages",[([.word 4096],.normal 42)])]

def searches : Calls := [
  ([.view 0 [],.word 2],.normal 0),
  ([.view 0x30000 [0,1,1,2,2,3],.word 2],.normal 3)]

def compile (name : String) (bir : List Nat) : IO (Structural.Storage.Plan × Structural.Text) := do
  let some p := read bir | throw (IO.userError s!"x86-64 layout: {name}")
  let some t := Structural.Storage.emit base p | throw (IO.userError s!"x86-64 stream: {name}")
  return (p,t)

def execute (name : String) (bir : List Nat) (calls : Calls) : IO Unit := do
  let (_,t) ← compile name bir
  for ((args,answer),i) in calls.zipIdx do
    let r := certify base bir (host t args) 2200 4096
    require s!"x86-64: {name} case {i}" (decide (r.map (·.answer) = some answer))

-- Run the emitted descriptor checks independently of the entry filter.
-- These inputs have no backing memory. Each must trap before the load.
def malformed (t : Structural.Text) (args : List Nat) : Bool := Id.run do
  let h := X64Structural.host t args
  let mut m := h.start
  for _ in [:64] do
    if m.core.pc == 0x4321 then
      return SysV.returned h.start m && decide (m.core.regs.read GP.rdx = some 4) &&
        decide (m.core.regs.read GP.rax = some 0) && (tls.read m.core.mem).any (·.code == 4)
    let some next := Structural.exactStep m | return false
    m := next
  return false

-- R9 holds the pointer; its count is the first argument on the stack.
-- Exercise both sides of the split again in a nested direct call.
def splitView : Structural.Storage.Plan :=
  let ps : Inputs := (List.range 5).map (fun i => (i,.word 64)) ++ [(5,.view none)]
  let layout := fun id =>
    let f : Structural.Proc := ⟨id,channels ps,[64,64,64,64,64,65],[64,32,65,65],32⟩
    let homes := (List.range 5).map fun i => (Oath.BIR.Loc.slot i,Place.mk (8+i*8) (.word 64))
    Structural.Storage.Layout.mk f ps (homes ++ [(.slot 5,⟨72,.view none⟩),
      (.reg 0,⟨56,.word 64⟩),(.reg 1,⟨64,.word 32⟩)])
  let args := (List.range 5).map fun i =>
    Oath.BIR.Generic.Binding.mk (.slot i) [] i (.leaf (.word 64))
  let args := args ++ [⟨.slot 5,[],5,.slice 32 none⟩]
  let code := X64Structural.block 0 0 [.direct 1 32 1 args [],.ret 1] ++
    X64Structural.block 1 0 [.literal 0 1,.guard (.load 1 5 0 ⟨32,.slice none⟩) .checked,.ret 1]
  let ls := [layout 0,layout 1]
  ⟨⟨0,ls.map (·.fn),code⟩,[],ls,⟨0,[],ps⟩⟩

def arrayLength : Structural.Storage.Plan :=
  let code := X64Structural.block 0 0 [.literal 1 11,.array 2 (some 32) [1,1],
    .copy (.slot 0) (.reg 2) false,.length 0 0 (some ⟨32,.owned 2⟩),
    .cast 3 ⟨64,false⟩ ⟨32,false⟩ 0,.ret 3]
  {pair with program := {pair.program with code}}

def run (p : Structural.Storage.Plan) (args : List Arg) : Option Outcome := do
  guard (p.layouts.all (fits p.program))
  let t ← Structural.Storage.emit base p
  return (← verify base p t (host t args) 128 256).answer

def tests : IO Unit := do
  require "x86-64: Linux extent, truncation, stack, TLS and code"
    (limits && invalid && truncated && overlap && missingPage && badProof)
  let args := List.replicate 5 (Arg.word 1)
  require "x86-64: fixed length and register/stack descriptor through a call"
    (decide (run arrayLength [] = some (.normal 2) ∧
      run splitView (args ++ [.view 0x30000 [5,7]]) = some (.normal 7) ∧
      run splitView (args ++ [.view 0x30000 [5]]) = some (.trap 3)))
  let some t := Structural.Storage.emit base pair | throw (IO.userError "x86-64 pair")
  require "x86-64: packed element, stride, width and both displacements"
    (decide ((verify base pair t (host t []) 80 80).map (·.answer) = some (.normal 65537)) &&
      wrongWidth && mutation true 0 0x88 true && mutation false 2 0x4c true &&
      mutation false 3 36 true && mutation true 3 36 true)
  for (name,calls) in fixtures do execute name (← faultBytes name) calls
  let (_,view) ← compile "read" (← faultBytes "views/read")
  let (_,fixed) ← compile "mixed" (← faultBytes "views/mixed")
  require "x86-64: emitted null, count, end, carry and static extent checks"
    ([[0,1],[1,2^48],[2^64-4,1],[2^64-8,2^32+1]].all (malformed view) &&
      malformed fixed [1,1,0,0,0,17])
  let cells ← faultBytes "owned/cells"
  for (bytes,n) in [(cells.set 473 1,4),((cells.set 540 1).set 550 1,2)] do
    let (_,code) ← compile "proved" bytes
    require "x86-64: invalid proved access" (certify base bytes (host code [.word n]) 128 256).isNone
  let (p,pages) ← compile "pages" (← faultBytes "owned/pages")
  let h := host pages [.word 4096]
  let gap : ByteMap := ⟨fun a => if sp-8192 ≤ a && a < sp-4096 then none else h.start.core.mem.cell a⟩
  let bad := {h with start := {h.start with core := {h.start.core with mem := gap}}}
  require "x86-64: second descending probe page"
    ((p.find p.program.entry).any (fun l => (l.fn.frame p.program).locals == 8328) &&
      (prepare base p pages bad).isNone)
  IO.println "Checked structural x86-64 arrays, slices, products, sieve, guard removal and stack probes"

-- The full-size distributed sieve has two million bytes of live stack.
-- Exercise its complete encoding here and replay the small sieve above.
def distribution (sieve lower : List Nat) : IO Unit := do
  let (p,t) ← compile "sieve" sieve
  let touch := Fields.codec.write (Structural.field [0x48] 0xc7 ⟨0,0,4⟩ 0 0 ⟨0,4,4⟩)
  require "x86-64: linked million-element sieve"
    ((p.find p.program.entry).any (fun l => (l.fn.frame p.program).locals == 2000648) &&
      (t.lines.filter fun l => decide (Oath.X64.encode l.inst = touch)).length == 488)
  execute "lower" lower searches
  IO.println "Checked structural x86-64 sieve frame and linked binary search"

end Checks.X64StorageExec
