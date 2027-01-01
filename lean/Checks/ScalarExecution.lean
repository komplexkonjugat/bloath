import Checks.WasmStructural
import Checks.X64Structural
import Oath.BIR.Generic.ObservationRun

/- Exercise the v33 reader and the machines on the same decoded actions.
   The test vectors give the expected raw words and destinations separately
   from the compiler's two legal wire representations. -/
namespace Checks.ScalarExecution
open Oath.BIR.Generic
open X64Structural (block)
set_option backward.match.sparseCases false

def switchRow (tag w : Nat) (keys : List Nat) : Option (List (Nat × Nat) × Instruction) := do
  let arms := keys.zipIdx 1 |>.flatMap fun (k,b) => Oath.Wasm.Structural.uleb 10 k ++ [b]
  let bytes := [2,0,tag,keys.length] ++ arms ++ [6]
  let l : V31.Layout := {types := [.number ⟨w,true⟩],slots := [],regs := [0],frame := 0,stop := bytes.length}
  let ((.switch 0 _ cases 6,i),[]) ← (V31.endBlock l 7).run bytes | none
  return (cases,i)

def switches : IO Unit := do
  for (tag,w) in [(4,8),(5,16),(6,32)] do
    let m := 2^w
    let raw := [m/2,m-7,m-1,0,11]
    let extended := [2^64-m/2,2^64-7,2^64-1,0,11]
    for bad in [[2*m-7],[m+11],[m-7,2^64-7],[0,0]] do
      require s!"i{w} malformed or duplicate cases {bad}" (switchRow tag w bad).isNone
    for keys in [raw,extended] do
      let some (arms,i) := switchRow tag w keys | throw (IO.userError s!"i{w} switch")
      require s!"i{w} normalized terminator and action"
        (arms == raw.zipIdx 1 && decide (i.action = .switch 0 arms 6))
      let code := block 0 0 [.copy (.reg 0) (.slot 0) false,i.action] ++
        block 0 1 [.literal 1 101,.ret 1] ++ block 0 2 [.literal 1 7,.ret 1] ++
        block 0 3 [.trap 5] ++ block 0 4 [.literal 1 41,.ret 1] ++
        block 0 5 [.literal 1 58,.ret 1] ++ block 0 6 [.literal 1 3,.ret 1]
      let wasm : Oath.Wasm.Structural.Program := ⟨0,[⟨0,1,1,2⟩],code⟩
      let x64 : Oath.X64.Structural.Program := ⟨0,[⟨0,[0],[w],[w,8],8⟩],code⟩
      for (a,dest,value) in [(m/2,1,101),(m-7,2,7),(m-1,3,0),(0,4,41),(11,5,58),(8,6,3)] do
        let label := s!"i{w} keys {keys}, input {a}, block {dest}"
        let entry := Scalars.start 0 [a] .contract
        let some (.run s,_) := Arrays.drive code 2 entry | throw (IO.userError label)
        let obs := if dest == 3 then OCV.Result.trap 5 (0,none) else .normal value
        let wa : Wasm.Structural.Result := if dest == 3 then .trap 5 else .returned value
        let xa := if dest == 3 then Oath.X64.Outcome.trap 5 else .normal value
        require (label ++ ": BIR") (s.frame.block == dest && s.frame.pc == 0 &&
          decide (OCV.run code 5 entry = some obs))
        require (label ++ ": Wasm") (Wasm.Structural.agrees wasm [a] wa)
        require (label ++ ": x86-64") (decide (X64Structural.run x64 [a] 128 = some xa))

def scalar (op : Nat) (binary : Bool) (a b : Nat) (action : Action) (want : Nat) : Bool :=
  let bool := !binary && op == 3
  let ty := bool.toNat
  let layout : V31.Layout :=
    {types := [.number ⟨8,true⟩,.boolean],slots := [],frame := 0,stop := 0
     regs := [ty,ty,if binary && op == 26 then 1 else ty]}
  let bytes := if binary then [0,0,5,2,ty,op,0,1,0,0] else [0,0,4,2,ty,op,0,0,0]
  (Multisite.row bytes layout).any fun (decoded,_) =>
    let code := block 0 0 [.literal 0 a,.literal 1 b,decoded,.ret 2]
    decide (decoded = action ∧ Scalars.run code (Scalars.start 0 [] .contract) 4 = some (.word want))

-- A StorePlace into a buffer field asks for a replacement value. Supply
-- a shorter buffer and check the new slot, the other slot and the PC.
def store : Bool :=
  (Multisite.row ([0,0,35] ++ Multisite.vecField ++ [0,0,0])).any fun (action,_) =>
    let s := Multisite.guardState
    match execute [] .contract s .empty {action} with
    | .assign dst w =>
      let v := Datum.buffer (.word 8) 1 (fun _ => .word 73)
      match Packets.next (i := .run s) (.assign dst w) v with
      | .run u =>
        match u.frame.get (.slot 0),u.frame.get (.slot 1) with
        | some (.buffer (.word 8) 1 get),some (.owned 8 2 _) =>
          decide (action = .pureStore 0) && u.frame.pc == 1 && (get 0 matches .word 73)
        | _,_ => false
      | _ => false
    | _ => false

def tests : IO Unit := do
  switches
  let t : Integer := ⟨8,true⟩
  for (a,b,expected) in [(249,3,0),(6,6,1),(4,249,1)] do
    require "signed >=" (scalar 26 true a b (.binary 2 t 26 0 1) expected)
  require "proved multiply" (scalar 29 true 249 3 (.guard (.arithmetic 2 t .mul 0 1) .proved) 235)
  require "proved right shift" (scalar 33 true 236 2 (.guard (.arithmetic 2 t .shr 0 1) .proved) 251)
  for (a,z) in [(0,1),(1,0)] do
    require "Boolean complement" (scalar 3 false a 0 (.complement 2 1 0) z)
  for (op,action) in [(0,Action.guard (.arithmetic 2 t .neg 0 0) .checked),
      (1,.negWrap 2 t 0),(9,.guard (.arithmetic 2 t .neg 0 0) .proved)] do
    require s!"negation {op}" (scalar op false 7 0 action 249 && scalar op false 249 0 action 7)
  require "StorePlace pure assignment" store
  IO.println "Checked signed v33 switches in BIR, Wasm and x86-64, scalar rows and StorePlace"

end Checks.ScalarExecution
