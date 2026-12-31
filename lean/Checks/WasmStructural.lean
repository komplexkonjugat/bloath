import Oath.Wasm.Sound
import Checks.Arrays

/- Small generic BIR programs for checking the complete byte binding.
   The edits preserve section sizes, instruction boundaries and types.
   In particular the dropped call leaves its i64 argument on the stack. -/
namespace Checks.Wasm.Structural
open Oath.Wasm Oath.Wasm.Structural
open Oath.BIR.Generic (Action Code)
set_option backward.match.sparseCases false

def rows (f b : Nat) (ops : List Action) : Code :=
  ops.zipIdx.map fun (a,i) => (⟨f,b,i⟩,{action := a})

def recursive : Program := ⟨7,[⟨7,1,1,3⟩],
  rows 7 0 [.copy (.reg 0) (.slot 0) false,.branch 0 1 2] ++
  rows 7 1 [.literal 0 0,.direct 1 8 7 [⟨.reg 0,[],0,.leaf (.word 8)⟩] [69],
    .complement 2 8 1,.ret 2] ++
  rows 7 2 [.literal 2 37,.ret 2]⟩

def doubling : Program := ⟨0,[⟨0,1,1,2⟩],rows 0 0 [.copy (.reg 0) (.slot 0) false,
  .guard (.arithmetic 1 ⟨64,false⟩ .add 0 0) .checked,.ret 1]⟩

-- Require a successful emission and a valid edited module. Pin the
-- original instructions at each offset before testing rejection.
def refused (p : Program) (offset : Nat) (before after : Bytes) : Bool :=
  (Oath.Wasm.Structural.emit p).any fun bs =>
    let edited := bs.take offset ++ after ++ bs.drop (offset + before.length)
    (bs.drop offset).take before.length == before && (validate edited).isSome && !check p edited

def wrongBranch := refused recursive 64 [0x42,1] [0x42,2]
def wrongCode := refused doubling 78 [0x41,1] [0x41,2]
def noCall := refused recursive 90 [0x10,0] [0x01,0x01]
def wrongPC := refused recursive 72 [0x21,4] [0x21,1]

abbrev Result := Oath.Wasm.Structural.Answer

def source (p : Program) (xs : List Nat) : Option Result := do
  let c ← Arrays.drive p.code 1000 (initial p xs)
  match ← Scalars.run p.code c 0 with
  | .word n => return .returned n
  | .trap k .. => return .trap k
  | _ => none

def target (bs : Bytes) (xs : List Nat) : Option Result := do
  let t ← run 4000 (← start bs Oath.Wasm.Structural.runName (xs.map raw))
  match t.control with
  | .returned [v] =>
    guard (v.ty == .i64 && t.store.stores.isEmpty)
    return .returned v.bits
  | .trapped .unreachable =>
    let [k+1,o,f,0] ← (← t.store.memory).record 0 | none
    guard (t.trapOK 0 ⟨k,o,f⟩)
    return .trap k
  | _ => none

def agrees (p : Program) (xs : List Nat) (answer : Result) : Bool :=
  (Oath.Wasm.Structural.emit p).any fun bs => decide (source p xs = some answer ∧ target bs xs = some answer)

theorem recursive_result : agrees recursive [1] (.returned 218) = true := by decide +kernel
theorem overflow_result : agrees doubling [2^63] (.trap 0) = true := by decide +kernel

end Checks.Wasm.Structural
