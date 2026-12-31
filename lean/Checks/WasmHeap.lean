import Oath.Wasm.Heap.Sound
import Checks.WasmLinear

/- Small fixed kernel checks independent of the interpreter fixtures.
   The byte mutations retain a well-typed Wasm module in every case. -/
namespace Checks.Wasm.Heap
open Oath.Wasm Oath.Wasm.Structural.Heap
open Oath.BIR.Generic (Action)
set_option backward.match.sparseCases false

def image (actions : List Action) (arity : Nat := 0) : Image :=
  ⟨⟨7,[],Structural.rows 7 0 actions⟩,arity⟩

def empty : List Action :=
  [.empty 0 (.word 8),.copy (.slot 0) (.reg 0) true,.literal 1 0]

def bytes := Oath.Wasm.Structural.Heap.emit

def attempt (g : Image) (host : Service := banks) (args : List Nat := []) : Option State := do
  run host 400 (← startWith (← bytes g) blank args)

def exactTrap (g : Image) :=
  (attempt g).any fun t => t.trapOK 0 ⟨3,0xffffffff,7⟩

def bounds (op : Oath.BIR.Generic.Check) :=
  image (empty ++ [.guard op .checked,.drop 0,.ret 1])

def badGet := exactTrap (bounds (.bufGet 2 0 1 8 false))
def badSet := exactTrap (bounds (.bufSet 0 1 1 8 false))
def badPop := exactTrap (bounds (.bufPop 2 0 8))
def badByte := exactTrap (image [.strConst 0 [0,255],.literal 1 2,.guard (.strByte 2 0 1) .checked,.ret 2])

def invalidated :=
  (bytes (image (empty ++ [.drop 0,.bufLen 2 0 (.word 8) false,.ret 2]))).isNone &&
  (bytes (image (empty ++ [.drop 0,.drop 0,.ret 1]))).isNone &&
  (bytes (image (empty ++ [.copy (.slot 1) (.reg 0) true,.drop 1,.drop 0,.ret 1]))).isNone &&
  (bytes (image (empty ++ [.copy (.slot 1) (.slot 0) false,.drop 1,.drop 0,.ret 1]))).isNone &&
  (bytes (image (empty ++ [.ret 1]))).isNone

def lifecycle := image (empty ++ [.resize (.push 0 1 8),.drop 0,.ret 1])

def broken :=
  (attempt lifecycle (fun _ => none)).isNone &&
  (attempt lifecycle (fun q => if q.op = 1 then none else banks q)).isNone &&
  (attempt lifecycle (fun q => if q.op = 2 then some 0 else banks q)).isNone &&
  (attempt lifecycle (fun q => if q.op = 1 then some q.old else banks q)).isNone

def overlaps :=
  [1,15,16,literals,heapStart-1,heapStop-1,heapStop,stackTop,2^32].all
    (fun p => (checked (fun _ => some p) (alloc 2)).isNone) &&
  (checked (fun _ => some (heapStart+7)) (grow heapStart 8 9)).isNone &&
  (checked (fun _ => some heapStart) (grow (heapStart+8) 1 9)).isNone &&
  checked (fun _ => some (heapStart+8)) (grow heapStart 8 9) == some (heapStart+8)

def denied :=
  (attempt lifecycle (fun q => if q.op = 1 then some 0 else banks q)).any fun t =>
    t.store.poisoned && (t.control matches .trapped .memory) &&
      t.store.memory.any (fun m => m.record 0 == some [0,0,0,0])

def sample := image [.literal 0 1,.literal 1 47,.resize (.filled 2 0 1 8),
  .copy (.slot 0) (.reg 2) true,.literal 3 0,.literal 4 91,
  .guard (.bufSet 0 3 4 8 false) .proved,.guard (.bufGet 5 0 3 8 false) .proved,
  .drop 0,.ret 5]

def refused (g : Image) (old new : Bytes) :=
  (bytes g).any fun bs => (Linear.edit old new bs).any fun other =>
    (validate other).isSome && !check g other

def changedLoad := refused sample [0x31,0,0] [0x31,0,1]
def changedStore := refused sample [0x3c,0,0] [0x3c,0,1]
def changedService := refused lifecycle [0x10,1] [0x10,0]

def result :=
  (attempt sample).any fun t => match t.control with
    | .returned [v] => v.ty == .i64 && v.bits == 91
    | _ => false

theorem sample_result : result = true := by decide +kernel

end Checks.Wasm.Heap
