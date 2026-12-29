import Oath.Wasm.Float.Sound
import Checks.WasmLinear

/- Small kernel controls. Re-encode after changing the instruction stream
   so even length-changing mutations have the right section sizes. Each
   ordinary mutation must validate and give a different observed word. -/
namespace Checks.Wasm.Float
open Oath.Wasm Oath.Wasm.Structural.Float
open Oath.BIR.Generic (Action FP)
set_option backward.match.sparseCases false

def image (actions : List Action) (ws : List Nat := []) : Image :=
  ⟨⟨7,[],Structural.rows 7 0 actions⟩,ws⟩

def bytes := Oath.Wasm.Structural.Float.emit
def lit := Oath.Wasm.Structural.i64
def ops := Oath.Wasm.Structural.Linear.ops
def s32 := 0x7f800123
def s64 := 0x7ff0000000000123
def one32 := 0x3f800000
def one64 := 0x3ff0000000000000

def result (bs : Bytes) (args : List Nat) : Option Nat := do
  let t ← run 2048 (← start bs Oath.Wasm.Structural.runName (args.map Oath.Wasm.Structural.raw))
  let .returned [v] := t.control | none
  guard (v.ty == .i64 && !t.store.poisoned)
  return v.bits

def replace (old new : List Instr) : List Instr → Option (List Instr)
  | [] => none
  | i::is =>
    if (i::is).take old.length == old then some (new ++ (i::is).drop old.length)
    else (replace old new is).map (i :: ·)

def mutation (g : Image) (old new : List Instr) : Option Bytes := do
  let b ← g.body
  let m := moduleOf g b
  let [fn] := m.code | none
  let edited ← replace old new fn.ops
  Oath.Wasm.Structural.Float.encode {m with code := [{fn with ops := edited}]}

def refused (g : Image) (old new : List Instr) (args : List Nat) (a b : Nat) :=
  (bytes g).any fun bs => (mutation g old new).any fun other =>
    a != b && (validate other).isSome && !check g other &&
      result bs args == some a && result other args == some b

def input : Action := .copy (.reg 0) (.slot 0) false
def neutral (f : FP) (k unit : Nat) :=
  image [input,.literal 1 unit,.fp (.reg 2) (.binary f k 0 1),.ret 2] [f.width]

def rhs (f : FP) (k unit : Nat) := [lit unit] ++ ops (unpack f) ++ [.numeric (arithOp f k)]

def elided (f : FP) (k unit signal : Nat) :=
  refused (neutral f k unit) (rhs f k unit) [] [signal] f.nan signal

def elisions :=
  elided .f32 18 one32 s32 && elided .f64 16 0x8000000000000000 s64 &&
  elided .f32 17 0 s32 && elided .f64 19 one64 s64

def scalarChanged :=
  refused (neutral .f32 18 one32) [.numeric 0x94] [.numeric 0x92] [one32] one32 0x40000000

def singleton (bit : Nat) := image [input,.literal 1 one32,.literal 2 bit,.array 3 (some 1) [2],
  .simd (.reg 4) ⟨.f32,1⟩ (.splat 0) [],.simd (.reg 5) ⟨.f32,1⟩ (.splat 1) [],
  .simd (.reg 6) ⟨.f32,1⟩ (.select 3 4 5) [],.simd (.reg 7) ⟨.f32,1⟩ (.reduceAdd 6) [],.ret 7] [32]

def maskChanged := refused (singleton 1) [lit 1,.numeric 0xa7,.select none]
  [lit 0,.numeric 0xa7,.select none] [s32] s32 one32

-- A well-typed multiply immediately before returning the selected raw
-- bits is observable even when the operand is exactly positive one.
def quieted (g : Image) (expected : Nat) :=
  refused g exitOps (ops (unpack .f32) ++ rhs .f32 18 one32 ++
    ops (Oath.Wasm.Structural.Float.pack .f32) ++ exitOps)
    [s32] expected FP.f32.nan

def transported (op : FP.Op) := image [input,.fp (.reg 1) op,.ret 1] [32]
def quietCopy := quieted (image [input,.ret 0] [32]) s32
def quietCast := quieted (transported (.bitcast .f32 0)) s32
def quietNeg := quieted (transported (.neg .f32 0)) 0xff800123
def quietAbs := quieted (transported (.math .f32 1 0)) s32
def quietSelect := quieted (singleton 1) s32

def fold := image [input,.copy (.reg 1) (.slot 1) false,.copy (.reg 2) (.slot 2) false,
  .array 3 (some 32) [0,1,2],.simd (.reg 4) ⟨.f32,3⟩ (.fromArray 3) [],
  .simd (.reg 5) ⟨.f32,3⟩ (.reduceAdd 4) [],.ret 5] [32,32,32]

-- (2^25 + -2^25) + 1 = 1; 2^25 + (-2^25 + 1) = 0.
def reassociated :=
  let add := Instr.numeric 0x92
  let last := [Instr.localGet 2] ++ ops (unpack .f32)
  refused fold ([add] ++ last ++ [add]) (last ++ [add,add]) [0x4c000000,0xcc000000,one32] one32 0

def products := image [input,.literal 1 one32,
  .simd (.reg 2) ⟨.f32,2⟩ (.splat 0) [],.simd (.reg 3) ⟨.f32,2⟩ (.splat 1) [],
  .simd (.reg 4) ⟨.f32,2⟩ (.binary 18 2 3) [],.simd (.reg 5) ⟨.f32,2⟩ (.reduceAdd 4) [],.ret 5] [32]

def laneChanged :=
  refused products [.numeric 0x94] [.numeric 0x92] [one32] 0x40000000 0x40400000

def relaxed :=
  (bytes products).any fun bs =>
    (Linear.edit [0xbe,0x94,0xbc] [0xfd,0x80,0x02] bs).any fun other =>
      (decode other).isNone && !check products other

theorem reject_relaxed {k : Nat} (high : 0x100 ≤ k) (arg : VectorArg) (tail : Bytes) :
    instruction (.simd k arg) = none ∧ vectorOp k tail = none :=
  ⟨rfl,Oath.Wasm.relaxed high tail⟩

-- Noncanonical payloads are legal only at the arithmetic instruction.
-- Reinterpretation and the final integer return transport that reply.
def alternative := (bytes (neutral .f32 18 one32)).any fun bs =>
  (start bs Oath.Wasm.Structural.runName [Oath.Wasm.Structural.raw s32]).any fun s =>
    let reply : Nat → Option Nat := fun x => do
      let u ← Oath.Wasm.drive (List.replicate 6 Answer.usual ++ [.payload x]) s
      let v ← run 20 u
      let .returned [a] := v.control | none
      return a.bits
    (reply s32).isNone && reply 0xffc00123 == some 0xffc00123

theorem payload : alternative = true := by decide +kernel

end Checks.Wasm.Float
