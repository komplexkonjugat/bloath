import Oath.X64.LLVM.Calls.Convert

namespace Oath.X64.LLVM.Calls
open Arch
open Oath.X64.LLVM.Target (Image)
set_option backward.match.sparseCases false

def zeroUpper (e : Image) (q : Bank) (vex : Bool) : Transition e q (basic vex .zeroupper []) :=
  exactOp e q _ (q.forget q.file) rfl (by
    intro b j m _ _ v
    exact ⟨m.clear false,rfl,v.forget {v.rel with vec := fun i => v.rel.vec i} v.safe⟩)

def floats (e : Image) (q : Bank) (vex : Bool) : (op : Mnemonic) → (os : List Operand) →
    Option (Transition e q (basic vex op os))
  | .addss,[d,a,b] => binaryOp e q vex .f32 16 d a b
  | .subss,[d,a,b] => binaryOp e q vex .f32 17 d a b
  | .mulss,[d,a,b] => binaryOp e q vex .f32 18 d a b
  | .divss,[d,a,b] => binaryOp e q vex .f32 19 d a b
  | .addsd,[d,a,b] => binaryOp e q vex .f64 16 d a b
  | .subsd,[d,a,b] => binaryOp e q vex .f64 17 d a b
  | .mulsd,[d,a,b] => binaryOp e q vex .f64 18 d a b
  | .divsd,[d,a,b] => binaryOp e q vex .f64 19 d a b
  | .addss,[d,b] => binaryOp e q vex .f32 16 d d b
  | .subss,[d,b] => binaryOp e q vex .f32 17 d d b
  | .mulss,[d,b] => binaryOp e q vex .f32 18 d d b
  | .divss,[d,b] => binaryOp e q vex .f32 19 d d b
  | .addsd,[d,b] => binaryOp e q vex .f64 16 d d b
  | .subsd,[d,b] => binaryOp e q vex .f64 17 d d b
  | .mulsd,[d,b] => binaryOp e q vex .f64 18 d d b
  | .divsd,[d,b] => binaryOp e q vex .f64 19 d d b
  | .ucomiss,[a,z] => compare e q .f32 a z
  | .ucomisd,[a,z] => compare e q .f64 a z
  | .cvttss2si,[.reg d w false,a] => cvtt e q .f32 d w a
  | .cvttsd2si,[.reg d w false,a] => cvtt e q .f64 d w a
  | .setcc 7,[.reg d 8 false] => seta e q vex d
  | .mov,[.reg d w false,.imm x k] => immediate e q vex d w x k
  | .cmov 6,[.reg d w false,.reg a n false] =>
    if h : n = w then h.symm ▸ upper e q vex d a w else none
  | .cmov 11,[.reg d w false,.reg a n false] =>
    if h : n = w then h.symm ▸ signed e q vex d a w else none
  | _,_ => none

def moves (e : Image) (q : Bank) (vex : Bool) : (op : Mnemonic) → (os : List Operand) →
    Option (Transition e q (basic vex op os))
  | .movaps,[.mem a 128,.vec src 128] => spill e q vex a src
  | .movaps,[.vec d 128,.mem a 128] => reload e q vex d a
  | .movss,[.mem a 32,b] => scalarStore e q vex a 32 b (by decide)
  | .movsd,[.mem a 64,b] => scalarStore e q vex a 64 b (by decide)
  | .movss,[.vec d 128,.mem a 32] => scalarLoad e q vex d 32 (.mem a 32) (by decide) true
  | .movsd,[.vec d 128,.mem a 64] => scalarLoad e q vex d 64 (.mem a 64) (by decide) true
  | .movd,[.vec d 128,b] => scalarLoad e q vex d 32 b (by decide) false
  | .movq,[.vec d 128,b] => scalarLoad e q vex d 64 b (by decide) false
  | .movd,[.reg d 32 false,a] => bitsOut e q vex d 32 a (by decide)
  | .movq,[.reg d 64 false,a] => bitsOut e q vex d 64 a (by decide)
  | .zeroupper,[] => some (zeroUpper e q vex)
  | _,_ => none

def simd (e : Image) (q : Bank) : (op : Mnemonic) → (os : List Operand) →
    Option (Transition e q (basic true op os))
  | .broadcastss,[.vec d n,.mem a 32] => broadcast e q d n a
  | .extractf128,[.vec d 128,.vec a 256,.imm 1 k] => extract e q d a 32 k <|> extract e q d a 64 k
  | .shufps,[.vec d 128,.vec a 128,.vec b 128,.imm 255 k] =>
    if h : a = b then h ▸ lastLane e q d a k else none
  | .mulps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact packedOp e q true 18 d n a b else none
  | .addps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact packedOp e q true 16 d n a b else none
  | .subps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact packedOp e q true 17 d n a b else none
  | .divps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact packedOp e q true 19 d n a b else none
  | .maxps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact extrema e q .f32 true true d n a b else none
  | .minps,[.vec d n,.vec a u,.vec b v] =>
    if h : u = n ∧ v = n then by rw [h.1,h.2]; exact extrema e q .f32 true false d n a b else none
  | _,_ => none

def numeric (e : Image) (q : Bank) (vex : Bool) (op : Mnemonic) (os : List Operand) :
    Option (Transition e q (basic vex op os)) :=
  moves e q vex op os <|> floats e q vex op os <|> match vex with
    | true => simd e q op os
    | false => none

end Oath.X64.LLVM.Calls
