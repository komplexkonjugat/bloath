import Oath.Wasm.LLVM.Optimized.Sound

/- Small controls for the same monitor and arithmetic correspondence
   used on release modules. Keep the concrete modules in compiled tests. -/
namespace Checks.Wasm.Optimized
open Oath.Wasm Oath.Wasm.LLVM Oath.Wasm.LLVM.Optimized
set_option backward.match.sparseCases false

def spec : Spec := ⟨[],0,1,128,.i32⟩
def window : Window := ⟨16,80⟩

def cursor : Cursor :=
  let f : Definition := ⟨0,0,⟨[],[]⟩,⟨[],[.finish]⟩⟩
  ⟨⟨{},none,[word .i32 32],[],[],false,[]⟩,[],⟨f,[],[],[],[]⟩,[]⟩

def copyAt (dst src n : Nat) :=
  (memoryEvents window spec cursor .memoryCopy ([n,src,dst].map (word .i32))).isSome

def bulk := copyAt 32 56 24 && !copyAt 32 55 24 && !copyAt 32 56 25 &&
  !copyAt 16 56 24 && !copyAt (2^32-4) 56 8

def writeAt (c : Cursor) (dst : Nat) :=
  memoryEvents window spec c (.access 0x36 ⟨2,dst⟩) [word .i32 2,word .i32 0]

def frames :=
  let nested := {cursor with callers := [cursor.frame]}
  (writeAt cursor 32).isSome && (writeAt nested 32).isNone && (writeAt nested 145).isNone &&
    decide (writeAt nested 144 = some [.report 144 2])

def shape :=
  let mul := Instr.simd 0xe6 .plain
  supported [mul,.finish] && !supported [.loop .empty,mul,mul,.finish,mul,.finish] &&
    !supported [.simd 1 (.memory ⟨0,0⟩),mul,.finish] &&
    !supported [.block .empty,.brIf 0,mul,.finish,.numeric 0x94,.finish]

def operands :=
  let x := E.param 32 0
  let y := E.param 32 1
  (align .f32 18 x y (.bin (.fp .f32 18) y x)).isSome &&
    (align .f32 17 x y (.bin (.fp .f32 17) y x)).isNone &&
    (align .f32 17 x (.num 0x3f800000) (.bin (.fp .f32 16) x (.num 0xbf800000))).isSome &&
    (align .f32 18 x (.num 0x3f800000) x).isNone

def plus (x y : E) (i : Nat) : Facts := [.produced .f32 (.bin (.fp .f32 16) x y) i]

def grouping :=
  let q := Q.mk (.param 32 0) (.param 32 1) (.param 32 2) (.param 32 3)
  let ab := plus q.a q.b 0
  let abc := plus q.c (.reply .f32 0) 1
  let last := plus q.d (.reply .f32 1) 2
  let cd := plus q.c q.d 1
  let pair := plus (.reply .f32 0) (.reply .f32 1) 2
  (reduce [ab,abc,last] q).isSome && (reduce [ab,cd,pair] q).isNone &&
    (reduce [ab,abc] q).isNone && (reduce [ab,abc,plus q.c (.reply .f32 1) 2] q).isNone

def lanes :=
  let x := Q.answers 0
  let y := Q.splat (.param 32 0)
  let z := arith x y 18
  let changed := {z with c := z.d}
  (vector [z.facts 4] 18 x y).isSome && (vector [changed.facts 4] 18 x y).isNone &&
    (vector [z.facts 4] 16 x y).isNone && (vector [(z.facts 4).take 3] 18 x y).isNone

def controls := [bulk,frames,shape,operands,grouping,lanes]

end Checks.Wasm.Optimized
