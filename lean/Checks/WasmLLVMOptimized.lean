import Oath.Wasm.LLVM.Optimized.Sound

/- Small controls for the same memory and arithmetic correspondence
   used on release modules. Keep the concrete modules in compiled tests. -/
namespace Checks.Wasm.Optimized
open Oath.Wasm Oath.Wasm.LLVM Oath.Wasm.LLVM.Optimized
set_option backward.match.sparseCases false

def spec : Spec := ⟨[],0,1,128,.i32⟩
def window : Window := ⟨16,80⟩

def mem : Memory := ⟨1,1,by decide,by decide,fun _ => 0⟩
def context : Context := ⟨⟨⟨{},some mem,[word .i32 80],[],[],false,[]⟩,mem,32⟩,
  spec,{stack := window},[]⟩

def operandsAt (ns : List Nat) (sp : Nat) : Loops.T :=
  let f : Definition := ⟨0,0,⟨[],[]⟩,⟨[],[.finish]⟩⟩
  {frame := ⟨f,[],[],ns.map (fun n => ⟨.i32,.num n⟩),[]⟩,globals := [word .i32 sp]}

def copyAt (dst src n : Nat) :=
  let s := operandsAt [n,src,dst] 32
  let l : Optimized.Layout := {shadow := mem,regions := [⟨src,.fill n (.num 0) (by decide)⟩]}
  (context.bulk s l true).isSome

def bulk := copyAt 32 56 24 && !copyAt 32 55 24 && !copyAt 32 56 25 &&
  !copyAt 16 56 24 && !copyAt (2^32-4) 56 8

def frames :=
  let nested : Optimized.Layout := {shadow := mem,ceilings := [48,80]}
  let put := fun a => (context.bulk (operandsAt [16,0,a] 32) nested false).isSome
  let report := fun a => (context.report (operandsAt [2,0] 32) nested ⟨2,a⟩).isSome
  put 32 && !put 16 && !put 33 && !put 48 && !report 145 && report 144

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

def pairs :=
  let x := D.answers 0
  let y := D.splat (.param 64 0)
  let z := D.arith x y 19
  (File.paired [z.facts 2] 19 x y).isSome && (File.paired [(z.facts 2).reverse] 19 x y).isNone &&
    (File.paired [z.facts 2] 19 y x).isNone && (File.paired [z.facts 2] 18 x y).isNone

def controls := [bulk,frames,shape,operands,grouping,lanes,pairs]

end Checks.Wasm.Optimized
