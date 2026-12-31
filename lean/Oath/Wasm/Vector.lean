import Oath.Wasm.Numeric

/- Fixed-width SIMD. Lane zero occupies the least significant bits.
   Memory operations share the scalar machine's range checks. -/
namespace Oath.Wasm.V128
open BIR.Generic (FP Integer bits)
open Numeric
set_option backward.match.sparseCases false

def elementType (op : Nat) : Val :=
  if op = 0x12 || op = 0x1d || op = 0x1e then .i64
  else if op = 0x13 || op = 0x1f || op = 0x20 then .f32
  else if op = 0x14 || op = 0x21 || op = 0x22 then .f64
  else .i32

def rounding : Nat → Option (FP × Nat)
  | 0x67 => some (.f32,2) | 0x68 => some (.f32,3)
  | 0x69 => some (.f32,4) | 0x6a => some (.f32,5)
  | 0x74 => some (.f64,2) | 0x75 => some (.f64,3)
  | 0x7a => some (.f64,4) | 0x94 => some (.f64,5)
  | _ => none

def effect (op : Nat) (arg : VectorArg) : Option Effect := do
  guard (op < 256 && !reserved.contains op)
  match arg with
  | .memory _ => return if op = 11 then ⟨[.v128,.i32],[]⟩ else unary .i32 .v128
  | .memoryLane .. => return ⟨[.v128,.i32],if op < 0x58 then [.v128] else []⟩
  | .raw _ => return if op = 12 then ⟨[],[.v128]⟩ else binary .v128 .v128
  | .lane _ =>
    if [0x17,0x1a,0x1c,0x1e,0x20,0x22].contains op then
      return ⟨[elementType op,.v128],[.v128]⟩
    return unary .v128 (elementType op)
  | .plain =>
    if 0x0f ≤ op && op ≤ 0x14 then return unary (elementType op) .v128
    if op = 0x52 then return ⟨[.v128,.v128,.v128],[.v128]⟩
    if op = 0x53 then return unary .v128 .i32
    if op = 0x4d || op = 0x5e || op = 0x5f || (rounding op).isSome ||
        (0x7c ≤ op && op < 0x80) || [0xe0,0xe1,0xe3,0xec,0xed,0xef].contains op ||
        0xf8 ≤ op then return unary .v128 .v128
    if 0x60 ≤ op && op < 0xe0 then
      let k := op%32
      if k = 3 || k = 4 then return unary .v128 .i32
      if 11 ≤ k && k ≤ 13 then return ⟨[.i32,.v128],[.v128]⟩
      if k < 2 || op = 0x62 || (7 ≤ k && k ≤ 10) then return unary .v128 .v128
    return binary .v128 .v128

def build (width : Nat) (fn : Nat → Nat) := pack width ((List.range (128/width)).map fn)

def replaceLane (w a i x : Nat) := build w fun j => if i = j then x else laneBits w a j

def widen (dst src x : Nat) (sgn : Bool) :=
  if sgn then encode dst (signedWord src x) else x

def loaded (op x : Nat) : Nat :=
  if 1 ≤ op && op ≤ 6 then
    let w := 8 * 2^((op-1)/2)
    build (w*2) fun i => widen (w*2) w (laneBits w x i) (op%2 == 1)
  else if 7 ≤ op && op ≤ 10 then build (8 * 2^(op-7)) fun _ => x
  else x

def intWidth (op : Nat) := 8 * 2^((op-0x60)/32)

def operand (w a i : Nat) (sgn : Bool) : Int :=
  Integer.value ⟨w,sgn⟩ (laneBits w a i)

def clamp (w : Nat) (sgn : Bool) (x : Int) : Nat :=
  let lim : Int := if sgn then 2^(w-1) else 2^w
  let lo := if sgn then -lim else 0
  encode w (if x < lo then lo else if lim ≤ x then lim-1 else x)

def intUnary (op a : Nat) : Nat :=
  let w := intWidth op
  let k := op%32
  if k = 3 then ((unpack w (128/w) a).all (· != 0)).toNat
  else if k = 4 then pack 1 ((unpack w (128/w) a).map (· / 2^(w-1)))
  else if 0x7c ≤ op && op ≤ 0x7f then
    let s := if op < 0x7e then 8 else 16
    let get := fun i => operand s a i (op%2 == 0)
    build (s*2) fun i => encode (s*2) (get (2*i) + get (2*i+1))
  else build w fun i =>
    let x := operand w a i true
    if k = 0 then x.natAbs else if k = 1 then encode w (-x)
    else if k = 2 then popcount w (laneBits w a i)
    else encode w (operand (w/2) a (if k%2 = 1 then i else i+128/w) (k < 9))

def intBinary (op a b : Nat) : Nat :=
  let w := intWidth op
  let k := op%32
  build w fun i =>
    let x := laneBits w a i
    let y := laneBits w b i
    let sx := signedWord w x
    let sy := signedWord w y
    if k = 2 then clamp 16 true ((sx*sy + 16384) / 32768)
    else if k = 5 || k = 6 then
      let j := 64/w
      clamp w (k == 5) (if i < j then operand (2*w) a i true else operand (2*w) b (i-j) true)
    else if k = 11 then x*2^(b%w)
    else if k = 12 then encode w (sx / 2^(b%w))
    else if k = 13 then x/2^(b%w)
    else if k = 14 then x+y
    else if k = 15 then clamp w true (sx+sy)
    else if k = 16 then Nat.min (2^w-1) (x+y)
    else if k = 17 then 2^w+x-y
    else if k = 18 then clamp w true (sx-sy)
    else if k = 19 then x-y
    else if k = 21 then x*y
    else if 0xd6 ≤ op && op ≤ 0xdb then
      let cmp := if op ≤ 0xd7 then op-0xd6 else 2+2*(op-0xd8)
      if intCompare w cmp x y then 2^w-1 else 0
    else if k = 22 then (if sx < sy then x else y)
    else if k = 23 then Nat.min x y
    else if k = 24 then (if sx > sy then x else y)
    else if k = 25 then Nat.max x y
    else if k = 26 then
      let mul := fun j => operand 16 a j true * operand 16 b j true
      encode 32 (mul (2*i) + mul (2*i+1))
    else if k = 27 then (x+y+1)/2
    else
      let j := if k%2 = 0 then i else i+128/w
      encode w (operand (w/2) a j (k < 30) * operand (w/2) b j (k < 30))

def floatMap (f : FP) (k a : Nat) : Calculation :=
  let x := build f.width fun i => floatUnary f k (laneBits f.width a i)
  if k < 2 then .exact x else .arithmetic f x

def one (op a : Nat) : Calculation :=
  if op ≤ 0x14 then .exact (build (8 * 2^(if op = 0x13 then 2 else Nat.min 3 (op-15))) fun _ => a)
  else if op = 0x4d then .exact (2^128-1-a)
  else if op = 0x53 then .exact (a != 0).toNat
  else if op = 0x5e then .arithmetic .f32 (build 32 fun i =>
    if i < 2 then FP.convert .f64 .f32 (laneBits 64 a i) else 0)
  else if op = 0x5f then .arithmetic .f64 (build 64 fun i => FP.convert .f32 .f64 (laneBits 32 a i))
  else if let some (f,k) := rounding op then floatMap f k a
  else if op < 0xe0 then .exact (intUnary op a)
  else if op < 0xf8 then
    let k := if op < 0xec then op-0xe0 else op-0xec
    floatMap (if op < 0xec then .f32 else .f64) (if k = 3 then 6 else k) a
  else
    let f : FP := if op < 0xfc then .f32 else .f64
    let sgn := op%2 == 0
    if op%4 < 2 then .exact (build 32 fun i =>
      if i*f.width < 128 then f.toInt 32 sgn (laneBits f.width a i) else 0)
    else .exact (build f.width fun i => f.fromInt (operand 32 a i sgn))

def two (op a b : Nat) : Calculation :=
  if op = 0x0e then .exact (build 8 fun i =>
    let j := laneBits 8 b i
    if j < 16 then laneBits 8 a j else 0)
  else if op < 0x41 then
    let k := op-0x23
    let w := 8 * 2^(k/10)
    .exact (build w fun i =>
      if intCompare w (k%10) (laneBits w a i) (laneBits w b i) then 2^w-1 else 0)
  else if op < 0x4d then
    let f : FP := if op < 0x47 then .f32 else .f64
    .exact (build f.width fun i =>
      if compareFloat f ((op-0x41)%6) (laneBits f.width a i) (laneBits f.width b i)
      then 2^f.width-1 else 0)
  else if op = 0x4e then .exact (bits (· && ·) 128 a b)
  else if op = 0x4f then .exact (bits (fun x y => x && !y) 128 a b)
  else if op = 0x50 then .exact (bits (· || ·) 128 a b)
  else if op = 0x51 then .exact (bits (· != ·) 128 a b)
  else if op < 0xe0 then .exact (intBinary op a b)
  else
    let f : FP := if op < 0xec then .f32 else .f64
    let k := if op < 0xec then op-0xe4 else op-0xf0
    let v := build f.width fun i =>
      let x := laneBits f.width a i
      let y := laneBits f.width b i
      if k < 6 then floatBinary f k x y
      else if f.predicate (if k = 6 then 23 else 25) y x then y else x
    if k < 6 then .arithmetic f v else .exact v

def evaluate (op : Nat) (arg : VectorArg) (args : Stack) : Option Calculation :=
  match arg,args with
  | .raw bs,[] => some (.exact (little bs))
  | .raw bs,[b,a] => some (.exact (pack 8 (bs.map (laneBits 8 (a.bits + 2^128*b.bits)))))
  | .lane i,[a] =>
    let w := 128 / lanes op
    let x := laneBits w a.bits i
    some (.exact (widen (elementType op).width w x (op == 0x15 || op == 0x18)))
  | .lane i,[b,a] => some (.exact (replaceLane (128 / lanes op) a.bits i b.bits))
  | .plain,[a] => some (one op a.bits)
  | .plain,[b,a] => some (two op a.bits b.bits)
  | .plain,[mask,b,a] =>
    some (.exact (bits (· && ·) 128 a.bits mask.bits + bits (fun x m => x && !m) 128 b.bits mask.bits))
  | _,_ => none

end Oath.Wasm.V128
