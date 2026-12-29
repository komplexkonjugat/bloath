import Oath.Wasm.Values

/- Scalar effects and canonical computations. The result distinguishes
   an actual Wasm arithmetic trap from an unsupported instruction or a
   malformed stack. Only arithmetic float results open a choice. -/
namespace Oath.Wasm
open BIR.Generic (FP Integer bits)
set_option backward.match.sparseCases false

inductive Calculation where
  | exact (x : Nat)
  | arithmetic (format : FP) (x : Nat)
  | trap

namespace Numeric

def unary (a b : Val) : Effect := ⟨[a],[b]⟩
def binary (a b : Val) : Effect := ⟨[a,a],[b]⟩

def truncType (k : Nat) : Effect :=
  unary (if k%4 < 2 then .f32 else .f64) (if k < 4 then .i32 else .i64)

def effect (op : Nat) : Option Effect := do
  guard (0x45 ≤ op ∧ op ≤ 0xc4)
  if op = 0x45 then return unary .i32 .i32
  if op ≤ 0x4f then return binary .i32 .i32
  if op = 0x50 then return unary .i64 .i32
  if op ≤ 0x5a then return binary .i64 .i32
  if op ≤ 0x60 then return binary .f32 .i32
  if op ≤ 0x66 then return binary .f64 .i32
  if op ≤ 0x69 then return unary .i32 .i32
  if op ≤ 0x78 then return binary .i32 .i32
  if op ≤ 0x7b then return unary .i64 .i64
  if op ≤ 0x8a then return binary .i64 .i64
  if op ≤ 0x91 then return unary .f32 .f32
  if op ≤ 0x98 then return binary .f32 .f32
  if op ≤ 0x9f then return unary .f64 .f64
  if op ≤ 0xa6 then return binary .f64 .f64
  match op with
  | 0xa7 => return unary .i64 .i32
  | 0xac | 0xad => return unary .i32 .i64
  | 0xb2 | 0xb3 | 0xbe => return unary .i32 .f32
  | 0xb4 | 0xb5 => return unary .i64 .f32
  | 0xb6 => return unary .f64 .f32
  | 0xb7 | 0xb8 => return unary .i32 .f64
  | 0xb9 | 0xba | 0xbf => return unary .i64 .f64
  | 0xbb => return unary .f32 .f64
  | 0xbc => return unary .f32 .i32
  | 0xbd => return unary .f64 .i64
  | 0xc0 | 0xc1 => return unary .i32 .i32
  | 0xc2 | 0xc3 | 0xc4 => return unary .i64 .i64
  | _ => return truncType (if op ≤ 0xab then op-0xa8 else op-0xae+4)

def encode (w : Nat) (x : Int) := Integer.encode ⟨w,true⟩ x

def ctz : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => if x%2 = 1 then 0 else 1 + ctz n (x/2)

def popcount : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2 + popcount n (x/2)

def intCompare (w k a b : Nat) : Bool :=
  let x := signedWord w a
  let y := signedWord w b
  match k with
  | 0 => a == b | 1 => a != b
  | 2 => x < y | 3 => a < b | 4 => x > y | 5 => a > b
  | 6 => x ≤ y | 7 => a ≤ b | 8 => x ≥ y | _ => a ≥ b

def integer (w k a b : Nat) : Calculation :=
  let x := signedWord w a
  let y := signedWord w b
  let n := b%w
  let m := 2^w
  if 6 ≤ k ∧ k ≤ 9 ∧ b = 0 then .trap
  else if k = 6 ∧ a = m/2 ∧ b = m-1 then .trap
  else .exact (match k with
    | 3 => a+b | 4 => m+a-b | 5 => a*b
    | 6 => encode w (x.tdiv y) | 7 => a/b
    | 8 => encode w (x.tmod y) | 9 => a%b
    | 10 => bits (· && ·) w a b
    | 11 => bits (· || ·) w a b
    | 12 => bits (· != ·) w a b
    | 13 => a*2^n | 14 => encode w (x / 2^n) | 15 => a/2^n
    | 16 => a*2^n + a/2^(w-n)
    | _ => a/2^n + a*2^(w-n))

def compareFloat (f : FP) (k a b : Nat) : Bool :=
  f.predicate (match k with
    | 0 => 21 | 1 => 22 | 2 => 23 | 3 => 25 | 4 => 24 | _ => 26) a b

def nearest (f : FP) (a : Nat) : Nat :=
  let m := f.mag a
  if f.infinity < m then f.nan else if m = f.infinity then a else
  let n := f.units m
  let q := FP.nearest (n/f.scale) (2 * (n%f.scale)) f.scale
  f.round (f.negative a) (q*f.scale) 1

-- Offsets from f32.abs or f64.abs. Sign changes use the raw word.
def floatUnary (f : FP) (k a : Nat) : Nat :=
  match k with
  | 0 => f.mag a
  | 1 => f.negate a
  | 2 => f.math 3 a
  | 3 => f.math 2 a
  | 4 => f.math 4 a
  | 5 => nearest f a
  | _ => f.math 0 a

-- min and max distinguish the two zeros. copysign preserves the payload.
def floatBinary (f : FP) (k a b : Nat) : Nat :=
  if k < 4 then f.binary (16+k) a b
  else if k = 6 then f.sign (f.negative b) (f.mag a)
  else if f.infinity < f.mag a ∨ f.infinity < f.mag b then f.nan
  else if f.mag a = 0 ∧ f.mag b = 0 then
    f.sign (if k = 4 then f.negative a || f.negative b else f.negative a && f.negative b) 0
  else if f.predicate (if k = 4 then 23 else 25) a b then a else b

def truncate (k a : Nat) (saturate : Bool) : Calculation :=
  let f : FP := if k%4 < 2 then .f32 else .f64
  let t : Integer := ⟨if k < 4 then 32 else 64,k%2 == 0⟩
  if saturate then .exact (f.toInt t.bits t.signed a)
  else if f.infinity ≤ f.mag a then .trap
  else
    let n : Int := f.units (f.mag a) / f.scale
    let x := if f.negative a then -n else n
    if t.fits x then .exact (t.encode x) else .trap

def convert (op a : Nat) : Calculation :=
  if op = 0xa7 || op = 0xad || (0xbc ≤ op && op ≤ 0xbf) then .exact a
  else if op = 0xac then .exact (encode 64 (signedWord 32 a))
  else if op ≤ 0xab then truncate (op-0xa8) a false
  else if op ≤ 0xb1 then truncate (op-0xae+4) a false
  else if op = 0xb6 then .arithmetic .f32 (FP.convert .f64 .f32 a)
  else if op = 0xbb then .arithmetic .f64 (FP.convert .f32 .f64 a)
  else if op < 0xbc then
    let f : FP := if op < 0xb6 then .f32 else .f64
    let k := if op < 0xb6 then op-0xb2 else op-0xb7
    let t : Integer := ⟨if k < 2 then 32 else 64,k%2 == 0⟩
    .exact (f.fromInt (t.value a))
  else
    let w := if op = 0xc0 || op = 0xc2 then 8 else if op = 0xc4 then 32 else 16
    .exact (encode (if op < 0xc2 then 32 else 64) (signedWord w (a%2^w)))

def one (op a : Nat) : Calculation :=
  if op = 0x45 || op = 0x50 then .exact (a == 0).toNat
  else if op ≤ 0x7b then
    let w := if op ≤ 0x69 then 32 else 64
    let k := if op ≤ 0x69 then op-0x67 else op-0x79
    .exact (if k = 0 then (if a = 0 then w else w-1-a.log2)
      else if k = 1 then ctz w a else popcount w a)
  else if op < 0xa7 then
    let f : FP := if op ≤ 0x91 then .f32 else .f64
    let k := if op ≤ 0x91 then op-0x8b else op-0x99
    let x := floatUnary f k a
    if k < 2 then .exact x else .arithmetic f x
  else convert op a

def two (op a b : Nat) : Calculation :=
  if op ≤ 0x4f then .exact (intCompare 32 (op-0x46) a b).toNat
  else if op ≤ 0x5a then .exact (intCompare 64 (op-0x51) a b).toNat
  else if op ≤ 0x60 then .exact (compareFloat .f32 (op-0x5b) a b).toNat
  else if op ≤ 0x66 then .exact (compareFloat .f64 (op-0x61) a b).toNat
  else if op ≤ 0x78 then integer 32 (op-0x67) a b
  else if op ≤ 0x8a then integer 64 (op-0x79) a b
  else
    let f : FP := if op ≤ 0x98 then .f32 else .f64
    let k := if op ≤ 0x98 then op-0x92 else op-0xa0
    let x := floatBinary f k a b
    if k = 6 then .exact x else .arithmetic f x

theorem sign_transport (a : Nat) :
    one 0x8b a = .exact (FP.f32.mag a) ∧ one 0x8c a = .exact (FP.f32.negate a) ∧
    one 0x99 a = .exact (FP.f64.mag a) ∧ one 0x9a a = .exact (FP.f64.negate a) ∧
    one 0xbc a = .exact a ∧ one 0xbd a = .exact a ∧
    one 0xbe a = .exact a ∧ one 0xbf a = .exact a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Numeric
end Oath.Wasm
