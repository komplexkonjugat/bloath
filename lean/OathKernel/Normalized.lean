import OathKernel.ClassKeys
import OathKernel.StructuredCuts

/- One goal per source operation. Each goal retains both results for
   every class in order, even when the proof uses a shared pair. The
   arithmetic models describe these normalized source operations only. -/
namespace OathKernel.Normalized
open Synth
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

inductive Example where | ilog | varint | value | samples | slots
def examples := [Example.ilog,.varint,.value,.samples,.slots]

def classes : Example → Nat
  | .ilog | .varint => 65
  | .value => 256
  | .samples => 32
  | .slots => 57

def admitted : Example → Nat → Prop
  | .slots,n => n ≤ limit
  | .samples,x => x < 256
  | _,x => x < 2^64

def key : Example → Nat → Nat
  | .ilog | .varint => width 64
  | .value => (· % 256)
  | .samples => (· / 8)
  | .slots => slotKey

structure Outcome where
  pair : Nat × Nat
  guards : Bool

def Outcome.safe (o : Outcome) :=
  o.guards && decide (o.pair.1 < 2^64 ∧ o.pair.2 < 2^64)

def band (a mask : Nat) := bits 64 (fun i => digit a i && digit mask i)

def pop (n word : Nat) : Outcome :=
  let sub := band (word/2) 0x5555555555555555
  let a := word - sub
  let b := band a 0x3333333333333333 + band (a/4) 0x3333333333333333
  let sum := b + b/16
  let c := band sum 0x0f0f0f0f0f0f0f0f
  let d := c+c/256
  let e := d+d/65536
  let f := e+e/4294967296
  ⟨(n,f%128),decide (word < 2^64 ∧ sub ≤ word ∧ b < 2^64 ∧ sum < 2^64 ∧
      d < 2^64 ∧ e < 2^64 ∧ f < 2^64)⟩

def countBytes (n word : Nat) : Outcome :=
  ⟨(n,1 + band (word/128) 0x0102040810204081 % 127),decide (word < 2^64)⟩

def count (x : Nat) := ((List.range 8).map (fun i => (digit x i).toNat)).sum

theorem low_count (x : Nat) : count x = count (x%256) := by
  unfold count
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro i mem
  have lt := List.mem_range.mp mem
  rw [show 256 = 2^8 by rfl,← Structured.truncate,digit_bits _ _ _ lt]

def value (n byte : Nat) : Outcome :=
  let product := byte*0x1008040201
  ⟨(n*2,2*(band product 0x10042108421 % 31)),decide (product < 2^64)⟩

def samples (i : Nat) : Outcome :=
  let c := i%4
  let left := if i ≥ 16 then 48000*2^c/400
    else if i ≥ 12 then (if i%2 = 1 then 960 else 480)
    else if c = 3 then 2880 else 48000*2^c/100
  let start := (i/4)*4
  let slot := (0x2444 / 2^start % 16 + c) * 5
  ⟨(left,120*(0xc410441041 / 2^slot % 32)),decide (start < 64 ∧ slot < 64 ∧ 48000*2^c < 2^64)⟩

def capacity (size : Nat) (early : Bool) (word : Nat) : Outcome :=
  ⟨(size,if early then 64 else word+1),decide (3*size < 2^64 ∧ word < 2^64)⟩

def row : Example → Nat → Outcome
  | .ilog,k => pop k (2^k-1)
  | .varint,k => countBytes (groups k) (2^k-1)
  | .value,k => value (count k) k
  | .samples,k => samples k
  | .slots,k => capacity (2^(6+k)) (decide (k = 0)) (if k = 0 then 0 else 2^(6+k)-1)

def source : Example → Nat → Outcome
  | .ilog,x => pop (width 64 x) (stages x 6)
  | .varint,x => countBytes (varint x) (stages x 6)
  | .value,x => value (count x) (x%256)
  | .samples,x => samples (x/8)
  | .slots,x => capacity (slots x) (decide (x ≤ 48)) (if x ≤ 48 then 0 else stages (need x) 6)

theorem factor (s : Example) {x : Nat} (ok : admitted s x) :
    key s x < classes s ∧ source s x = row s (key s x) := by
  cases s with
  | ilog =>
    exact ⟨Nat.lt_succ_of_le (crossing (fuel:=64) ok).1,
      by rw [source,row,key,stage_fill ok,fill ok]⟩
  | varint =>
    exact ⟨Nat.lt_succ_of_le (crossing (fuel:=64) ok).1,
      by rw [source,row,key,stage_fill ok,fill ok,stride ok]⟩
  | value => exact ⟨Nat.mod_lt x (by decide : 0 < 256),by rw [source,low_count,row,key]⟩
  | samples => exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr ok,rfl⟩
  | slots =>
    obtain ⟨lt,ref,rest⟩ := slot_class ok
    refine ⟨lt,?_⟩
    rw [source,row,key,ref]
    by_cases small : x ≤ 48
    · rw [slotKey,ite_eq_left small,ite_eq_left small,decide_eq_true small]; rfl
    have lower := Nat.lt_of_not_ge small
    obtain ⟨fit,nonzero,eq⟩ := rest lower
    have h := Nat.lt_trans fit (by decide : 2^62 < 2^64)
    rw [decide_eq_false small,decide_eq_false nonzero,ite_eq_right small,ite_eq_right nonzero,
      stage_fill h,fill h,eq]

def outcomes (k : Example) := (List.range (classes k)).map (row k)
def goal (k : Example) : Goal := .column false ((outcomes k).map Outcome.pair)

def programs : Example → String × String × String
  | .ilog => ("ilog","while(x>0):x>>=1;n++","spread64;count(55,33,0f,8,16,32,127)")
  | .varint => ("pb_varint_len","1+while(x>=128):x>>=7;n++","spread64;1+((x>>7)&0102040810204081)%127")
  | .value => ("value_size","2*sum(bit[0..8])","2*((((x&255)*1008040201)&10042108421)%31)")
  | .samples => ("frame_samples","i=x/8;16:400;12:960,480;3:2880;else:100","i=x/8;2444:4;c410441041:5;120")
  | .slots => ("slots_of","x<=3*2^60;n=64;while(3*n<4*x):n*=2","x<=48?64:spread64(x+(x-1)/3)+1")

def subject (k : Example) :=
  let (name,ref,candidate) := programs k
  let (arg,witness) : Boundary.Ty × List Boundary.Argument := match k with
    | .samples => (.u8,[.u8 0])
    | _ => (.u64,[.u64 0])
  let pair := (row k 0).pair
  Structured.admission ⟨[arg],.u64,false⟩ name ref candidate witness (Cert.le 8 pair.1) (Cert.le 8 pair.2)

def inspect (k : Example) (budget : Nat) (raw : Bytes) := do
  let s ← subject k
  if (outcomes k).all Outcome.safe then replay budget s (goal k) raw else none

theorem sound {k : Example} {budget : Nat} {raw : Bytes} {e : GraphCheck.Evidence}
    (ok : inspect k budget raw = some e) :
    e.residual = [] ∧ ∀ x, admitted k x →
      (source k x).safe ∧ (source k x).pair.1 = (source k x).pair.2 := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp ok
  split at accepted
  next guards =>
    obtain ⟨valid,closed,_⟩ := replay_sound accepted
    refine ⟨closed,fun x allowed => ?_⟩
    obtain ⟨lt,eq⟩ := factor k allowed
    have mem : source k x ∈ outcomes k :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr lt,eq.symm⟩
    have all : Equal ((outcomes k).map Outcome.pair) := valid
    exact ⟨List.all_eq_true.mp guards _ mem,all _ (List.mem_map.mpr ⟨_,mem,rfl⟩)⟩
  nomatch accepted

end OathKernel.Normalized
