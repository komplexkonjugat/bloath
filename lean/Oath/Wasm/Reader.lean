import Std

/- Binary readers for the Wasm32 format. Reads consume a suffix of the
   current frame. No reader can cross a section or function body boundary. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

abbrev Bytes := List Nat
abbrev Read := StateT Bytes Option

def byte : Read Nat
  | [] => none
  | x::xs => if x < 256 then some (x,xs) else none

def expect (x : Nat) : Read Unit := do guard ((← byte) = x)

def fixed (n : Nat) : Read Bytes := fun input =>
  let chunk := input.take n
  if chunk.length = n && chunk.all (· < 256) then some (chunk,input.drop n) else none

def frame (n : Nat) (read : Read α) : Read α := fun input => do
  let (payload,rest) ← fixed n input
  let (value,[]) ← read payload | none
  return (value,rest)

theorem fixed_exact {input chunk rest : Bytes} {n : Nat}
    (h : fixed n input = some (chunk,rest)) :
    input = chunk ++ rest ∧ chunk.length = n ∧ ∀ x ∈ chunk, x < 256 := by
  unfold fixed at h
  dsimp only at h
  split at h
  · next valid =>
    cases h
    obtain ⟨len,bs⟩ := Bool.and_eq_true_iff.mp valid
    exact ⟨(List.take_append_drop ..).symm,of_decide_eq_true len,
      fun x mem => of_decide_eq_true (List.all_eq_true.mp bs x mem)⟩
  · contradiction

theorem frame_exact {read : Read α} {input rest : Bytes} {n : Nat} {v : α}
    (h : frame n read input = some (v,rest)) :
    ∃ payload, input = payload ++ rest ∧ payload.length = n ∧ read payload = some (v,[]) := by
  obtain ⟨⟨chunk,tail⟩,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨x,_|xs⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
  · cases h
    exact ⟨chunk,(fixed_exact e).1,(fixed_exact e).2.1,r⟩
  · contradiction

-- A continuation always spends one byte of the field's width allowance.
-- Wasm permits padding within that allowance. The range checks also
-- constrain every unused bit in the last byte, including the sign bits.
def unsigned : Nat → Read Nat
  | 0 => failure
  | n+1 => do
    let b ← byte
    if b < 128 then return b
    return b - 128 + 128 * (← unsigned n)

def signed : Nat → Read Int
  | 0 => failure
  | n+1 => do
    let b ← byte
    if b < 64 then return b
    if b < 128 then return (b : Int) - 128
    return (b : Int) - 128 + 128 * (← signed n)

def u32 : Read Nat := fun input => (unsigned 5 input).filter (fun p => p.1 < 2^32)

def signedField (width : Nat) : Read Int := fun input =>
  let lim : Int := 2^(width-1)
  (signed ((width+6)/7) input).filter (fun p => decide (-lim ≤ p.1 ∧ p.1 < lim))

def i32 := signedField 32
def i64 := signedField 64
def s33 := signedField 33

theorem u32_bound {input rest : Bytes} {n : Nat} (h : u32 input = some (n,rest)) :
    n < 2^32 :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

theorem signed_bound {input rest : Bytes} {n : Int} {w : Nat}
    (h : signedField w input = some (n,rest)) :
    -(2^(w-1) : Int) ≤ n ∧ n < 2^(w-1) :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

-- Never allocate a range from an untrusted count. The readers passed
-- here all consume at least one byte per item, including local groups.
def many (read : Read α) : Nat → List α → Read (List α)
  | 0, acc => pure acc.reverse
  | n+1, acc => do many read n ((← read)::acc)

def vec (read : Read α) : Read (List α) := do many read (← u32) []

def blob : Read Bytes := do fixed (← u32)

def continuation (b : Nat) := 0x80 ≤ b && b < 0xc0

-- Reject overlong UTF-8, surrogate code points and values above U+10FFFF.
def utf8 : Bytes → Bool
  | [] => true
  | b::bs =>
    if b < 0x80 then utf8 bs
    else if b < 0xc2 then false
    else if b < 0xe0 then
      match bs with
      | c::tail => continuation c && utf8 tail
      | _ => false
    else if b < 0xf0 then
      match bs with
      | c::d::tail => continuation c && continuation d &&
          (b != 0xe0 || 0xa0 ≤ c) && (b != 0xed || c < 0xa0) && utf8 tail
      | _ => false
    else
      match bs with
      | c::d::e::tail => b ≤ 0xf4 && continuation c && continuation d && continuation e &&
          (b != 0xf0 || 0x90 ≤ c) && (b != 0xf4 || c < 0x90) && utf8 tail
      | _ => false

def name : Read Bytes := do
  let bs ← blob
  guard (utf8 bs)
  return bs

-- Constructive lookup for every module index space.
def lookup : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => lookup xs n

theorem lookup_bound {xs : List α} {i : Nat} {x : α} (h : lookup xs i = some x) :
    i < xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons _ xs ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih h)

end Oath.Wasm
