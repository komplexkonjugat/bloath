import Oath.Wasm.Entry
import Oath.Ground.Replies

/- All words are unsigned encodings, including floats and SIMD registers.
   The first element of an operand stack is its top. Parameter and result
   lists in a Wasm signature are in the opposite order. -/
namespace Oath.Wasm
open BIR.Generic (FP Produced Quiet)
set_option backward.match.sparseCases false

def Val.width : Val → Nat
  | .i32 | .f32 => 32
  | .i64 | .f64 => 64
  | .v128 => 128
  | .funcRef | .externRef => 33  -- zero is null, otherwise index + 1

structure Value where
  ty : Val
  bits : Nat
  bounded : bits < 2^ty.width
  deriving DecidableEq

def word (ty : Val) (x : Nat) : Value :=
  ⟨ty,x % 2^ty.width,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def intWord (ty : Val) (x : Int) := word ty (BIR.Generic.Integer.encode ⟨ty.width,true⟩ x)

def signedWord (width x : Nat) := BIR.Generic.Integer.value ⟨width,true⟩ x

def floatType : FP → Val | .f32 => .f32 | .f64 => .f64

abbrev Stack := List Value
abbrev Types := List Val

def types (xs : Stack) := xs.map Value.ty

def operands (ts : Types) (xs : Stack) : Option (Stack × Stack) :=
  let args := xs.take ts.length
  if types args = ts then some (args,xs.drop ts.length) else none

theorem operands_typed {xs args rest : Stack} {ts : Types}
    (ok : operands ts xs = some (args,rest)) : xs = args ++ rest ∧ types args = ts := by
  unfold operands at ok
  dsimp only at ok
  split at ok
  · next valid => cases ok; exact ⟨(List.take_append_drop ..).symm,valid⟩
  · contradiction

theorem underflow {xs : Stack} {ts : Types} (short : xs.length < ts.length) :
    operands ts xs = none := by
  unfold operands
  dsimp only
  split
  · next h =>
    have len := congrArg List.length h
    rw [types,List.length_map,List.length_take] at len
    exact False.elim (Nat.not_le_of_lt short (len ▸ Nat.min_le_right ..))
  · rfl

theorem mismatch {x : Value} {t : Val} (bad : x.ty ≠ t) (ts : Types) (xs : Stack) :
    operands (t::ts) (x::xs) = none := by
  unfold operands
  dsimp only
  split
  · next h => exact False.elim (bad (List.cons.inj h).1)
  · rfl

structure Effect where
  pop : Types
  push : Types

def Signature.effect (s : Signature) : Effect := ⟨s.params.reverse,s.results.reverse⟩

-- A successful instruction replaces exactly its declared inputs,
-- leaving the deeper part of the operand stack untouched.
def Effect.apply (e : Effect) (xs ys : Stack) : Option Stack := do
  let (_,rest) ← operands e.pop xs
  if types ys = e.push then some (ys ++ rest) else none

theorem effect_preserves {e : Effect} {xs ys out : Stack} (ok : e.apply xs ys = some out) :
    ∃ tail, types xs = e.pop ++ tail ∧ types out = e.push ++ tail := by
  obtain ⟨⟨args,rest⟩,pop,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,inputs⟩ := operands_typed pop
  dsimp only at done
  split at done
  · next outputs =>
    cases done
    exact ⟨types rest, (List.map_append ..).trans (congrArg (· ++ types rest) inputs),
      (List.map_append ..).trans (congrArg (· ++ types rest) outputs)⟩
  · contradiction

def laneBits (width x i : Nat) := (x / 2^(width*i)) % 2^width

def unpack (width n x : Nat) := (List.range n).map (laneBits width x)

def pack (width : Nat) (xs : List Nat) := xs.foldr (fun x acc => x % 2^width + 2^width*acc) 0

-- Wasm 2.0 §4.3.3.2. An input forces canonical results unless it is
-- itself a noncanonical NaN. Ignore the sign in both tests. In particular
-- 0/0 has no NaN inputs, so both canonical signs are possible.
def canonicalInput (f : FP) (a : Nat) := f.mag a ≤ f.infinity || f.mag a == f.nan
def canonicalPair (f : FP) (a b : Nat) := canonicalInput f a && canonicalInput f b

def ResultLane (f : FP) (strict : Bool) (x y : Nat) : Prop :=
  x = y ∨ (x = f.nan ∧ if strict then Quiet f y ∧ f.mag y = f.nan else Quiet f y)

theorem ResultLane.produced (h : ResultLane f strict x y) : Produced f x y := by
  cases strict
  · exact h
  · exact h.imp_right fun p => ⟨p.1,p.2.1⟩

theorem ResultLane.free : ResultLane f false x y ↔ Produced f x y := Iff.rfl

theorem ResultLane.canonical :
    ResultLane f true f.nan y ↔ y < 2^f.width ∧ f.mag y = f.nan := by
  constructor
  · rintro (rfl|⟨_,q,e⟩)
    · exact ⟨f.nan_lt,by cases f <;> decide⟩
    · exact ⟨q.1,e⟩
  · rintro ⟨lt,eq⟩
    exact .inr ⟨rfl,⟨lt,Nat.le_of_eq eq.symm⟩,eq⟩

-- Each result lane carries its own condition computed from its actual
-- source lanes. Loads, stores, bitcasts, sign operations and selects
-- never issue such requests.
abbrev Requirements := Nat → Bool

def Admits (f : FP) (t : Val) (x y : Nat) (strict : Requirements) : Prop :=
  y < 2^t.width ∧ ∀ i, i < t.width / f.width →
    ResultLane f (strict i) (laneBits f.width x i) (laneBits f.width y i)

-- The symbolic LLVM simulation proves coverage for this larger set,
-- even when an actual instruction can only choose a canonical NaN.
abbrev Productions (f : FP) (t : Val) (x y : Nat) := Admits f t x y (fun _ => false)

theorem chosen_lane {f : FP} {t : Val} {x y i : Nat} (h : Admits f t x y strict)
    (pos : i < t.width / f.width) :
    ResultLane f (strict i) (laneBits f.width x i) (laneBits f.width y i) :=
  h.2 i pos

theorem scalar_choice (f : FP) {x y : Nat} {strict : Requirements} (small : x < 2^f.width) :
    Admits f (floatType f) x y strict ↔ ResultLane f (strict 0) x y := by
  have width : (floatType f).width = f.width := by cases f <;> rfl
  have count : (floatType f).width / f.width = 1 := by cases f <;> decide
  rw [Admits,count,width]
  have first : ∀ a, a < 2^f.width → laneBits f.width a 0 = a := fun a h => by
    rw [laneBits,Nat.mul_zero,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt h]
  constructor
  · intro h
    have p := h.2 0 Nat.zero_lt_one
    rw [first _ small,first _ h.1] at p
    exact p
  · intro h
    have bound : y < 2^f.width := h.produced.elim (fun eq => eq ▸ small) (fun q => q.2.1)
    refine ⟨bound,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),first _ small,first _ bound]
    exact h

theorem reply_choice (f : FP) (y : Nat) :
    Productions f (floatType f) f.nan y ↔ Ground.Replies.allowed f y :=
  (scalar_choice f f.nan_lt).trans ResultLane.free

end Oath.Wasm
