import Oath.X64.LLVM.Terms

namespace Oath.X64.LLVM.Source
open Oath.BIR.Generic
set_option backward.match.sparseCases false

abbrev Store := BIR.Frame Expr

def state (id : Nat) (ρ : Inputs) (s : Store) : BIR.Generic.State :=
  ⟨id,⟨s.block,s.pc,fun j => (s.get j).map fun v => .word (v.eval ρ)⟩,[]⟩

def read (s : Store) (w r : Nat) : Option Expr :=
  (s.get (.reg r)).filter fun v => decide (v.top < 2^w)

theorem small (h : read s w r = some x) (id ρ) :
    word (state id ρ s) r = some (x.eval ρ) ∧ x.eval ρ < 2^w ∧
    operand (state id ρ s) w r = some (x.eval ρ) := by
  obtain ⟨mem,ok⟩ := Option.filter_eq_some_iff.mp h
  have lt := Nat.lt_of_le_of_lt (x.bounded ρ) (of_decide_eq_true ok : x.top < 2^w)
  have eq : word (state id ρ s) r = some (x.eval ρ) := by simp [word,state,mem]
  exact ⟨eq,lt,by simp [operand,eq,lt,guard]⟩

def bin (t : Integer) (k : Nat) (x y : Expr) : Option Expr :=
  let apply := fun op => some (Expr.binary op t.bits x y)
  match k with
  | 5 => apply .add
  | 6 => apply .sub
  | 7 => apply .mul
  | 9 => apply .band
  | 10 => apply .bor
  | 11 => apply .xor
  | 21 => apply .eq
  | 22 => apply .ne
  | 23 => apply (.lt t.signed)
  | 24 => apply (.le t.signed)
  | 25 => some (Expr.binary (.lt t.signed) t.bits y x)
  | 26 => some (Expr.binary (.le t.signed) t.bits y x)
  | _ => none

theorem bin_ok (ok : bin t k x y = some v)
    (a : x.eval ρ < t.modulus) (b : y.eval ρ < t.modulus) :
    plain t k (x.eval ρ) (y.eval ρ) = some (v.eval ρ) := by
  have inject : t.value (x.eval ρ) = t.value (y.eval ρ) ↔ x.eval ρ = y.eval ρ :=
    ⟨fun h => (Integer.encode_value a).symm.trans
      ((congrArg t.encode h).trans (Integer.encode_value b)),congrArg _⟩
  have wrap := wrapping_arithmetic a b
  unfold bin at ok
  dsimp only at ok
  split at ok <;> cases ok <;> rw [Expr.binary_eval]
  · exact wrap.1
  · exact wrap.2.1
  · exact wrap.2.2.1
  all_goals
    simp only [plain,guard,a,b,and_self,ite_true,pure,bind,Option.bind,ne_eq,inject]
    rfl

structure Calculation where
  result : Expr
  bad : Expr

def arith (t : Integer) (k : Arithmetic) (x y : Expr) : Option Calculation :=
  let checked := fun op => some (Calculation.mk (Expr.binary op t.bits x y) (Expr.overflow t k x y))
  let shift := fun op => if y.top < t.bits then
    some (Calculation.mk (Expr.binary op t.bits x y) (.lit 0)) else none
  match k with
  | .add => checked .add
  | .sub => checked .sub
  | .mul => checked .mul
  | .shl => shift .shl
  | .shr => shift (if t.signed then .sar else .shr)
  | _ => none

theorem arith_ok (ok : arith t k x y = some z)
    (a : x.eval ρ < t.modulus) (b : y.eval ρ < t.modulus) :
    calculate t k (x.eval ρ) (y.eval ρ) =
      if z.bad.eval ρ = 1 then .error 0 else .ok (z.result.eval ρ) := by
  have wrap := wrapping_arithmetic a b
  simp only [plain,guard,a,b,and_self,ite_true,bind,pure,Option.bind,Option.some.injEq] at wrap
  cases k <;> simp only [arith] at ok <;> try contradiction
  · cases ok
    simp only [Expr.overflow_eval,Expr.binary_eval,calculate,wrap.1]
    cases t.fits (t.value (x.eval ρ) + t.value (y.eval ρ)) <;> rfl
  · cases ok
    simp only [Expr.overflow_eval,Expr.binary_eval,calculate,wrap.2.1]
    cases t.fits (t.value (x.eval ρ) - t.value (y.eval ρ)) <;> rfl
  · cases ok
    simp only [Expr.overflow_eval,Expr.binary_eval,calculate,wrap.2.2.1]
    cases t.fits (t.value (x.eval ρ) * t.value (y.eval ρ)) <;> rfl
  all_goals
    split at ok <;> try contradiction
    rename_i count
    cases ok
    have lt := Nat.lt_of_le_of_lt (y.bounded ρ) count
    simp only [Expr.eval,Expr.binary_eval,calculate,ite_eq_left lt, Nat.zero_ne_one,ite_false]
  · rfl
  · cases t with
    | mk w sign =>
      cases sign
      · exact congrArg Except.ok (logical_right a rfl _)
      · rfl

def float (s : Store) (i : Nat) : FP.Op → Option Expr
  | .move f src _ => (s.get src).filter (fun x => decide (x.top < 2^f.width))
  | .bitcast f r => read s f.width r
  | .neg f r => do return Expr.binary .add f.width (← read s f.width r) (.lit f.signBit)
  | .math f 1 r => do return Expr.low (f.width-1) (← read s f.width r)
  | .binary f k r u => do
    guard (16 ≤ k ∧ k ≤ 19)
    return .fp f k i (← read s f.width r) (← read s f.width u)
  | _ => none

theorem float_ok {op : FP.Op} (ok : float s i op = some z) (id ρ) :
    ∃ a, op.eval (state id ρ s) = some a ∧ op.Choice a (z.eval ρ) := by
  unfold float at ok
  split at ok
  · next f l _ =>
    obtain ⟨hit,le⟩ := Option.filter_eq_some_iff.mp ok
    have lt := Nat.lt_of_le_of_lt (z.bounded ρ) (of_decide_eq_true le : z.top < 2^f.width)
    exact ⟨_,by simp [FP.Op.eval,state,hit,lt,guard],rfl⟩
  · exact ⟨_,(small ok id ρ).2.2,rfl⟩
  · next f r =>
    obtain ⟨x,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,lt,get⟩ := small hit id ρ
    refine ⟨f.negate (x.eval ρ),by rw [FP.Op.eval,get]; rfl,?_⟩
    exact (Expr.flipped f lt).symm
  · next f r =>
    obtain ⟨x,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨f.mag (x.eval ρ),by simp [FP.Op.eval,(small hit id ρ).2.2,FP.math,guard],?_⟩
    exact (Expr.lower ρ).symm
  · next f k r u =>
    simp only [guard] at ok
    split at ok
    · next range =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨x,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      have tag : FP.binaryTag k = true := decide_eq_true (.inl range)
      refine ⟨f.binary k (x.eval ρ) (y.eval ρ),by
        simp [FP.Op.eval,tag,(small hx id ρ).2.2,(small hy id ρ).2.2,guard],?_⟩
      have ar : (FP.Op.binary f k r u).arithmetic = some f := ite_eq_left range
      rw [FP.Op.Choice,ar]
      exact choice
    · contradiction
  · contradiction

end Oath.X64.LLVM.Source
