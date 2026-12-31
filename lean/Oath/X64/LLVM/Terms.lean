import Oath.X64.NumericEmit
import Oath.BIR.Generic.Arithmetic
import Oath.Sharing

/- Scalar observations are formulas in the incoming words and the actual
   sequence of floating replies. A reply is sampled once, at production.
   Copies, sign changes and selections only transport the chosen bits. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic
set_option backward.match.sparseCases false

structure Inputs where
  word : Nat → Nat
  reply : Nat → Nat

def choose (f : FP) (a b : Nat) :=
  if a = f.nan ∧ b < 2^f.width ∧ f.nan ≤ f.mag b then b else a

theorem choice : Produced f a (choose f a b) := by
  unfold choose
  split
  · next h => exact .inr h
  · exact .inl rfl

theorem all_replies (h : Produced f a b) : choose f a b = b := by
  rcases h with rfl | ok
  · unfold choose; split <;> rfl
  · exact ite_eq_left ok

inductive Op where
  | add | sub | mul | band | bor | xor | shl | shr | sar
  | eq | ne | lt (signed : Bool) | le (signed : Bool)
  | lost (signed : Bool) (op : Arithmetic)
  deriving DecidableEq

def Op.run (w a b : Nat) : Op → Nat
  | .add => (a+b)%2^w
  | .sub => (Integer.mk w false).encode ((a : Int)-b)
  | .mul => (a*b)%2^w
  | .band => bits (· && ·) w a b
  | .bor => bits (· || ·) w a b
  | .xor => bits (· != ·) w a b
  | .shl => (a <<< b)%2^w
  | .shr => a / 2^b
  | .sar => let t : Integer := ⟨w,true⟩; t.encode (t.value a / (2^b))
  | .eq => (decide (a = b)).toNat
  | .ne => (decide (a ≠ b)).toNat
  | .lt s => let t : Integer := ⟨w,s⟩; (decide (t.value a < t.value b)).toNat
  | .le s => let t : Integer := ⟨w,s⟩; (decide (t.value a ≤ t.value b)).toNat
  | .lost s op => (calculate ⟨w,s⟩ op a b).toOption.isNone.toNat

def Op.limit (w x : Nat) : Op → Nat
  | .eq | .ne | .lt _ | .le _ | .lost .. => 1
  | .shr => x
  | _ => 2^w-1

theorem limited (op : Op) (w a b : Nat) : op.run w a b ≤ op.limit w a := by
  have flag (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have shrink : a/2^b ≤ a := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b))))
  cases op <;> first
    | exact flag _
    | exact shrink
    | exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    | exact Nat.le_sub_one_of_lt (Integer.encode_range _ _)
    | exact Nat.le_sub_one_of_lt (bits_range ..)

inductive Expr where
  | lit (n : Nat)
  | arg (slot width : Nat)
  | cut (w : Nat) (x : Expr)
  | put (w : Nat) (high : Bool) (old x : Expr)
  | bin (op : Op) (w : Nat) (x y : Expr)
  | fp (f : FP) (tag index : Nat) (x y : Expr)
  deriving DecidableEq

-- Keep the audited replay equality at the declaration of Expr. Both
-- the word simplifier and the derived decisions for answers and trees
-- must be compiled with it, including in the loop and call validators.
section
open Oath.Sharing (Pairs emptyPairs reuse)
variable {β : Type} [Subsingleton β]

private def confirm (x y : Expr) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance

private abbrev Finish (p : Prop) (β : Type) := Decidable p → Pairs Expr → β

private def both {p q r : Prop} (h : p ↔ q ∧ r) (finish : Finish p β)
    (right : Pairs Expr → Finish r β → β) : Finish q β :=
  fun d c => match d with
  | .isFalse ne => finish (.isFalse fun e => ne (h.mp e).1) c
  | .isTrue l => right c fun d t => match d with
    | .isFalse ne => finish (.isFalse fun e => ne (h.mp e).2) t
    | .isTrue r => finish (.isTrue (h.mpr ⟨l,r⟩)) t

private def compare (v w : Expr) (c : Pairs Expr) (done : Finish (v = w) β) : β :=
  reuse confirm v w c done fun finish =>
    match v,w with
    | .cut i a,.cut j x =>
      both (by rw [Expr.cut.injEq]) finish (compare a x) (decEq i j) c
    | .put i h a b,.put j k x y =>
      both (by rw [Expr.put.injEq, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (i = j ∧ h = k)) c
    | .bin op i a b,.bin u j x y =>
      both (by rw [Expr.bin.injEq, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (op = u ∧ i = j)) c
    | .fp f k i a b,.fp g l j x y =>
      both (by rw [Expr.fp.injEq, and_assoc, and_assoc]) finish (fun t next =>
        compare a x t (both Iff.rfl next (compare b y))) (inferInstance : Decidable (f = g ∧ k = l ∧ i = j)) c
    | _,_ => done inferInstance c
termination_by structural v

def sameExpr (v w : Expr) : Decidable (v = w) :=
  compare v w emptyPairs fun d _ => d

@[csimp] theorem sameExpr_eq : instDecidableEqExpr = sameExpr := by
  funext v w
  exact Subsingleton.elim _ _

end

namespace Expr

def eval (ρ : Inputs) : Expr → Nat
  | .lit n => n
  | .arg i w => ρ.word i % 2^w
  | .cut w x => x.eval ρ % 2^w
  | .put w high old x =>
    let r := Regs.zero.write GP.rax 64 (old.eval ρ)
    ((r.write GP.rax w (x.eval ρ) high).read GP.rax).getD 0
  | .bin k w x y => k.run w (x.eval ρ) (y.eval ρ)
  | .fp f k i x y => choose f (f.binary k (x.eval ρ) (y.eval ρ)) (ρ.reply i)

def top : Expr → Nat
  | .lit n => n
  | .arg _ w | .cut w _ => 2^w-1
  | .put .. => 2^64-1
  | .bin .shr _ x (.lit b) => x.top / 2^b
  | .bin k w x _ => k.limit w x.top
  | .fp f .. => 2^f.width-1

theorem bounded (ρ : Inputs) (x : Expr) : x.eval ρ ≤ x.top := by
  induction x with
  | lit => exact Nat.le_refl _
  | arg | cut => exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  | put w h a b =>
    simp only [top,eval,Regs.read]
    cases (((Regs.zero.write GP.rax 64 (eval ρ a)).write GP.rax w (eval ρ b) h).value GP.rax)
    · exact Nat.zero_le _
    · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  | bin k w x y ih _ =>
    have le := limited k w (x.eval ρ) (y.eval ρ)
    cases k <;> try exact le
    cases y <;> first | exact Nat.div_le_div_right ih | exact Nat.le_trans le ih
  | fp f k i a b =>
    apply Nat.le_sub_one_of_lt
    unfold eval choose
    split
    · next h => exact h.2.1
    · exact FP.binary_lt ..

def low (w : Nat) (x : Expr) := if x.top < 2^w then x else cut w x

theorem lower (ρ : Inputs) : (low w x).eval ρ = x.eval ρ % 2^w := by
  unfold low
  split
  · next h => exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bounded ρ x) h)).symm
  · rfl

def fold (op : Op) (w : Nat) (x y : Expr) : Expr :=
  match x,y with
  | .lit a,.lit b => .lit (op.run w a b)
  | _,_ => .bin op w x y

theorem folded (ρ : Inputs) :
    (fold op w x y).eval ρ = op.run w (x.eval ρ) (y.eval ρ) := by
  cases x <;> cases y <;> rfl

def binary (op : Op) (w : Nat) (x y : Expr) : Expr :=
  match op with
  | .xor => if x = y then .lit 0 else fold op w x y
  | .add => if x = y then fold .mul w x (.lit 2) else fold op w x y
  | .shl => match y with
    | .lit n => fold .mul w x (.lit (2^n))
    | _ => fold op w x y
  | _ => fold op w x y

theorem binary_eval (ρ : Inputs) :
    (binary op w x y).eval ρ = op.run w (x.eval ρ) (y.eval ρ) := by
  cases op <;> try exact folded ρ
  · simp only [binary]
    split
    · next h => rw [h,folded,eval,Op.run,Op.run,Nat.mul_two]
    · exact folded ρ
  · simp only [binary]
    split
    · next h =>
      have zero (n a : Nat) : bits (· != ·) n a a = 0 := by
        induction n generalizing a with
        | zero => rfl
        | succ _ ih => simp only [bits,ih]; cases decide (a%2 = 1) <;> rfl
      rw [h,Op.run,zero]; rfl
    · exact folded ρ
  · cases y <;> try exact folded ρ
    rw [binary,folded,Op.run,Op.run,eval,Nat.shiftLeft_eq]; rfl

def overflow (t : Integer) (k : Arithmetic) (x y : Expr) :=
  if t.signed = false ∧ k = .mul ∧ x.top*y.top < t.modulus then lit 0
  else fold (.lost t.signed k) t.bits x y

theorem overflow_eval (ρ : Inputs) :
    (overflow t k x y).eval ρ = (calculate t k (x.eval ρ) (y.eval ρ)).toOption.isNone.toNat := by
  unfold overflow
  split
  · next h =>
    obtain ⟨s,rfl,small⟩ := h
    have le := Nat.lt_of_le_of_lt (Nat.mul_le_mul (bounded ρ x) (bounded ρ y)) small
    have fit : t.fits (t.value (x.eval ρ) * t.value (y.eval ρ)) = true := by
      simp only [Integer.fits,Integer.value,s,Bool.false_and,Bool.false_eq_true,ite_false,
        ← Int.natCast_mul,decide_eq_true_eq]
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr le⟩
    simp only [calculate,ite_eq_left fit]; rfl
  · rw [folded]; rfl

theorem flipped (f : FP) (raw : x.eval ρ < 2^f.width) :
    (binary .add f.width x (.lit f.signBit)).eval ρ = f.negate (x.eval ρ) := by
  rw [binary_eval,Op.run,eval]
  have size : 2^f.width = f.signBit + f.signBit := by cases f <;> decide
  have small := f.mag_lt (x.eval ρ)
  have eq := f.sign_mag raw
  rw [size,FP.negate]
  conv => lhs; lhs; lhs; rw [← eq]
  cases f.negative (x.eval ρ)
  · change (f.mag _ + f.signBit) % _ = f.signBit + f.mag _
    rw [Nat.mod_eq_of_lt (Nat.add_lt_add_right small _),Nat.add_comm]
  · simp only [FP.sign,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
    rw [Nat.add_right_comm,Nat.add_mod_left,Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le small (Nat.le_add_right ..))]

end Expr

inductive Answer where
  | value (x : Expr)
  | fault (tag : Nat)
  deriving DecidableEq

def Answer.eval (ρ : Inputs) : Answer → Outcome
  | .value x => .normal (x.eval ρ)
  | .fault k => .trap k

inductive Tree where
  | leaf (a : Answer)
  | fork (test : Expr) (yes no : Tree)
  deriving DecidableEq

def Tree.eval (ρ : Inputs) : Tree → Outcome
  | .leaf a => a.eval ρ
  | .fork c y n => if c.eval ρ = 1 then y.eval ρ else n.eval ρ

def splitOn (c : Expr) (y n : Tree) : Tree :=
  if y = n then y else match c with
  | .lit v => if v = 1 then y else n
  | _ => .fork c y n

theorem split_eval (ρ : Inputs) : (splitOn c y n).eval ρ =
    if c.eval ρ = 1 then y.eval ρ else n.eval ρ := by
  unfold splitOn
  split
  · next h => rw [h,ite_self]
  · cases c <;> try rfl
    rename_i v
    by_cases h : v = 1 <;> simp [h,Expr.eval]

end Oath.X64.LLVM
