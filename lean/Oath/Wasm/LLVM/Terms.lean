import Oath.Wasm.LLVM.Bits
import Oath.BIR.Memo

/- Shared expressions. The inputs and the replies to individual floating
   operations are different variables. Rewrites here have no path premises. -/
namespace Oath.Wasm.LLVM
open BIR.Generic (FP bits bits_range)
set_option backward.match.sparseCases false

structure Env where
  arg : Nat → Nat
  answer : Nat → Nat

inductive Op where
  | add (w : Nat) | sub (w : Nat) | mul (w : Nat)
  | band (w : Nat) | bor (w : Nat) | xor (w : Nat)
  | eq | lt
  | fp (f : FP) (k : Nat)
  deriving DecidableEq

def Op.eval (x y : Nat) : Op → Nat
  | .add w => (x+y)%2^w
  | .sub w => (2^w+x-y)%2^w
  | .mul w => (x*y)%2^w
  | .band w => bits (· && ·) w x y
  | .bor w => bits (· || ·) w x y
  | .xor w => bits (· != ·) w x y
  | .eq => (decide (x = y)).toNat
  | .lt => (decide (x < y)).toNat
  | .fp f k => f.binary k x y

def Op.max (a b : Nat) : Op → Nat
  | .add w => min (2^w-1) (a+b)
  | .mul w => min (2^w-1) (a*b)
  | .sub w | .band w | .bor w | .xor w => 2^w-1
  | .eq | .lt => 1
  | .fp f _ => 2^f.width-1

theorem Op.bound {x y a b : Nat} (op : Op) (l : x ≤ a) (r : y ≤ b) :
    op.eval x y ≤ op.max a b := by
  have mod (v w : Nat) := Nat.le_sub_one_of_lt (Nat.mod_lt v (Nat.two_pow_pos w))
  have bit (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  cases op with
  | add => exact Nat.le_min.mpr ⟨mod ..,Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add l r)⟩
  | mul => exact Nat.le_min.mpr ⟨mod ..,Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul l r)⟩
  | sub => exact mod ..
  | band | bor | xor => exact Nat.le_sub_one_of_lt (bits_range ..)
  | eq | lt => exact bit _
  | fp => exact Nat.le_sub_one_of_lt (FP.binary_lt ..)

inductive E where
  | num (n : Nat)
  | param (w i : Nat)
  | reply (f : FP) (i : Nat)
  | bin (op : Op) (x y : E)
  deriving DecidableEq

namespace E

def eval (ρ : Env) : E → Nat
  | .num x => x
  | .param w i => ρ.arg i % 2^w
  | .reply f i => ρ.answer i % 2^f.width
  | .bin op x y => op.eval (eval ρ x) (eval ρ y)

def hi : E → Nat
  | .num x => x
  | .param w _ => 2^w-1
  | .reply f _ => 2^f.width-1
  | .bin op x y => op.max x.hi y.hi

theorem bound (ρ : Env) (x : E) : x.eval ρ ≤ x.hi := by
  induction x with
  | num => exact Nat.le_refl _
  | param | reply => exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
  | bin op _ _ l r => exact op.bound l r

theorem small (ρ : Env) {x : E} (h : x.hi < n) : x.eval ρ < n :=
  Nat.lt_of_le_of_lt (bound ..) h

section
open Oath.Sharing (emptyTable)
open Oath.Sharing.Memo

private def confirm (x y : E) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance

private def bounds {β : Type} [Subsingleton β] (v : E) (c : Cache hi)
    (done : Finish hi v β) : β :=
  visit confirm v c done fun save =>
    match v with
    | .bin op a b =>
      bounds a c fun x c =>
        bounds b c fun y c =>
          save ⟨op.max x.val y.val,by rw [x.property,y.property]; rfl⟩ c
    | .num x => done ⟨x,rfl⟩ c
    | .param w _ => done ⟨2^w-1,rfl⟩ c
    | .reply f _ => done ⟨2^f.width-1,rfl⟩ c
termination_by structural v

def sharedHi (v : E) :=
  (bounds (β := Exact v.hi) v emptyTable fun t _ => t).val

@[csimp] theorem sharedHi_eq : hi = sharedHi := by
  funext v
  exact (bounds (β := Exact v.hi) v emptyTable fun t _ => t).property.symm

end

def fresh (i : Nat) : E → Bool
  | .reply _ j => decide (i ≠ j)
  | .bin _ x y => fresh i x && fresh i y
  | _ => true

def extend (ρ : Env) (i a : Nat) : Env :=
  {ρ with answer := fun j => if i = j then a else ρ.answer j}

theorem stable (ρ : Env) (i a : Nat) {x : E} (h : x.fresh i) :
    x.eval (extend ρ i a) = x.eval ρ := by
  induction x with
  | reply f j => simp only [eval,extend,ite_eq_right (of_decide_eq_true h)]
  | bin _ _ _ l r =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    rw [eval,eval,l p,r q]
  | _ => rfl

def fold (op : Op) (x y : E) : E :=
  match x,y with
  | .num a,.num b => .num (op.eval a b)
  | _,_ => .bin op x y

theorem fold_eval (ρ : Env) (op : Op) (x y : E) :
    (fold op x y).eval ρ = op.eval (x.eval ρ) (y.eval ρ) := by
  cases x <;> cases y <;> rfl

def reassoc (op : Op) (x : E) (b : Nat) : E :=
  match x with
  | .bin p z (.num a) =>
    if p = op then .bin op z (.num (op.eval a b)) else .bin op x (.num b)
  | _ => fold op x (.num b)

theorem reassoc_eval (ρ : Env) (op : Op) (x : E) (b : Nat)
    (law : ∀ a c d, op.eval (op.eval a c) d = op.eval a (op.eval c d)) :
    (reassoc op x b).eval ρ = op.eval (x.eval ρ) b := by
  unfold reassoc
  split
  · split
    · next eq => subst op; exact (law ..).symm
    · rfl
  · exact fold_eval ..

def simplifyAnd (w : Nat) (x : E) (m : Nat) : E :=
  let n := (m+1).log2
  if n ≤ w ∧ m = 2^n-1 ∧ x.hi < 2^n then x else fold (.band w) x (.num m)

theorem and_eval (ρ : Env) (w : Nat) (x : E) (m : Nat) :
    (simplifyAnd w x m).eval ρ = bits (· && ·) w (x.eval ρ) m := by
  unfold simplifyAnd
  dsimp only
  split
  · next h =>
    exact (Nat.mod_eq_of_lt (small ρ h.2.2)).symm.trans
      ((mask w (x.eval ρ) _ h.1).symm.trans (congrArg (bits (· && ·) w (x.eval ρ)) h.2.1.symm))
  · exact fold_eval ..

def make (op : Op) (x y : E) : E :=
  match op,y with
  | .add w,.num b => reassoc (.add w) x b
  | .mul w,.num b => reassoc (.mul w) x b
  | .xor w,.num b => reassoc (.xor w) x b
  | .band w,.num m => simplifyAnd w x m
  | _,_ => fold op x y

theorem make_eval (ρ : Env) (op : Op) (x y : E) :
    (make op x y).eval ρ = op.eval (x.eval ρ) (y.eval ρ) := by
  unfold make
  split
  · apply reassoc_eval; intros; simp only [Op.eval,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  · apply reassoc_eval; intros; simp only [Op.eval,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc]
  · exact reassoc_eval _ _ _ _ (xor_join _)
  · exact and_eval ..
  · exact fold_eval ..

def abs (f : FP) (x : E) := make (.band f.width) x (.num (f.signBit-1))

theorem abs_eval (ρ : Env) (f : FP) (x : E) : (abs f x).eval ρ = f.mag (x.eval ρ) := by
  rw [abs,make_eval]; exact mask _ _ _ (Nat.sub_le ..)

def neg (f : FP) (x : E) : E :=
  match x with
  | .bin (.band w) a (.num m) =>
    if w = f.width ∧ m = f.signBit-1 then make (.bor w) a (.num f.signBit)
    else make (.xor f.width) x (.num f.signBit)
  | _ => make (.xor f.width) x (.num f.signBit)

theorem neg_eval (ρ : Env) (f : FP) {x : E} (raw : x.eval ρ < 2^f.width) :
    (neg f x).eval ρ = f.negate (x.eval ρ) := by
  unfold neg
  split
  · split
    · next h =>
      simp only [h.1,h.2,make_eval,eval,Op.eval,sign_set]
      have clean (a : Nat) : bits (· && ·) f.width a (f.signBit-1) = f.mag a :=
        mask _ _ _ (Nat.sub_le ..)
      rw [clean]
      rw [FP.negate,FP.sign,FP.negative,decide_eq_false (Nat.not_le_of_lt (f.mag_lt _))]
      simp [FP.mag]
    · rw [make_eval]; exact sign_flip _ _ raw
  · rw [make_eval]; exact sign_flip _ _ raw

end E
end Oath.Wasm.LLVM
