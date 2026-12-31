import Oath.X64.LLVM.Validate
import Oath.BIR.Memo

/- A cut is checked with fresh words. These identities use the finite
   bit recursion of the linked machine, including at the unsigned limit. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic (bits)
set_option backward.match.sparseCases false

theorem split_sum (w x y : Nat) :
    2 * bits (· && ·) w x y + bits (· != ·) w x y = x%2^w + y%2^w := by
  induction w generalizing x y with
  | zero => simp [bits,Nat.mod_one]
  | succ w ih =>
    have digits : 2 * (decide (x%2 = 1) && decide (y%2 = 1)).toNat +
        (decide (x%2 = 1) != decide (y%2 = 1)).toNat = x%2 + y%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
        rcases Nat.mod_two_eq_zero_or_one y with b|b <;> rw [a,b] <;> rfl
    rw [bits,bits,← split_low,← split_low, Nat.mul_add, Nat.add_add_add_comm, digits,
      ← Nat.mul_add,ih,Nat.mul_add,Nat.add_add_add_comm]

theorem midpoint (a : x < 2^32) (b : y < 2^32) :
    bits (· && ·) 32 x y + bits (· != ·) 32 x y / 2 = (x+y)/2 ∧
    (x+y)/2 < 2^32 ∧ x+y < 2^64 := by
  have h := split_sum 32 x y
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at h
  have small := Nat.add_lt_add a b
  rw [← Nat.mul_two] at small
  refine ⟨?_,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr small,
    Nat.lt_trans small (by decide)⟩
  rw [← h,Nat.add_comm (2 * _),Nat.add_mul_div_left _ _ (by decide),Nat.add_comm]

def wideAverage (x y : Expr) := Expr.bin .shr 64 (.bin .add 64 y x) (.lit 1)
def average (x y : Expr) := Expr.cut 32 (wideAverage x y)

theorem average_eval (ρ : Inputs) (a : x.top < 2^32) (b : y.top < 2^32) :
    (wideAverage x y).eval ρ = (x.eval ρ+y.eval ρ)/2 ∧ (wideAverage x y).eval ρ < 2^32 := by
  obtain ⟨_,small,wide⟩ := midpoint (Nat.lt_of_le_of_lt (x.bounded ρ) a)
    (Nat.lt_of_le_of_lt (y.bounded ρ) b)
  simp only [wideAverage,Expr.eval,Op.run,Nat.add_comm (y.eval ρ) (x.eval ρ),Nat.mod_eq_of_lt wide]
  exact ⟨trivial,small⟩

theorem middle_lt (h : x < y) : (x+y)/2 < y :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    (by rw [Nat.mul_two]; exact Nat.add_lt_add_right h _)

theorem equalityLatch (step : d = 1) (live : x < y) :
    x+d ≤ y ∧ (x+d ≠ y ↔ x+d < y) := by
  subst d
  exact ⟨live,fun ne => Nat.lt_of_le_of_ne live ne,Nat.ne_of_lt⟩

theorem column (x w k : Nat) (lt : k < w) :
    bits (· && ·) w x (2^k) = 0 ↔ Word.bit x k = false := by
  induction k generalizing w x with
  | zero =>
    cases w
    · contradiction
    · rename_i w
      have z : bits (· && ·) w (x/2) 0 = 0 := by
        simpa only [Nat.pow_zero,Nat.sub_self,Nat.mod_one,Nat.add_zero] using low_mask w 0 (x/2)
      rw [bits,Nat.pow_zero,show 1/2 = 0 from rfl,z,Word.bit,Nat.pow_zero,Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide
  | succ k ih =>
    cases w
    · contradiction
    · rw [bits,Nat.pow_succ',Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide)]
      simp only [Nat.zero_ne_one,decide_false,Bool.and_false,Bool.toNat_false,Nat.zero_add,
        Nat.mul_eq_zero,show (2:Nat) ≠ 0 by decide,false_or,ih _ _ (Nat.lt_of_succ_lt_succ lt)]
      rw [Word.bit,Word.bit,Nat.div_div_eq_div_mul,Nat.pow_succ']

-- Keep a derivation with each simplification. Only the expression is
-- computed by the standalone validator.
structure Form (x : Expr) where
  term : Expr
  eq : ∀ ρ, term.eval ρ = x.eval ρ

def unchanged (x : Expr) : Form x := ⟨x,fun _ => rfl⟩

def shorten (w : Nat) (x : Expr) : Form (.cut w x) :=
  if h : x.top < 2^w then
    ⟨x,fun ρ => (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (x.bounded ρ) h)).symm⟩
  else match x with
    | .lit n => ⟨.lit (n%2^w),fun _ => rfl⟩
    | .cut k a =>
      if h : w ≤ k then ⟨a.low w, by
        intro ρ
        rw [Expr.lower,Expr.eval,Expr.eval,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]⟩
      else unchanged _
    | .arg i k =>
      if h : w ≤ k then ⟨.arg i w,fun ρ =>
        (Nat.mod_mod_of_dvd (ρ.word i) (Nat.pow_dvd_pow 2 h)).symm⟩
      else unchanged _
    | .put k false a b =>
      if h : k = w ∧ (w = 8 ∨ w = 16) then
        ⟨b.low w,by
          obtain ⟨rfl,sm⟩ := h
          intro ρ
          obtain ⟨y,hit,_,low⟩ := Regs.write_low
            (Regs.write64 Regs.zero GP.rax (a.eval ρ)) sm (b.eval ρ)
          simp only [Expr.lower,Expr.eval,Arch.full hit,Option.getD_some,low]⟩
      else unchanged _
    | _ => unchanged _

def andMask (w : Nat) (x : Expr) (n : Nat) : Form (.bin .band w x (.lit n)) :=
  match h : (List.range (w+1)).find? (fun k => decide (k ≤ w ∧ 2^k-1 = n)) with
  | none => unchanged _
  | some k =>
    let a := shorten k x
    ⟨a.term,by
      intro ρ
      have test := List.find?_some h
      obtain ⟨le,rfl⟩ := of_decide_eq_true test
      rw [a.eq,Expr.eval,Expr.eval,Op.run,Expr.eval]
      exact (Nat.sub_add_cancel le ▸ low_mask (w-k) k (x.eval ρ) :
        bits (· && ·) w (x.eval ρ) (2^k-1) = x.eval ρ%2^k).symm⟩

def reduce (op : Op) (w : Nat) (x y : Expr) : Form (.bin op w x y) :=
  match op,w,x,y with
  | .band,w,x,.lit n => andMask w x n
  | .add,8,.arg i k,.arg j m =>
    if i < j then ⟨.bin .add 8 (.arg j m) (.arg i k),by
      intro ρ; simp only [Expr.eval,Op.run,Nat.add_comm]⟩
    else unchanged _
  | .lost sign .add,8,.arg i k,.arg j m =>
    if i < j then ⟨.bin (.lost sign .add) 8 (.arg j m) (.arg i k),by
      intro ρ; simp only [Expr.eval,Op.run,BIR.Generic.calculate,Int.add_comm]; rfl⟩
    else unchanged _
  | .shr,64,.bin .add 64 y x,.lit 1 =>
    if h : x.top < 2^32 ∧ y.top < 2^32 then
      ⟨average x y,fun ρ => Nat.mod_eq_of_lt (average_eval ρ h.1 h.2).2⟩
    else unchanged _
  | .add,32,.bin .band 32 a b,.bin .shr 32 (.bin .xor 32 c d) (.lit 1) =>
    if h : a = c ∧ b = d ∧ a.top < 2^32 ∧ b.top < 2^32 then
      ⟨average a b,by
        obtain ⟨rfl,rfl,x,y⟩ := h
        intro ρ
        obtain ⟨eq,_,wide⟩ := midpoint (Nat.lt_of_le_of_lt (a.bounded ρ) x)
          (Nat.lt_of_le_of_lt (b.bounded ρ) y)
        simp only [average,wideAverage,Expr.eval,Op.run,Nat.add_comm (b.eval ρ) (a.eval ρ),
          Nat.mod_eq_of_lt wide,show (2:Nat)^1 = 2 from rfl,eq]⟩
    else unchanged _
  | k,m,a,b => ⟨Expr.binary k m a b,fun ρ => Expr.binary_eval ρ⟩

def normal : (x : Expr) → Form x
  | .cut w a =>
    let u := normal a
    let z := shorten w u.term
    ⟨z.term,fun ρ => (z.eq ρ).trans (congrArg (· % 2^w) (u.eq ρ))⟩
  | .bin k w a b =>
    let u := normal a
    let v := normal b
    let z := reduce k w u.term v.term
    ⟨z.term,by intro ρ; rw [z.eq,Expr.eval,u.eq,v.eq]; rfl⟩
  | .put k h a b =>
    let v := normal b
    ⟨.put k h a v.term,by intro ρ; rw [Expr.eval,Expr.eval,v.eq]⟩
  | a => unchanged a

def norm (x : Expr) := (normal x).term
theorem norm_eval (ρ : Inputs) (x : Expr) : (norm x).eval ρ = x.eval ρ := (normal x).eq ρ

section
open Oath.Sharing (emptyTable)
open Oath.Sharing.Memo

private def confirm (x y : Expr) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ => inferInstance

-- Preserve the exact normal form, including the untouched old register
-- of a partial write and the opaque floating-point operations.
private def normalize {β : Type} [Subsingleton β] (v : Expr) (c : Cache norm)
    (done : Finish norm v β) : β :=
  visit confirm v c done fun save =>
    match v with
    | .cut w a =>
      normalize a c fun x c =>
        save ⟨(shorten w x.val).term,by rw [x.property]; rfl⟩ c
    | .bin k w a b =>
      normalize a c fun x c =>
        normalize b c fun y c =>
          save ⟨(reduce k w x.val y.val).term,by rw [x.property,y.property]; rfl⟩ c
    | .put k high a b =>
      normalize b c fun y c =>
        save ⟨.put k high a y.val,by rw [y.property]; rfl⟩ c
    | .lit n => done ⟨.lit n,rfl⟩ c
    | .arg i w => done ⟨.arg i w,rfl⟩ c
    | .fp f k i x y => done ⟨.fp f k i x y,rfl⟩ c
termination_by structural v

def sharedNorm (v : Expr) :=
  (normalize (β := Exact (norm v)) v emptyTable fun t _ => t).val

@[csimp] theorem sharedNorm_eq : norm = sharedNorm := by
  funext v
  exact (normalize (β := Exact (norm v)) v emptyTable fun t _ => t).property.symm

end

end Oath.X64.LLVM.Loops
