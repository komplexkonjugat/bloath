import Oath.Wasm.LLVM.Optimized.Ranges

namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (bits bits_range bits_digit Integer Arithmetic calculate)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

theorem xor_byte {a b : Nat} (x : a < 256) (y : b < 256) :
    bits (· != ·) 32 a b = bits (· != ·) 8 a b := by
  apply bits_ext _ _ _ _ (Nat.lt_trans (bits_range ..) (by decide))
  intro i _
  rw [bits_digit]
  by_cases h : i < 8
  · rw [decide_eq_true h,Bool.true_and]
  · rw [decide_eq_false h,Bool.false_and,high_clear (w := 8) x (Nat.le_of_not_lt h),
      high_clear (w := 8) y (Nat.le_of_not_lt h)]; rfl

theorem xor_zero {x w : Nat} (h : x < 2^w) : bits (· != ·) w x 0 = x := by
  apply bits_ext _ _ _ _ h
  intro i _
  simp [BIR.Generic.digit]

theorem xor_comm (x y w : Nat) : bits (· != ·) w x y = bits (· != ·) w y x := by
  apply bits_ext _ _ _ _ (bits_range ..)
  intro i hi
  rw [bits_digit,decide_eq_true hi,Bool.true_and]
  cases BIR.Generic.digit x i <;> cases BIR.Generic.digit y i <;> rfl

-- Ordering only determines which proved permutation to try. Exact
-- expression equality is still required at the exit.
def orderKey : E → List Nat
  | .num x => [0,x]
  | .param w i => [1,w,i]
  | .reply f i => [2,f.width,i]
  | .bin op x y =>
    let tag := match op with
      | .add w => [3,w] | .sub w => [4,w] | .mul w => [5,w]
      | .band w => [6,w] | .bor w => [7,w] | .xor w => [8,w]
      | .eq => [9] | .lt => [10] | .fp f k => [11,f.width,k]
    tag ++ orderKey x ++ orderKey y

def later : List Nat → List Nat → Bool
  | [],_ => false
  | _::_,[] => true
  | a::xs,b::ys => if a = b then later xs ys else decide (b < a)

def insertXor (w : Nat) (x : E) : (y : E) → {z : E // ∀ ρ,
    bits (· != ·) w (x.eval ρ) (y.eval ρ) = z.eval ρ}
  | .bin (.xor u) a b =>
    if h : u = w ∧ later (orderKey x) (orderKey a) then
      let r := insertXor w x b
      ⟨.bin (.xor w) a r.val,by
        intro ρ
        simp only [E.eval,Op.eval,h.1]
        rw [← xor_join,xor_comm (x.eval ρ),xor_join,r.property]⟩
    else ⟨.bin (.xor w) x (.bin (.xor u) a b),fun _ => rfl⟩
  | y =>
    if later (orderKey x) (orderKey y) then
      ⟨.bin (.xor w) y x,fun _ => xor_comm ..⟩
    else ⟨.bin (.xor w) x y,fun _ => rfl⟩

-- Right-associate integer XOR only. Floating operations never pass
-- through this normalization, even when their bits are in i32 locals.
def joinXor (w : Nat) : (x y : E) → {z : E // ∀ ρ,
    bits (· != ·) w (x.eval ρ) (y.eval ρ) = z.eval ρ}
  | .bin (.xor u) a b,y =>
    if h : u = w then
      let r := joinXor w b y
      let z := insertXor w a r.val
      ⟨z.val,by
        intro ρ; simp only [h,E.eval,Op.eval,xor_join,r.property,z.property]⟩
    else ⟨.bin (.xor w) (.bin (.xor u) a b) y,fun _ => rfl⟩
  | x,y =>
    if h : x = .num 0 ∧ y.hi < 2^w then
      ⟨y,by intro ρ; rw [h.1,xor_comm]; exact xor_zero (E.small ρ h.2)⟩
    else if h : y = .num 0 ∧ x.hi < 2^w then
      ⟨x,by intro ρ; rw [h.1]; exact xor_zero (E.small ρ h.2)⟩
    else insertXor w x y

def simplify (g : Cuts) : (x : E) → {z : E // ∀ ρ, On g ρ → x.eval ρ = z.eval ρ}
  | .bin (.band w) x (.num m) =>
    let n := (m+1).log2
    if h : n < 8 ∧ n ≤ w ∧ m = 2^n-1 then
      ⟨.bin (.band n) x (.num (2^n-1)),by
        intro ρ _
        simp only [E.eval,Op.eval]
        exact (congrArg (bits (· && ·) w (x.eval ρ)) h.2.2).trans
          ((mask w _ n h.2.1).trans (mask n _ n (Nat.le_refl _)).symm)⟩
    else ⟨.bin (.band w) x (.num m),fun _ _ => rfl⟩
  | .bin (.xor w) x y =>
    if h : w = 32 ∧ x.hi < 256 ∧ y.hi < 256 then
      let z := joinXor 8 x y
      ⟨z.val,by
        intro ρ _; rw [E.eval,Op.eval,h.1,xor_byte (E.small ρ h.2.1) (E.small ρ h.2.2)]
        exact z.property ρ⟩
    else
      let z := joinXor w x y
      ⟨z.val,fun ρ _ => z.property ρ⟩
  | .bin (.add 32) x (.num c) =>
    let b := range g x
    let d := 2^32-c
    if h : c ≤ 2^32 ∧ d ≤ b.val.lo ∧ b.val.hi < 256 ∧ 0 < d then
      ⟨E.make (.add 8) x (.num (256-d)),by
        intro ρ ok
        obtain ⟨lo,hi⟩ := b.property ρ ok
        have le := Nat.le_trans h.2.1 lo
        have small := Nat.lt_of_le_of_lt hi h.2.2.1
        have eq := minus (w := 32) (Nat.lt_trans small (by decide)) le
        unfold d at eq
        rw [Nat.sub_sub_self h.1] at eq
        rw [E.eval,Op.eval,E.eval,eq,E.make_eval,Op.eval,E.eval]
        exact (minus (w := 8) small le).symm⟩
    else ⟨.bin (.add 32) x (.num c),fun _ _ => rfl⟩
  | a => ⟨a,fun _ _ => rfl⟩

def splitAt (x : E) (n : Nat) : E × Nat :=
  match x with
  | .bin (.add w) a (.num b) => (a,2^w-b+n)
  | _ => (x,n)

def ask : E → Option (E × Nat)
  | .bin .lt x (.num n) => some (splitAt x n)
  | .bin .lt (.num n) x => some (splitAt x (n+1))
  | .bin .eq x (.num 0) => ask x
  | _ => none

def arithRule (g : Cuts) (t : Integer) (op : Arithmetic) (x y : E) :
    Build fun z : Except Nat E => ∀ ρ, On g ρ →
      calculate t op (x.eval ρ) (y.eval ρ) = z.map (E.eval ρ) := do
  if raw : t.signed = false ∧ x.hi < t.modulus ∧ 0 < t.bits then
    match op,y with
    | .mul,y =>
      let a ← compute [] t .mul x y
      return ⟨a.val,fun ρ _ => a.property ρ (by intro _ h; contradiction)⟩
    | .shr,.num n =>
      if h : n < t.bits then
        let z ← right g x n
        return ⟨.ok z.val,by
          intro ρ ok
          rw [E.eval,(BIR.Generic.shift_exact (t := t) h _).2,
            BIR.Generic.logical_right (E.small ρ raw.2.1) (by simp [Integer.value,raw.1]),
            z.property ρ ok]; rfl⟩
      else none
    | .sub,.num n =>
      let r := range g x
      if h : n ≤ r.val.lo then
        let z := simplify g (E.make (.add t.bits) x (.num (t.modulus-n)))
        return ⟨.ok z.val,by
          intro ρ ok
          have le := Nat.le_trans h (r.property ρ ok).1
          have lt := E.small ρ raw.2.1
          simp only [Except.map,← z.property ρ ok,E.eval,E.make_eval,Op.eval,Integer.modulus,
            minus (w := t.bits) lt le]
          apply ((BIR.Generic.arithmetic_exact (t := t) raw.2.2 _ _).2.1.1 _).mpr
          refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) lt,?_⟩
          simp [Integer.value,raw.1,Int.ofNat_sub le]⟩
      else none
    | .add,.num n =>
      let b ← below g x (t.modulus-n)
      return ⟨if b.val then .ok (E.make (.add t.bits) x (.num n)) else .error 0,by
        intro ρ ok
        have test : decide (x.eval ρ+n < t.modulus) = b.val := by
          rw [← b.property ρ ok,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
            Nat.lt_sub_iff_add_lt]
        simp only [calculate,Integer.value,raw.1,Bool.false_and,Bool.false_eq_true,ite_false,
          Integer.fits,← Int.natCast_add,Int.natCast_nonneg,true_and,Int.ofNat_lt,E.eval,test,
          Integer.encode_nat]
        split <;> simp only [Except.map,E.make_eval,Op.eval,Integer.modulus,E.eval]⟩
    | _,_ => none
  else none

end Oath.Wasm.LLVM.Optimized
