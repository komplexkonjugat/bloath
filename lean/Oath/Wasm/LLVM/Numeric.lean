import Oath.Wasm.LLVM.Stack

/- Only exact scalar operations may disappear during normalization.
   An arithmetic Wasm instruction instead suspends with its own reply. -/
namespace Oath.Wasm.LLVM
open BIR.Generic (FP Integer)
set_option backward.match.sparseCases false

inductive N where
  | exact (x : E)
  | produce (f : FP) (x : E)

def N.models (ρ : Env) (t : Val) (calc' : Calculation) : N → Prop
  | .exact x => ∃ a, calc' = .exact a ∧ word t a = word t (x.eval ρ)
  | .produce f x => calc' = .arithmetic f (x.eval ρ) ∧ t = floatType f ∧ x.eval ρ < 2^f.width

theorem mod_word (t : Val) (a : Nat) : word t a = word t (a % 2^t.width) := by
  simp [word]

def exactOp (t : Val) (v : Env → Calculation) (op : Op) (x y : E)
    (law : ∀ ρ, ∃ a, v ρ = .exact a ∧ word t a = word t (op.eval (x.eval ρ) (y.eval ρ))) :
    Build fun n : N => ∀ ρ, n.models ρ t (v ρ) :=
  some ⟨.exact (E.make op x y),by
    intro ρ
    rw [N.models,E.make_eval]
    exact law ρ⟩

theorem beq (a b : Nat) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq]

theorem positive_half (w a : Nat) (small : a < 2^w) :
    decide ((-1 : Int) < signedWord w a) = decide (a < 2^w/2) := by
  change decide ((-1 : Int) < Integer.value ⟨w,true⟩ a) = _
  rw [Integer.value]
  by_cases lt : a < 2^w/2
  · simp only [Integer.modulus,ge_iff_le,Bool.true_and,decide_eq_false (Nat.not_le_of_lt lt),
      Bool.false_eq_true,ite_false,decide_eq_true lt]
    exact decide_eq_true (Int.lt_of_lt_of_le (by decide : (-1 : Int) < 0) (Int.natCast_nonneg a))
  · simp only [Integer.modulus,ge_iff_le,Bool.true_and,decide_eq_true (Nat.le_of_not_lt lt),
      ite_true,decide_eq_false lt]
    apply decide_eq_false
    rw [Int.lt_iff_add_one_le]
    exact Int.not_le.mpr (Int.sub_neg_of_lt (Int.ofNat_lt.mpr small))

def one (k : Nat) (t : Val) (x : E) :
    Build fun n : N => ∀ ρ, n.models ρ t (Numeric.one k (x.eval ρ)) :=
  match k with
  | 0x45 | 0x50 => exactOp _ _ .eq x (.num 0) (by
    intro ρ; refine ⟨_,rfl,?_⟩; change word _ (_ == 0).toNat = _; rw [beq]; rfl)
  | 0x8b => some ⟨.exact (E.abs .f32 x),by
    intro ρ; refine ⟨_,rfl,?_⟩; rw [E.abs_eval]; rfl⟩
  | 0x99 => some ⟨.exact (E.abs .f64 x),by
    intro ρ; refine ⟨_,rfl,?_⟩; rw [E.abs_eval]; rfl⟩
  | 0x8c =>
    if h : x.hi < 2^FP.f32.width then some ⟨.exact (E.neg .f32 x),by
      intro ρ; refine ⟨_,rfl,?_⟩; rw [E.neg_eval ρ _ (E.small ρ h)]; rfl⟩ else none
  | 0x9a =>
    if h : x.hi < 2^FP.f64.width then some ⟨.exact (E.neg .f64 x),by
      intro ρ; refine ⟨_,rfl,?_⟩; rw [E.neg_eval ρ _ (E.small ρ h)]; rfl⟩ else none
  | 0xa7 | 0xad | 0xbc | 0xbd | 0xbe | 0xbf => some ⟨.exact x,fun _ => ⟨_,rfl,rfl⟩⟩
  | _ => none

def shift (w : Nat) (t : Val) (x y : E) (v : Env → Calculation)
    (h : ∀ ρ, v ρ = .exact (x.eval ρ * 2^(y.eval ρ%w))) :
    Build fun n : N => ∀ ρ, n.models ρ t (v ρ) :=
  if eq : t.width = w then
    match y with
    | .num c => exactOp _ _ (.mul w) x (.num (2^(c%w))) (by
      intro ρ
      refine ⟨_,h ρ,?_⟩
      rw [Op.eval,← eq]; exact mod_word ..)
    | _ => none
  else none

def two (k : Nat) (t : Val) (x y : E) :
    Build fun n : N => ∀ ρ, n.models ρ t (Numeric.two k (x.eval ρ) (y.eval ρ)) :=
  match hk : k with
  | 0x46 | 0x51 => exactOp _ _ .eq x y (by
    intro ρ; refine ⟨_,rfl,?_⟩; change word _ (_ == _).toNat = _; rw [beq]; rfl)
  | 0x49 | 0x54 => exactOp _ _ .lt x y fun _ => ⟨_,rfl,rfl⟩
  | 0x4b | 0x56 => exactOp _ _ .lt y x fun _ => ⟨_,rfl,rfl⟩
  | 0x4a =>
    if h : y = .num (2^32-1) ∧ x.hi < 2^32 then
      exactOp _ _ .lt x (.num (2^32/2)) (by
        intro ρ; rw [h.1]; refine ⟨_,rfl,?_⟩
        exact congrArg (fun b : Bool => word t b.toNat) (positive_half 32 _ (E.small ρ h.2)))
    else none
  | 0x55 =>
    if h : y = .num (2^64-1) ∧ x.hi < 2^64 then
      exactOp _ _ .lt x (.num (2^64/2)) (by
        intro ρ; rw [h.1]; refine ⟨_,rfl,?_⟩
        exact congrArg (fun b : Bool => word t b.toNat) (positive_half 64 _ (E.small ρ h.2)))
    else none
  | 0x6a => if h : t = .i32 then exactOp _ _ (.add 32) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x6b => if h : t = .i32 then exactOp _ _ (.sub 32) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x6c => if h : t = .i32 then exactOp _ _ (.mul 32) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x71 => exactOp _ _ (.band 32) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x72 => exactOp _ _ (.bor 32) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x73 => exactOp _ _ (.xor 32) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x74 => shift 32 t x y _ fun _ => rfl
  | 0x7c => if h : t = .i64 then exactOp _ _ (.add 64) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x7d => if h : t = .i64 then exactOp _ _ (.sub 64) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x7e => if h : t = .i64 then exactOp _ _ (.mul 64) x y (by
      intro ρ; subst t; exact ⟨_,rfl,mod_word ..⟩) else none
  | 0x83 => exactOp _ _ (.band 64) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x84 => exactOp _ _ (.bor 64) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x85 => exactOp _ _ (.xor 64) x y fun _ => ⟨_,rfl,rfl⟩
  | 0x86 => shift 64 t x y _ fun _ => rfl
  | 0x92 | 0x93 | 0x94 | 0x95 =>
    if h : t = .f32 then some ⟨.produce .f32 (.bin (.fp .f32 (16+(k-0x92))) x y),
      by subst k; intro ρ; refine ⟨rfl,h,?_⟩; rw [E.eval,Op.eval]; exact FP.binary_lt ..⟩ else none
  | 0xa0 | 0xa1 | 0xa2 | 0xa3 =>
    if h : t = .f64 then some ⟨.produce .f64 (.bin (.fp .f64 (16+(k-0xa0))) x y),
      by subst k; intro ρ; refine ⟨rfl,h,?_⟩; rw [E.eval,Op.eval]; exact FP.binary_lt ..⟩ else none
  | _ => none

end Oath.Wasm.LLVM
