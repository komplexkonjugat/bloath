import Oath.Wasm.LLVM.Path
import Oath.BIR.Generic.Arithmetic

/- The tag, width and signedness come from the linked instruction. A
   proved check still needs a successful calculation on this path. -/
namespace Oath.Wasm.LLVM
open BIR.Generic
set_option backward.match.sparseCases false

def binary (t : Integer) (k : Nat) (x y : E) :
    Build fun z : E => ∀ ρ, plain t k (x.eval ρ) (y.eval ρ) = some (z.eval ρ) :=
  if raw : x.hi < t.modulus ∧ y.hi < t.modulus then
    let a := fun ρ => E.small ρ raw.1
    let b := fun ρ => E.small ρ raw.2
    match k with
    | 5 => some ⟨E.make (.add t.bits) x y,by
      intro ρ; rw [E.make_eval]; exact (wrapping_arithmetic (a ρ) (b ρ)).1⟩
    | 6 => some ⟨E.make (.sub t.bits) x y,by
      intro ρ
      rw [E.make_eval,(wrapping_arithmetic (a ρ) (b ρ)).2.1,Op.eval]
      have le := Nat.le_trans (Nat.le_of_lt (b ρ)) (Nat.le_add_right t.modulus (x.eval ρ))
      change _ = some ((t.modulus + x.eval ρ - y.eval ρ) % t.modulus)
      rw [← Integer.encode_nat,Int.ofNat_sub le,Int.natCast_add,Int.add_sub_assoc]
      exact congrArg (some ∘ Int.toNat) (Int.add_emod_left _ _).symm⟩
    | 7 => some ⟨E.make (.mul t.bits) x y,by
      intro ρ; rw [E.make_eval]; exact (wrapping_arithmetic (a ρ) (b ρ)).2.2.1⟩
    | 9 => some ⟨E.make (.band t.bits) x y,by
      intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval]⟩
    | 10 => some ⟨E.make (.bor t.bits) x y,by
      intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval]⟩
    | 11 => some ⟨E.make (.xor t.bits) x y,by
      intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval]⟩
    | 21 =>
      if u : t.signed = false then some ⟨E.make .eq x y,by
        intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval,Integer.value,u,Int.ofNat_inj]⟩
      else none
    | 23 =>
      if u : t.signed = false then some ⟨E.make .lt x y,by
        intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval,Integer.value,u]⟩
      else none
    | 25 =>
      if u : t.signed = false then some ⟨E.make .lt y x,by
        intro ρ; rw [E.make_eval]; simp [plain,guard,a ρ,b ρ,Op.eval,Integer.value,u,gt_iff_lt]⟩
      else none
    | _ => none
  else none

def under (Γ : Facts) (x : E) (limit : Nat) :
    Build fun b => ∀ ρ, TrueAt Γ ρ → decide (x.eval ρ < limit) = b :=
  if h : x.hi < limit then some ⟨true,fun ρ _ => decide_eq_true (E.small ρ h)⟩
  else do
    let d ← branch Γ (E.make .lt x (.num limit))
    return ⟨d.val,by
      intro ρ ok
      have eq := d.property ρ ok
      rw [E.make_eval,Op.eval,E.eval] at eq
      have inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
        cases a <;> cases b <;> first | rfl | contradiction
      exact inj eq⟩

def fitsAdd (Γ : Facts) (x y : E) (m : Nat) :
    Build fun b => ∀ ρ, TrueAt Γ ρ → decide (x.eval ρ + y.eval ρ < m) = b :=
  if h : x.hi + y.hi < m then some ⟨true,fun ρ _ =>
    decide_eq_true (Nat.lt_of_le_of_lt (Nat.add_le_add (x.bound ρ) (y.bound ρ)) h)⟩
  else match y with
    | .num c => do
      let d ← under Γ x (m-c)
      return ⟨d.val,by
        intro ρ ok
        rw [← d.property ρ ok,E.eval,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
        exact Nat.lt_sub_iff_add_lt.symm⟩
    | _ => none

def fitsMul (Γ : Facts) (x y : E) (m : Nat) (pos : 0 < m) :
    Build fun b => ∀ ρ, TrueAt Γ ρ → decide (x.eval ρ * y.eval ρ < m) = b :=
  if h : x.hi * y.hi < m then some ⟨true,fun ρ _ =>
    decide_eq_true (Nat.lt_of_le_of_lt (Nat.mul_le_mul (x.bound ρ) (y.bound ρ)) h)⟩
  else match y with
    | .num (c+1) => do
      let d ← under Γ x ((m-1)/(c+1)+1)
      return ⟨d.val,by
        intro ρ ok
        rw [← d.property ρ ok,E.eval,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
          Nat.lt_iff_le_pred pos,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (Nat.succ_pos _)]⟩
    | _ => none

def compute (Γ : Facts) (t : Integer) (op : Arithmetic) (x y : E) :
    Build fun result : Except Nat E => ∀ ρ, TrueAt Γ ρ →
      calculate t op (x.eval ρ) (y.eval ρ) = result.map (E.eval ρ) :=
  if u : t.signed = false then
    match op with
    | .add => do
      let d ← fitsAdd Γ x y t.modulus
      return ⟨if d.val then .ok (E.make (.add t.bits) x y) else .error 0,by
        intro ρ ok
        simp only [calculate,Integer.value,u,Bool.false_and,Bool.false_eq_true,ite_false,
          Integer.fits,← Int.natCast_add,Int.natCast_nonneg,true_and,Int.ofNat_lt,d.property ρ ok,
          Integer.encode_nat]
        split <;> simp only [Except.map,E.make_eval,Op.eval,Integer.modulus]⟩
    | .mul => do
      let d ← fitsMul Γ x y t.modulus (Nat.two_pow_pos _)
      return ⟨if d.val then .ok (E.make (.mul t.bits) x y) else .error 0,by
        intro ρ ok
        simp only [calculate,Integer.value,u,Bool.false_and,Bool.false_eq_true,ite_false,
          Integer.fits,← Int.natCast_mul,Int.natCast_nonneg,true_and,Int.ofNat_lt,d.property ρ ok,
          Integer.encode_nat]
        split <;> simp only [Except.map,E.make_eval,Op.eval,Integer.modulus]⟩
    | _ => none
  else none

end Oath.Wasm.LLVM
