import Oath.BIR.Numerals
import Oath.BIR.State
import Oath.BIR.Words

/- Quote the independently reconstructed expression into the checked
   object language. All semantic equations below quantify over substitutions;
   the same reconstruction serves the open entry and the closed witness. -/
namespace Oath.BIR
open Term
set_option backward.match.sparseCases false

inductive Encoding where
  | unsigned (narrow : Nat)
  | compact (narrow : Nat)
  | signed
  deriving DecidableEq

def signedBound := lam N (lessEq ♯0 (glob 45 ⋆ numeral 63))

-- The original unsigned library predates the product slot. Never
-- interpret an unpinned global as multiplication in that environment.
def Encoding.product : Encoding → Term
  | .unsigned _ => productBody
  | _ => glob 127

def Encoding.number : Encoding → Nat → Term
  | .unsigned _ => numeral
  | _ => BIR.compact

theorem Encoding.sub_number (enc : Encoding) (n : Nat) :
    sub σ (enc.number n) = enc.number n := by
  cases enc <;> first | exact sub_numeral n σ | exact sub_compact n

structure Encoding.supported (enc : Encoding) (D : Defs) : Prop where
  bound : enc = .signed → Red D (glob 194) signedBound
  mul : Red D enc.product productBody
  number : ∀ n, Denotes D (enc.number n) n

def Encoding.width (enc : Encoding) (n : Nat) : Term :=
  match enc with
  | .unsigned w | .compact w => if n = w+w then plus (numeral w) (numeral w) else numeral n
  | .signed => numeral n

def Encoding.bound (enc : Encoding) (ty : Ty) (a : Term) :=
  if enc = .signed ∧ ty = .i64 then glob 194 ⋆ a
  else lessEq a (glob 45 ⋆ enc.width ty.bits)

def putTerm (a i v : Term) :=
  lam N (glob 11 ⋆ N ⋆ (glob 37 ⋆ ♯0 ⋆ shift 1 i) ⋆ shift 1 v ⋆ (shift 1 a ⋆ ♯0))

theorem sub_shift_one (σ : Nat → Term) (t : Term) :
    sub (up σ) (shift 1 t) = shift 1 (sub σ t) := by
  simp only [shift,sub_rename,rename_sub]
  rfl

theorem Encoding.sub_width (enc : Encoding) (n : Nat) : sub σ (enc.width n) = enc.width n := by
  cases enc with
  | signed => exact numeral_closed n σ
  | unsigned w | compact w =>
    simp only [width]
    split
    · simp only [plus,sub,sub_numeral]
    · exact numeral_closed n σ

def Result.normal : Result → Bool
  | .returned _ => true
  | _ => false

def Result.excluded : Result → Bool
  | .denied => true
  | _ => false

def Result.value : Result → Nat
  | .returned n => n
  | _ => 0

def Result.pack (r : Result) :=
  flags (boolean r.normal) (boolean r.excluded) (numeral r.value)

namespace Library
variable {D : Defs} {enc : Encoding} {r : Result} (L : Library D)
include L

theorem width (enc : Encoding) (n : Nat) : Denotes D (enc.width n) n := by
  cases enc with
  | signed => exact .refl _
  | unsigned w | compact w =>
    simp only [Encoding.width]
    split
    · subst n; exact L.add (.refl _) (.refl _)
    · exact .refl _

theorem bound (e : enc.supported D) (a : Denotes D v n) (ty : Ty) :
    Truth D (enc.bound ty v) (decide (n < 2 ^ ty.bits)) := by
  unfold Encoding.bound
  split
  · rename_i h
    obtain ⟨eq,rfl⟩ := h
    refine (one (e.bound eq) v).conv.trans ?_
    exact L.fits a (bits := 63) (.refl _)
  · exact L.fits a (L.width enc ty.bits)

theorem put_denotes (a : ReadsBytes D t data) (i : Denotes D index atI)
    (v : Denotes D value byte) :
    ReadsBytes D (putTerm t index value) (storeByte data atI byte) := by
  intro j
  have undo (u : Term) : Term.sub (push (numeral j) var) (shift 1 u) = u := inst_shift _ _
  refine (one (Red.refl (a := putTerm t index value)) (numeral j)).conv.trans ?_
  simp only [Term.sub,undo,pushMany,push]
  refine (L.choose N (L.same (m := j) (.refl _) i) _ _).trans ?_
  by_cases same : j = atI
  · subst j
    rw [ite_eq_left (decide_eq_true rfl),load_store_same]
    exact v
  · rw [ite_eq_right (mt of_decide_eq_true same),load_store_other _ _ _ _ same]
    exact a j
theorem branch (h : Truth D c b) (t f : Term) :
    Conv D (glob 98 ⋆ c ⋆ t ⋆ f) (if b then t else f) :=
  (three (L .branch) c t f).conv.trans (L.choose (glob 91) h t f)

theorem normal (a : Conv D t r.pack) : Truth D (glob 92 ⋆ t) r.normal :=
  (Conv.arg _ a).trans ((one (L .normal) _).conv.trans (.root .fst))

theorem excluded (a : Conv D t r.pack) : Truth D (glob 93 ⋆ t) r.excluded := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .excluded) _).conv.trans
    ((Conv.arg _ pair).trans (.root .fst)))

theorem value (a : Conv D t r.pack) : Denotes D (glob 94 ⋆ t) r.value := by
  have pair : Conv D (proj .second B (andT B N) r.pack)
      (mkPair B N (boolean r.excluded) (numeral r.value)) := .root .snd
  exact (Conv.arg _ a).trans ((one (L .value) _).conv.trans
    ((Conv.arg _ pair).trans (.root .snd)))

end Library
end Oath.BIR
