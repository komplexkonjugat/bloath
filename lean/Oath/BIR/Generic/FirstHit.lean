import Oath.BIR.Generic.LoopValues

/- The result predicate is independent of every branch, guard and exit
   in the linked program. Interpret the two mathematical definitions at
   their relocated slots, using the ordinary owned-array quotation. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term Model
set_option backward.match.sparseCases false

def FirstHit (n : Nat) (x : Inputs) (i : Nat) :=
  i ≤ n ∧ (∀ j, j < i → x j = 0) ∧ (i < n → 0 < x i)

namespace FirstHit

def skipped := lam N (lam (N ⇒' B) (lam N (andT (glob 23 ⋆ ♯0 ⋆ ♯2)
  (N ⇒' (glob 24 ⋆ ♯0 ⋆ ♯1) ⇒' (glob 10 ⋆ (♯3 ⋆ ♯1))))))

def hit := lam N (lam (N ⇒' B) (lam N (andT (glob 219 ⋆ ♯2 ⋆ ♯1 ⋆ ♯0)
  ((glob 24 ⋆ ♯0 ⋆ ♯2) ⇒' holdsT (♯2 ⋆ ♯1)))))

def pinned (m : Module) := decide (bodyAt m 10 = some (lam B (ident B ♯0 F)) ∧
  bodyAt m 219 = some skipped ∧ bodyAt m 220 = some hit)

def flags (enc : Encoding) (ρ : Vars) (n : Nat) :=
  lam N (below Z (shift 1 ((inputWords 0 n).code enc ρ emptyBindings) ⋆ ♯0))

def code (enc : Encoding) (ρ : Vars) (n : Nat) := glob 220 ⋆ numeral n ⋆ flags enc ρ n

theorem sub_code (n : Nat) :
    sub σ (code enc ρ n) = code enc (fun i => sub σ (ρ i)) n := by
  simp only [code,flags,below,N,Z,sub,sub_shift_one,sub_numeral,Bytes.sub_code]
  rfl

variable {D : Defs} {enc : Encoding} {ρ : Vars} {x : Inputs} {m : Module}
variable (L : Library D) (e : Support D enc) (input : ∀ i, Denotes D (ρ i) (x i))
include L e input

theorem read (inside : j < n) :
    Truth D (flags enc ρ n ⋆ numeral j) (decide (0 < x j)) := by
  have val := (inputWords 0 n).denotes L e input (empty_reads D) j
  rw [inputWords_eval,words_read inside,Nat.zero_add] at val
  refine (Conv.root .beta).trans ?_
  change Truth D (below Z (inst (shift 1 _) (numeral j) ⋆ numeral j)) _
  rw [inst_shift]
  exact L.lt (.refl _) val

omit e input in
private theorem ltIntro (yes : i < n) :
    Has D (con .refl ⋆ B ⋆ below (numeral i) (numeral n)) (glob 24 ⋆ numeral i ⋆ numeral n) := by
  have ok := L.lt (m := i) (n := n) (.refl _) (.refl _)
  rw [decide_eq_true yes] at ok
  exact (L.holds_intro ok).cast (two (L .ltType) _ _).conv.symm

theorem sound (h : Checked m D) (pins : pinned m = true)
    (proof : Has D t (code enc ρ n ⋆ numeral i)) : FirstHit n x i := by
  obtain ⟨neg,skip,first⟩ := of_decide_eq_true pins
  let a := flags enc ρ n
  have result : Has D t (andT (glob 219 ⋆ numeral n ⋆ a ⋆ numeral i)
      ((glob 24 ⋆ numeral i ⋆ numeral n) ⇒' shift 1 (holdsT (a ⋆ numeral i)))) :=
    proof.cast (three (h.body first) (numeral n) a (numeral i)).conv
  obtain ⟨_,_,left,right⟩ := h.split L result
  have skippedAll : Has D _ (andT (glob 23 ⋆ numeral i ⋆ numeral n)
      (N ⇒' (glob 24 ⋆ ♯0 ⋆ shift 1 (numeral i)) ⇒'
        (glob 10 ⋆ (shift 1 (shift 1 a) ⋆ ♯1)))) :=
    left.cast (three (h.body skip) (numeral n) a (numeral i)).conv
  obtain ⟨_,_,bound,prior⟩ := h.split L skippedAll
  have le := h.le L bound (i := i) (j := n) (.refl _) (.refl _)
  refine ⟨le,?_,?_⟩
  · intro j before
    have miss := h.applyPi prior (numeral_typed D j)
    change Has D _ ((glob 24 ⋆ numeral j ⋆ inst (shift 1 (numeral i)) (numeral j)) ⇒'
      (glob 10 ⋆ (sub (up (push (numeral j) var)) (shift 1 (shift 1 a)) ⋆ shift 1 (numeral j)))) at miss
    rw [inst_shift,sub_shift_one] at miss
    change Has D _ ((glob 24 ⋆ numeral j ⋆ numeral i) ⇒'
      shift 1 (glob 10 ⋆ (inst (shift 1 a) (numeral j) ⋆ numeral j))) at miss
    rw [inst_shift] at miss
    have bad := h.implication miss (ltIntro L before)
    have zero := h.bit (bad.cast (one (h.body neg) _).conv)
      (read L e input (Nat.lt_of_lt_of_le before le)) (w := false) (.refl _)
    exact Nat.eq_zero_of_not_pos fun pos => Bool.noConfusion ((decide_eq_true pos).symm.trans zero)
  · intro inside
    exact of_decide_eq_true (h.holds L (h.implication right (ltIntro L inside)) (read L e input inside))

end FirstHit
end Oath.BIR.Generic.Loops
