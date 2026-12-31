import Oath.BIR.Generic.Expressions
import Oath.BIR.Signed

/- Reduction of the transparent scalar definitions. In particular the
   proof of the word fold recurs on the declared width. It never needs a
   bitwise operation on unbounded naturals. -/
namespace Oath.BIR.Generic.Scalar
open Term
set_option backward.match.sparseCases false
variable {D : Defs}

theorem digits_value (bound : n ≤ k) : magnitude (BIR.bits k n) = n := by
  induction k generalizing n with
  | zero => exact (Nat.eq_zero_of_le_zero bound).symm
  | succ k ih =>
    rw [BIR.bits]
    split
    · subst n; rfl
    · next _ =>
      have small : n/2 < k+1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (Nat.lt_of_le_of_lt bound (by rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)))
      simp only [magnitude,ih (Nat.le_of_lt_succ small),← Nat.two_mul]
      have bit : (n%2 == 1).toNat = n%2 := by
        rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e] <;> rfl
      rw [bit,Nat.div_add_mod]

theorem compact_denotes (L : Library D) (even : Red D (glob 125) doubleBody)
    (odd : Red D (glob 126) oddBody) (n : Nat) : Denotes D (compact n) n := by
  unfold compact
  split
  · exact .refl _
  · simpa only [digits_value (Nat.le_refl n)] using L.digits even odd (BIR.bits n n)

private abbrev foldN (step : Term) (n : Nat) :=
  inductionN (andT N N) (mkPair N N Z Z) step (numeral n)

theorem half (L : Library D) (a : Denotes D x n) : Denotes D (glob 52 ⋆ x) (n/2) := by
  have pair (i : Nat) : Conv D (foldN halfStep i)
      (mkPair N N (numeral ((i+1)/2)) (numeral (i/2))) := by
    induction i with
    | zero => exact .root .nz
    | succ i ih =>
      let prev := foldN halfStep i
      have first : Denotes D (proj .first N N prev) ((i+1)/2) :=
        (Conv.arg _ ih).trans (.root .fst)
      have second : Denotes D (proj .second N N prev) (i/2) :=
        (Conv.arg _ ih).trans (.root .snd)
      refine (Conv.root .ns).trans ((two (Red.refl (a := halfStep)) (numeral i) prev).conv.trans ?_)
      rw [show (i.succ+1)/2 = (i/2).succ from Nat.add_div_right i (by decide : 0 < 2)]
      exact (Conv.arg _ (.arg S second)).app first
  have eq := (Conv.arg (glob 50) a).trans ((one (L .halves) _).conv.trans (pair n))
  exact (one (L .half) x).conv.trans ((Conv.arg _ eq).trans (.root .snd))

theorem capacity (L : Library D) (a : Denotes D x n) :
    Denotes D (glob 45 ⋆ x) (2^n-1) := by
  refine (Conv.arg _ a).trans ((one (L .capacity) (numeral n)).conv.trans ?_)
  change Denotes D (inductionN N Z capStep (numeral n)) (2^n-1)
  clear a
  induction n with
  | zero => exact .root .nz
  | succ n ih =>
    have eq : 2^n.succ-1 = ((2^n-1)+(2^n-1)).succ := by
      rw [Nat.pow_succ,Nat.mul_two]
      generalize h : 2^n = v
      have pos := Nat.two_pow_pos n
      rw [h] at pos
      cases v with
      | zero => contradiction
      | succ v => rw [Nat.succ_add]; rfl
    rw [eq]
    refine (Conv.root .ns).trans ?_
    exact (two (Red.refl (a := capStep)) _ _).conv.trans (.arg S (L.add ih ih))

theorem fits (L : Library D) (a : Denotes D x n) (w : Denotes D width k) :
    Truth D (lessEq x (glob 45 ⋆ width)) (decide (n < 2^k)) := by
  have eq : (n ≤ 2^k-1) = (n < 2^k) := propext (Nat.le_pred_iff_lt (Nat.two_pow_pos k))
  simpa only [eq] using L.le a (capacity L w)

-- At divisor zero each successor increments the first projection and
-- resets the second. Only the guard can authorize use of the quotient.
def quotient (n d : Nat) := if d = 0 then n else n/d
def remainder (n d : Nat) := if d = 0 then 0 else n%d

theorem division (L : Library D) (n d : Nat) :
    Conv D (foldN (divideStep (numeral d)) n)
      (mkPair N N (numeral (quotient n d)) (numeral (remainder n d))) := by
  induction n with
  | zero =>
    simp only [quotient,remainder,Nat.zero_div,Nat.zero_mod,ite_self]
    exact .root .nz
  | succ n ih =>
    let step := divideStep (numeral d)
    let prev := foldN step n
    have q : Denotes D (proj .first N N prev) (quotient n d) :=
      (Conv.arg _ ih).trans (.root .fst)
    have r : Denotes D (proj .second N N prev) (remainder n d) :=
      (Conv.arg _ ih).trans (.root .snd)
    have beta : Conv D (step ⋆ numeral n ⋆ prev) (glob 76 ⋆ numeral d ⋆ prev) := by
      refine (two (Red.refl (a := step)) _ _).conv.trans ?_
      simp only [Term.sub,shift,(numeral_closed d).rename,sub_numeral]
      exact .refl _
    have test := L.lt (m := remainder n d + 1) (.arg S r) (y := numeral d) (n := d) (.refl _)
    refine (Conv.root .ns).trans (beta.trans ((two (L .advance) _ _).conv.trans
      ((L.choose (andT N N) test _ _).trans ?_)))
    by_cases zero : d = 0
    · subst d; exact (Conv.arg _ (.arg S q)).fn _
    have pos := Nat.pos_of_ne_zero zero
    simp only [quotient,remainder,ite_eq_right zero] at q r ⊢
    by_cases small : n%d+1 < d
    · have eq : (n+1)/d = n/d ∧ (n+1)%d = n%d+1 :=
        (Nat.div_mod_unique pos).mpr ⟨by rw [Nat.add_right_comm,Nat.mod_add_div],small⟩
      rw [ite_eq_left (decide_eq_true small),eq.1,eq.2]
      exact (Conv.arg _ q).app (.arg S r)
    · have carry : n%d+1 = d := Nat.le_antisymm (Nat.mod_lt n pos) (Nat.le_of_not_gt small)
      have eq : (n+1)/d = n/d+1 ∧ (n+1)%d = 0 :=
        (Nat.div_mod_unique pos).mpr ⟨by
          rw [Nat.zero_add,Nat.mul_succ]
          exact (congrArg (d*(n/d) + ·) carry.symm).trans
            ((Nat.add_assoc ..).symm.trans (congrArg Nat.succ (Nat.div_add_mod n d))),pos⟩
      rw [ite_eq_right (mt of_decide_eq_true small),eq.1,eq.2]
      exact (Conv.arg _ (.arg S q)).fn _

theorem divmod (L : Library D) (a : Denotes D x n) (b : Denotes D y d) :
    Denotes D (glob 78 ⋆ x ⋆ y) (quotient n d) ∧ Denotes D (glob 79 ⋆ x ⋆ y) (remainder n d) := by
  have eq := ((Conv.arg (glob 77) a).app b).trans
    ((two (L .divmod) (numeral n) (numeral d)).conv.trans (division L n d))
  exact ⟨(two (L .quotient) x y).conv.trans ((Conv.arg _ eq).trans (.root .fst)),
    (two (L .remainder) x y).conv.trans ((Conv.arg _ eq).trans (.root .snd))⟩

theorem power (L : Library D) (a : Denotes D x n) : Denotes D (Words.power x) (2^n) := by
  have eq : (2^n-1).succ = 2^n := Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)
  rw [← eq]
  exact .arg S (capacity L a)

theorem narrow (L : Library D) (a : Denotes D x n) (w : Nat) :
    Denotes D (Words.narrow (numeral w) x) (n % 2^w) := by
  have eq := (divmod L a (power L (n := w) (.refl _))).2
  rwa [remainder,ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos w))] at eq

private theorem digit_value (L : Library D) (low : Truth D t b) (high : Denotes D u n) :
    Denotes D (Words.digit t u) (b.toNat + 2*n) := by
  refine (L.choose N low _ _).trans ?_
  rw [Nat.two_mul]
  cases b with
  | false => rw [Bool.toNat_false,Nat.zero_add]; exact L.add high high
  | true => rw [Bool.toNat_true,Nat.one_add]; exact .arg S (L.add high high)

theorem zip (L : Library D) (op : Bool) (w : Nat) (a : Denotes D x m) (b : Denotes D y n) :
    Denotes D (Words.fold op w ⋆ x ⋆ y) (bits (if op then (· || ·) else (· && ·)) w m n) := by
  induction w generalizing x y m n with
  | zero =>
    exact (((Conv.root .nz).fn x).fn y).trans (two (Red.refl (a := lam N (lam N Z))) x y).conv
  | succ w ih =>
    let tail := Words.fold op w
    have unroll : Conv D (Words.fold op (w+1) ⋆ x ⋆ y)
        (Words.digit (Words.join op x y) (tail ⋆ Words.high x ⋆ Words.high y)) := by
      refine (((Conv.root .ns).fn x).fn y).trans ?_
      cases op <;> exact (four (Red.refl (a := Words.step _)) (numeral w) tail x y).conv
    have left := divmod L a (d := 2) (.refl _)
    have right := divmod L b (d := 2) (.refl _)
    have lowX := L.same left.2 (n := 1) (.refl _)
    have lowY := L.same right.2 (n := 1) (.refl _)
    let f : Bool → Bool → Bool := if op then (· || ·) else (· && ·)
    have low : Truth D (Words.join op x y) (f (decide (m%2 = 1)) (decide (n%2 = 1))) := by
      cases op
      · exact L.both lowX lowY
      · refine (L.choose B lowY Y (Words.low x)).trans ?_
        change Truth D (if decide (n%2 = 1) then Y else Words.low x)
          (decide (m%2 = 1) || decide (n%2 = 1))
        cases decide (n%2 = 1)
        · rw [Bool.or_false]; exact lowX
        · rw [Bool.or_true]; exact .refl _
    exact unroll.trans (digit_value L low (ih left.1 right.1))

end Oath.BIR.Generic.Scalar
