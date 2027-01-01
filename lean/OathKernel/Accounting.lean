import OathKernel.Checker
import OathKernel.Readout
import OathKernel.Resources

/- A nonzero returned register actually names an authorized leaf. Conversely
   an empty set of paths forces the word to be zero, including high bits. -/
namespace OathKernel

set_option backward.match.sparseCases false

theorem some_digit {m n : Nat} (lt : m < 2 ^ n) (nz : m ≠ 0) :
    ∃ i, i < n ∧ digit m i = true := by
  induction n generalizing m with
  | zero => exact False.elim (nz (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)))
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one m with lo|lo
    · have above : m / 2 ≠ 0 := by
        intro eq
        have same := Nat.mod_add_div m 2
        rw [lo, eq] at same
        exact nz same.symm
      have small : m / 2 < 2^n := by
        rw [Nat.pow_succ, Nat.mul_comm] at lt
        apply Nat.lt_of_not_ge
        intro le
        exact Nat.not_le_of_lt lt (Nat.le_trans (Nat.mul_le_mul_left 2 le) (Nat.mul_div_le ..))
      obtain ⟨i, less, good⟩ := ih small above
      exact ⟨i+1, Nat.succ_lt_succ less, by
        rw [digit, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        exact good⟩
    · exact ⟨0, Nat.zero_lt_succ n, by rw [digit, Nat.pow_zero, Nat.div_one, lo]; rfl⟩

variable {b z : Nat} {s : Request} {rows : List Row} {pin cert : Bytes}

theorem support_empty (h : Checked s rows z) :
    z = 0 ↔ ¬∃ i, hit z i = true := by
  constructor
  · rintro rfl ⟨i, e⟩
    rw [hit_zero] at e
    contradiction
  · intro empty
    by_cases zero : z = 0
    · exact zero
    obtain ⟨i, lt, yes⟩ := some_digit h.bounded zero
    exact False.elim (empty ⟨i, by simp only [hit, lt, yes, decide_true, Bool.and_self]⟩)

theorem conditional_leaf (h : check b pin cert = .conditional z) :
    ∃ a i g rows, request pin = some a ∧ openProof pin cert = some rows ∧ Checked a rows z ∧
      a.grants[i]? = some g ∧ hit z i = true := by
  obtain ⟨nz, a, qs, e, f, _, ok⟩ := conditional_sound h
  obtain ⟨i, lt, yes⟩ := some_digit ok.bounded nz
  have hitBit : hit z i = true := by simp only [hit, lt, yes, decide_true, Bool.and_self]
  have bound := ok.authorized i hitBit
  exact ⟨a, i, a.grants[i], qs, e, f, ok, Array.getElem?_eq_getElem bound, hitBit⟩

/- A concrete implementation change on the Lean side: handle the final row
   with one-row lookahead and no reversals of the rule list. -/
def feed (s : Request) (t : Table) : Book → List Row → Option Nat
  | _, [] => none
  | m, [r] => finish s m r
  | m, r :: q :: rs =>
    match submit t s.grants m r with
    | none => none
    | some v => feed s t v (q :: rs)

def forward (s : Request) (qs : List Row) :=
  match readNodes s.nodes qs with
  | none => none
  | some (t, rs) => feed s t {} rs

theorem feed_append (t : Table) (s : Request) (rs : List Row) (answer : Row) (m : Book) :
    feed s t m (rs ++ [answer]) =
      (rs.foldlM (submit t s.grants) m).bind (fun v => finish s v answer) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldlM_cons, List.cons_append]
    cases step : submit t s.grants m r with
    | none =>
      cases rs <;> simp only [List.nil_append, List.cons_append, feed, step] <;> rfl
    | some v =>
      have go := ih v
      cases rs <;> simp only [List.nil_append, List.cons_append, feed, step] <;> exact go

theorem forward_eq (s : Request) (qs : List Row) : forward s qs = verify s qs := by
  unfold forward verify
  cases readNodes s.nodes qs with
  | none => rfl
  | some both =>
    rcases both with ⟨t, rs⟩
    dsimp only
    cases e : rs.reverse with
    | nil =>
      have eq := congrArg List.reverse e
      rw [List.reverse_reverse] at eq
      rw [eq]
      rfl
    | cons a tail =>
      have eq := congrArg List.reverse e
      rw [List.reverse_reverse, List.reverse_cons] at eq
      rw [eq, feed_append]
      dsimp only
      cases tail.reverse.foldlM (submit t s.grants) ({} : Book) <;> rfl

def optimized : Checker := fun budget pin cert =>
  if pin.length ≤ cert.length ∧ cert.length ≤ 6 + 13 * min budget cap then
    match request pin, openProof pin cert with
    | some s, some rows => forward s rows
    | _, _ => none
  else none

theorem optimized_preserves : Preserves optimized run := by
  intro b pin cert z ok
  unfold optimized at ok
  unfold run
  split at ok
  next size =>
    rw [ite_eq_left size]
    split at ok
    next s p e f =>
      rw [e, f]
      rwa [forward_eq] at ok
    contradiction
  contradiction

end OathKernel
