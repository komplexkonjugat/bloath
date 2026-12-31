import OathKernel.Observations

/- Numeric adequacy of the quiet-NaN choice and the two exact observations.
   The arithmetic operation supplies the canonical word. There is no choice
   at either use of the stored result. -/
namespace OathKernel

open Tree
set_option backward.match.sparseCases false

def Quiet (m c b : Nat) := b < m*2 ∧ c ≤ b % m
def Produced (m c a b : Nat) := a = b ∨ (a = c ∧ Quiet m c b)

theorem exact_result {m c a b : Nat} (other : a ≠ c) (h : Produced m c a b) : a = b :=
  h.elim id fun e => False.elim (other e.1)

theorem produce_canonical {m c b : Nat} (h : c < m) : Produced m c c b ↔ Quiet m c b := by
  constructor
  · rintro (rfl | ⟨_, q⟩)
    · rw [Quiet, Nat.mod_eq_of_lt h, Nat.mul_two]
      exact ⟨Nat.lt_of_lt_of_le h (Nat.le_add_right _ _), Nat.le_refl _⟩
    · exact q
  · exact fun q => .inr ⟨rfl, q⟩

theorem sign_exists {q : Nat} (h : q < 2) : ∃ t, bit (flag t) = q := by
  cases q with
  | zero => exact ⟨.nil, rfl⟩
  | succ q =>
    have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))
    rw [eq]
    exact ⟨highBit, rfl⟩

theorem sign_bound {a m : Nat} (h : a < m * 2) : a / m < 2 := by
  apply Nat.lt_of_not_ge
  intro big
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.mul_le_mul_left m big) (Nat.mul_div_le a m))

theorem payload_exists (p a : Nat) (lt : a < 2^p) : ∃ d, unsigned (payload p d) = a := by
  induction p generalizing a with
  | zero =>
    exact ⟨.nil, (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm⟩
  | succ p ih =>
    rw [Nat.pow_succ] at lt
    obtain ⟨s, bitValue⟩ := sign_exists (sign_bound lt)
    obtain ⟨d, value⟩ := ih (a % 2^p) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    refine ⟨.fork s d, ?_⟩
    change unsigned (payload p d) + bit (flag s) * 2^width (payload p d) = a
    rw [value, width_payload, bitValue, Nat.mul_comm, Nat.mod_add_div]

theorem ones_value (e : Nat) (t : Tree) :
    unsigned (leadingOnes e t) + 2^width t = unsigned t + 2^(width t + e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [leadingOnes, unsigned, show bit highBit = 1 from rfl, Nat.one_mul, width_ones,
        Nat.add_right_comm, ih, ← Nat.add_assoc (width t), Nat.pow_succ,
        Nat.mul_two, ← Nat.add_assoc]

def signUnit (e p : Nat) := 2^(p+(e+1))
def canonical (e p : Nat) := signUnit e p - 2^p

theorem canonical_sum (e p : Nat) : 2^p + canonical e p = signUnit e p :=
  Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem canonical_lt (e p : Nat) : canonical e p < signUnit e p :=
  Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem quiet_value (e p : Nat) (s d : Tree) :
    unsigned (quietWord e p s d) =
      unsigned (payload p d) + canonical e p + bit (flag s) * signUnit e p := by
  have add := ones_value (e+1) (payload p d)
  rw [width_payload] at add
  rw [quietWord, unsigned, width_ones, width_payload]
  apply congrArg (· + bit (flag s) * signUnit e p)
  apply Nat.add_right_cancel (m := 2^p)
  rw [add, Nat.add_assoc, Nat.add_comm (canonical e p), canonical_sum]
  rfl

theorem quiet_range (e p : Nat) (s d : Tree) :
    Quiet (signUnit e p) (canonical e p) (unsigned (quietWord e p s d)) := by
  refine ⟨?_, ?_⟩
  · have small := unsigned_bound (quietWord e p s d)
    rw [quiet_width, Nat.pow_succ] at small
    exact small
  · have h := unsigned_bound (payload p d)
    rw [width_payload] at h
    have small := Nat.add_lt_add_right h (canonical e p)
    rw [canonical_sum] at small
    rw [quiet_value, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
    exact Nat.le_add_left _ _

theorem quiet_complete (e p a : Nat) (q : Quiet (signUnit e p) (canonical e p) a) :
    ∃ s d, unsigned (quietWord e p s d) = a := by
  obtain ⟨s, sv⟩ := sign_exists (sign_bound q.1)
  have small : a % signUnit e p - canonical e p < 2^p := by
    apply (Nat.add_lt_add_iff_right (k := canonical e p)).mp
    rw [Nat.sub_add_cancel q.2, canonical_sum]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨d, dv⟩ := payload_exists p _ small
  refine ⟨s, d, ?_⟩
  rw [quiet_value, sv, dv, Nat.sub_add_cancel q.2, Nat.mul_comm, Nat.mod_add_div]

def Reads (e p a b : Nat) :=
  ∃ o, Wide e p o ∧ unsigned o.left = a ∧ unsigned o.right = b

theorem reads_iff (e p a b : Nat) :
    Reads e p a b ↔ Produced (signUnit e p) (canonical e p) (canonical e p) a ∧ a = b := by
  rw [produce_canonical (canonical_lt e p)]
  constructor
  · rintro ⟨o, ⟨s, d, rfl⟩, rfl, rfl⟩
    exact ⟨quiet_range e p s d, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨s, d, dv⟩ := quiet_complete _ _ _ q
    exact ⟨_, ⟨s, d, rfl⟩, dv, dv⟩

theorem binary_reads (a b : Nat) :
    (Reads 8 22 a b ↔ Produced 0x80000000 0x7fc00000 0x7fc00000 a ∧ a = b) ∧
    (Reads 11 51 a b ↔ Produced 0x8000000000000000 0x7ff8000000000000 0x7ff8000000000000 a ∧ a = b) :=
  ⟨reads_iff 8 22 a b, reads_iff 11 51 a b⟩

end OathKernel
