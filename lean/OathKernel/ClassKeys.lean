import OathKernel.Unsigned

/- The finite jobs compare continuations after normalization. The key
   lemmas below apply to the entire admitted domain, including the zero
   class and the last representable word. -/
namespace OathKernel.Normalized
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

def width : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,x => if x = 0 then 0 else width fuel (x/2) + 1

theorem crossing {fuel x : Nat} (fits : x < 2^fuel) :
    width fuel x ≤ fuel ∧ ∀ i, 2^i ≤ x ↔ i < width fuel x := by
  induction fuel generalizing x with
  | zero =>
    have off := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fits)
    rw [off,width]
    exact ⟨.refl,fun _ => ⟨fun h => (Nat.not_le_of_lt (Nat.pow_pos (by decide)) h).elim,
      fun h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ n ih =>
    rw [width]
    split
    next zero =>
      rw [zero]
      exact ⟨Nat.zero_le _,fun _ => ⟨fun h => (Nat.not_le_of_lt (Nat.pow_pos (by decide)) h).elim,
        fun h => (Nat.not_lt_zero _ h).elim⟩⟩
    next pos =>
      rw [Nat.pow_succ] at fits
      obtain ⟨cap,cut⟩ := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr fits)
      refine ⟨Nat.succ_le_succ cap,fun i => ?_⟩
      cases i with
      | zero => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => Nat.pos_of_ne_zero pos⟩
      | succ i =>
        rw [Nat.pow_succ,← Nat.le_div_iff_mul_le (by decide : 0 < 2),cut,Nat.succ_lt_succ_iff]

-- One output lane of the successive shift/OR stages at distances
-- 1, 2, 4, 8, 16, 32. The two subwindows meet at exactly 2^s.
def spread : Nat → Nat → Bool
  | 0,x => digit x 0
  | s+1,x => spread s x || spread s (x / 2^(2^s))

theorem empty_window (s x : Nat) : spread s x = false ↔ 2^(2^s) ∣ x := by
  induction s generalizing x with
  | zero =>
    rw [Nat.dvd_iff_mod_eq_zero,spread]
    change digit x 0 = false ↔ x%2 = 0
    rw [← Structured.low_bit]
    cases digit x 0 <;> decide
  | succ s ih =>
    rw [spread,Bool.or_eq_false_iff,ih,ih,Nat.pow_succ 2 s,Nat.mul_two,Nat.pow_add]
    let b := 2^(2^s)
    have pos : 0 < b := Nat.pow_pos (by decide)
    constructor
    · rintro ⟨d,k,eq⟩
      exact ⟨k,by rw [Nat.mul_assoc,← eq,Nat.mul_div_cancel' d]⟩
    · intro d
      have base : b ∣ x := Nat.dvd_trans (Nat.dvd_mul_right b b) d
      exact ⟨base,Nat.dvd_of_mul_dvd_mul_left pos (by rw [Nat.mul_div_cancel' base]; exact d)⟩

def filled (x : Nat) := bits 64 (fun i => spread 6 (x / 2^i))

def stages (x : Nat) : Nat → Nat
  | 0 => x
  | s+1 =>
    let a := stages x s
    Structured.bor 64 a (a / 2^(2^s))

theorem stage_digit {x : Nat} (fit : x < 2^64) (s i : Nat) :
    digit (stages x s) i = spread s (x / 2^i) := by
  have fits (k : Nat) : stages x k < 2^64 := by
    cases k
    · exact fit
    exact bits_lt ..
  induction s generalizing i with
  | zero => rw [stages,spread,digit,digit,Nat.pow_zero,Nat.div_one]
  | succ s ih =>
    by_cases inside : i < 64
    · rw [stages,spread]
      dsimp only
      rw [Structured.bor,digit_bits _ _ _ inside,ih,Nat.div_div_eq_div_mul,← Nat.pow_add,← ih (i+2^s)]
      rw [digit,digit,Nat.div_div_eq_div_mul,Nat.pow_add,Nat.mul_comm (2^(2^s))]
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
    rw [digit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (fits _) big),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le fit big)]
    exact ((empty_window _ _).mpr (Nat.dvd_zero _)).symm

theorem stage_fill {x : Nat} (fit : x < 2^64) : stages x 6 = filled x := by
  have top : stages x 6 < 2^64 := bits_lt ..
  apply small_digits top (bits_lt ..)
  intro i lt
  rw [digit_bits _ _ _ lt,stage_digit fit]

theorem low_ones {n w : Nat} (cap : n ≤ w) :
    bits w (fun i => decide (i < n)) + 1 = 2^n := by
  induction w generalizing n with
  | zero => rw [Nat.eq_zero_of_le_zero cap]; rfl
  | succ w ih =>
    cases n with
    | zero =>
      have off : (fun i : Nat => decide (i+1 < 0)) = (fun i => decide (i < 0)) :=
        funext fun _ => rfl
      rw [bits,off]
      have z := Nat.succ.inj (ih (Nat.zero_le w))
      rw [z]; rfl
    | succ n =>
      have next : (fun i : Nat => decide (i+1 < n+1)) = (fun i => decide (i < n)) :=
        funext fun _ => by simp only [Nat.succ_lt_succ_iff]
      rw [bits,next,Nat.pow_succ,Nat.mul_comm (2^n),← ih (Nat.le_of_succ_le_succ cap),Nat.mul_succ]
      rw [Nat.add_comm (Bool.toNat _),Nat.add_assoc]
      rfl

theorem fill {x : Nat} (fit : x < 2^64) : filled x = 2^(width 64 x)-1 := by
  obtain ⟨cap,cut⟩ := crossing fit
  have eq (i : Nat) : spread 6 (x / 2^i) = decide (i < width 64 x) := by
    have small : x / 2^i < 2^(2^6) := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
        (Nat.div_mul_le_self x (2^i))) fit
    have zero : spread 6 (x / 2^i) = false ↔ x / 2^i = 0 := by
      rw [empty_window,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt small]
    by_cases h : i < width 64 x
    · have lo : 1 ≤ x / 2^i := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
        (by rw [Nat.one_mul]; exact (cut i).mpr h)
      rw [decide_eq_true h]
      rw [← Bool.not_eq_false]
      exact fun off => Nat.ne_of_gt lo (zero.mp off)
    rw [decide_eq_false h]
    exact zero.mpr (Nat.div_eq_of_lt (Nat.lt_of_not_ge (fun ge => h ((cut i).mp ge))))
  rw [filled,funext eq,← low_ones cap,Nat.add_sub_cancel]

def loop (again : Nat → Bool) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i => if again i then loop again n (i+1) else i

theorem stop {again : Nat → Bool} {last start fuel : Nat}
    (test : ∀ i, again i = true ↔ i < last) (lower : start ≤ last) (upper : last ≤ start+fuel) :
    loop again fuel start = last := by
  induction fuel generalizing start with
  | zero => exact Nat.le_antisymm lower upper
  | succ fuel ih =>
    rw [loop]
    split
    next yes => exact ih ((test start).mp yes) (by rw [Nat.succ_add]; exact upper)
    next no => exact Nat.le_antisymm lower (Nat.le_of_not_gt fun lt => no ((test start).mpr lt))

def varint (x : Nat) := 1 + loop (fun i => decide (128 ≤ x / 2^(7*i))) 9 0
def groups (k : Nat) := 1 + loop (fun i => decide (7*i+7 < k)) 9 0

theorem stride {x : Nat} (fit : x < 2^64) : varint x = groups (width 64 x) := by
  have test (i : Nat) : decide (128 ≤ x / 2^(7*i)) = decide (7*i+7 < width 64 x) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
      Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),← (crossing fit).2,Nat.pow_add,Nat.mul_comm 128]
  rw [varint,groups,funext test]

def limit := 3*2^60
def need (n : Nat) := n + (n-1)/3
def slots (n : Nat) := 2^(loop (fun i => decide (3*2^i < 4*n)) 56 6)
def slotKey (n : Nat) := if n ≤ 48 then 0 else width 64 (need n)-6

theorem threshold {n : Nat} (pos : 0 < n) (i : Nat) :
    3*2^i < 4*n ↔ 2^i ≤ need n := by
  have formula : need n = (4*n-1)/3 := by
    rw [show 4*n = 3*n + n from Nat.succ_mul 3 n,Nat.add_sub_assoc pos,
        Nat.add_comm (3*n),Nat.add_mul_div_left _ _ (by decide : 0 < 3),Nat.add_comm,need]
  rw [formula,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm (2^i)]
  exact ⟨fun h => Nat.le_sub_of_add_le h,fun h => Nat.add_le_of_le_sub
    (Nat.mul_pos (by decide) pos) h⟩

theorem slot_class {n : Nat} (cap : n ≤ limit) :
    slotKey n < 57 ∧ slots n = 2^(6+slotKey n) ∧
      (48 < n → need n < 2^62 ∧ slotKey n ≠ 0 ∧ width 64 (need n) = 6+slotKey n) := by
  by_cases small : n ≤ 48
  · have off : ¬3*2^6 < 4*n := Nat.not_lt_of_ge (Nat.mul_le_mul_left 4 small)
    rw [slotKey,ite_eq_left small,slots,loop,decide_eq_false off,ite_eq_right (by decide : ¬false = true)]
    exact ⟨by decide,rfl,fun h => (Nat.not_lt_of_ge small h).elim⟩
  have lower := Nat.lt_of_not_ge small
  have cut := threshold (Nat.lt_trans (by decide : 0 < 48) lower)
  have hi : need n < 2^62 := Nat.lt_of_not_ge fun ge =>
    Nat.not_lt_of_ge (show 4*n ≤ 3*2^62 from Nat.mul_le_mul_left 4 cap) ((cut 62).mpr ge)
  have cross := (crossing (Nat.lt_trans hi (by decide : 2^62 < 2^64))).2
  have test (i : Nat) : decide (3*2^i < 4*n) = true ↔ i < width 64 (need n) :=
    decide_eq_true_iff.trans ((cut i).trans (cross i))
  have low : 6 < width 64 (need n) := (test 6).mp (decide_eq_true
    (Nat.lt_of_lt_of_le (by decide : 3*2^6 < 4*49) (Nat.mul_le_mul_left 4 lower)))
  have top : width 64 (need n) ≤ 62 := Nat.le_of_not_gt fun gt => Nat.not_le_of_lt hi ((cross 62).mpr gt)
  have eq : 6+slotKey n = width 64 (need n) := by
    rw [slotKey,ite_eq_right small,Nat.add_sub_of_le (Nat.le_of_lt low)]
  have bounds : 6+slotKey n ≤ 6+56 := eq.symm ▸ top
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_add_le_add_left bounds),?_,fun _ => ⟨hi,?_,eq.symm⟩⟩
  · rw [slots,stop (fuel:=56) test (Nat.le_of_lt low) top,eq]
  intro z
  rw [← eq,z] at low
  exact Nat.lt_irrefl _ low

end OathKernel.Normalized
