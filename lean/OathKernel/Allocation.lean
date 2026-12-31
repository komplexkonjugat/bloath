import OathKernel.Conversion

/- A single comparison of a computed vector length with zero. The
   allocation bound is independent of every proof body already loaded. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000

variable {n m k a b c x y : Nat}

theorem literal_spine (n : Nat) : Spine (literalCall n) n (n*2+1) 0 := by
  induction n with
  | zero => exact .zero .zero
  | succ n ih =>
    rw [literalCall,Nat.succ_mul,Nat.add_comm (n*2),Nat.add_assoc]
    exact .succ .succ ih

theorem literal_exact (n t a : Nat) :
    Weak (.drain (.alias (literalCall n))) none t a ↔ t = n*12+26 ∧ a = n*7+1 := by
  have e := (literal_spine n).index
  have l : n*2+1+1+n*10+6+18 = n*12+26 := by
    rw [show 12 = 2+10 from rfl,Nat.mul_add,Nat.add_comm (n*2+1+1),Nat.add_comm (n*2) (n*10)]
    simp only [Nat.add_assoc]
  rw [l,Nat.zero_add] at e
  exact ⟨fun h => (h.unique e).2,fun ⟨u,v⟩ => u.symm ▸ v.symm ▸ e⟩

theorem double_charge (eq : x+c = 2^n*(a+n*b)) :
    x+x+2^n*(b+b)+c+c = 2^(n+1)*(a+(n+1)*b) := by
  rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.succ_mul,
    ← Nat.add_assoc a,Nat.mul_add _ (a+_),← eq,Nat.mul_add _ b b]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem power_spine (n : Nat) :
    ∃ t a, Spine (.power (literalCall n)) (2^n) t a ∧
      t+43 = 2^n*(52+n*7) ∧ a+12 = 2^n*(12+n*4) := by
  induction n with
  | zero => exact ⟨9,0,.succ (.powerZ .zero) (.zero .zero),rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,a,s,u,v⟩ := ih
    have cost := (s.plus s).before (y := .power (literalCall (n+1))) (u := 16) (b := 9) (by
      intro h r l w
      have p := Weak.powerS (x := .succ (literalCall n)) .succ w
      rw [Nat.zero_add,Nat.add_comm 2, Nat.add_assoc r] at p
      exact p)
    rw [← Nat.mul_two (2^n),← Nat.pow_succ] at cost
    exact ⟨_,_,cost,double_charge u,double_charge v⟩

def powerIndex (n : Nat) := NatCall.drain (.alias (.power (literalCall n)))

theorem power_exact (n t a : Nat) : Weak (powerIndex n) none t a ↔
    t+18 = 2^n*(62+n*7) ∧ a+11 = 2^n*(19+n*4) := by
  obtain ⟨u,b,s,et,ea⟩ := power_spine n
  have t' : u+1+2^n*10+6+18+18 = 2^n*(62+n*7) := by
    rw [show 62 = 52+10 from rfl,Nat.add_right_comm 52,Nat.mul_add _ (52+_),← et]
    rw [Nat.add_right_comm u 1]
    simp only [Nat.add_assoc]
    rw [Nat.add_comm (2^n*10)]
  have a' : b+2^n*7+1+11 = 2^n*(19+n*4) := by
    rw [show 19 = 12+7 from rfl,Nat.add_right_comm 12,Nat.mul_add _ (12+_),← ea]
    rw [Nat.add_assoc,Nat.add_right_comm b]
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := (h.unique s.index).2
    exact ⟨t',a'⟩
  rintro ⟨ft,fa⟩
  rw [Nat.add_right_cancel (ft.trans t'.symm),Nat.add_right_cancel (fa.trans a'.symm)]
  exact s.index

def FitsIndex (n prior limit : Nat) :=
  ∃ t a, Weak (powerIndex n) none t a ∧ prior+a ≤ limit

theorem fits_index (n prior limit : Nat) :
    FitsIndex n prior limit ↔ prior+2^n*(19+n*4) ≤ limit+11 := by
  constructor
  · rintro ⟨t,a,w,room⟩
    rw [← ((power_exact ..).mp w).2,← Nat.add_assoc]
    exact Nat.add_le_add_right room _
  intro room
  obtain ⟨_,_,s,_⟩ := power_spine n
  have e := ((power_exact ..).mp s.index).2
  rw [← e,← Nat.add_assoc] at room
  exact ⟨_,_,s.index,Nat.le_of_add_le_add_right room⟩

theorem allocation_cliff (n : Nat) :
    (∃ prior, FitsIndex n prior 65536) ↔ n ≤ 10 := by
  constructor
  · rintro ⟨prior,h⟩
    rw [fits_index] at h
    apply Nat.le_of_not_gt
    intro big
    have lo : 2^11 * (19+11*4) ≤ 65536+11 :=
      Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) big)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ big) _)) (Nat.le_trans (Nat.le_add_left ..) h)
    exact (by decide : ¬2^11*(19+11*4) ≤ 65536+11) lo
  intro small
  refine ⟨0,(fits_index ..).mpr ?_⟩
  rw [Nat.zero_add]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)) (by decide)

end OathKernel
