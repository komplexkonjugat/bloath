import OathKernel.Formation

/- Scratch consumed while comparing two indices is released immediately.
   The calls therefore add in time and take a maximum in space. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Discharge : List (Nat × DB) → Nat → Nat → Prop where
  | nil : Discharge [] 0 0
  | cons {x t a ps u b i} : ReducesIndex x t a → Discharge ps u b →
      Discharge ((i,x)::ps) (t+u) (max (i+a) b)

def SortCost (p : SlotRef) (t a : Nat) : Prop :=
  ∃ w u b, p.formation = some w ∧ Discharge w.demands u b ∧
    t = w.ticks+u ∧ a = max w.peak b

variable {p : SlotRef} {ps : List (Nat × DB)} {x : NatCall} {t a u b n : Nat}

theorem Discharge.unique (e : Discharge ps t a) (f : Discharge ps u b) : t = u ∧ a = b := by
  induction e generalizing u b with
  | nil => cases f; exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    cases f with
    | cons h' f =>
      obtain ⟨_,rfl,rfl⟩ := Micro.unique h h' rfl rfl
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩

theorem SortCost.exact (e : SortCost p u b) : SortCost p t a ↔ t = u ∧ a = b := by
  refine ⟨fun f => ?_,fun ⟨rfl,rfl⟩ => e⟩
  obtain ⟨w,_,_,ok,g,rfl,rfl⟩ := e
  obtain ⟨v,_,_,pass,h,rfl,rfl⟩ := f
  rw [ok] at pass
  cases pass
  obtain ⟨rfl,rfl⟩ := g.unique h
  exact ⟨rfl,rfl⟩

theorem explicit_cost (x : NatCall) (t a : Nat) :
    SortCost (indexClaim x false) t a ↔ t = 25 ∧ a = 0 :=
  SortCost.exact ⟨_,0,0,explicit_formation x,.nil,rfl,rfl⟩

theorem vector_cost (h : ReducesIndex (indexTerm x).view u b) :
    SortCost (indexClaim x true) t a ↔ t = 74+(u+u) ∧ a = 2+b := by
  apply SortCost.exact
  refine ⟨_,_,_,vector_formation x,.cons h (.cons h .nil),rfl,?_⟩
  change 2+b = max 2 (max (2+b) (max (2+b) 0))
  rw [Nat.max_eq_left (Nat.zero_le _),Nat.max_self,Nat.max_eq_right (Nat.le_add_right ..)]

def powerClaim (n : Nat) (hidden : Bool) := indexClaim (.power (literalCall n)) hidden

theorem power_formation (n t a : Nat) :
    SortCost (powerClaim n true) t a ↔
      t = 38 + 2*(2^n*(62+n*7)) ∧ a+9 = 2^n*(19+n*4) := by
  obtain ⟨u,b,s,_⟩ := power_spine n
  have h := s.index
  obtain ⟨time,size⟩ := (power_exact ..).mp h
  have eq := vector_cost (x := .power (literalCall n)) (t := t) (a := a)
    (show ReducesIndex (powerIndex n).raw _ _ from h.unroll [])
  rw [powerClaim,eq,← time,← size,Nat.two_mul]
  have l (k : Nat) : 38+(k+18+(k+18)) = 74+(k+k) := by
    rw [Nat.add_add_add_comm,Nat.add_comm (k+k),← Nat.add_assoc]
  rw [l]
  rw [Nat.add_comm 2 (b+2^n*7+1)]
  exact and_congr_right (fun _ => ⟨fun e => congrArg (· + 9) e,Nat.add_right_cancel⟩)

theorem literal_formation (n t a : Nat) :
    SortCost (indexClaim (literalCall n) true) t a ↔ t = 126 + n*24 ∧ a = 3 + n*7 := by
  have e := (raw_literal n (n*12+26) (n*7+1)).mpr ⟨rfl,rfl⟩
  rw [vector_cost (x := literalCall n) e, Nat.add_add_add_comm (n*12) 26,
    Nat.add_comm (n*12+n*12),← Nat.add_assoc,← Nat.left_distrib,Nat.add_comm (n*7),← Nat.add_assoc 2]

def SortFits (p : SlotRef) (prior limit : Nat) :=
  ∃ t a, SortCost p t a ∧ prior+a ≤ limit

theorem form_capacity (n prior limit : Nat) :
    SortFits (powerClaim n true) prior limit ↔
      prior+2^n*(19+n*4) ≤ limit+9 := by
  constructor
  · rintro ⟨t,a,h,le⟩
    rw [← ((power_formation ..).mp h).2,← Nat.add_assoc]
    exact Nat.add_le_add_right le _
  intro le
  obtain ⟨u,b,s,_⟩ := power_spine n
  have h := s.index
  have good : ReducesIndex (indexTerm (.power (literalCall n))).view _ _ := h.unroll []
  have form := (vector_cost good).mpr ⟨rfl,rfl⟩
  rw [← ((power_formation ..).mp form).2,← Nat.add_assoc] at le
  exact ⟨_,_,form,Nat.le_of_add_le_add_right le⟩

theorem pin_cliff (n : Nat) :
    ((∃ prior, SortFits (powerClaim n true) prior 65536) ↔ n ≤ 10) ∧
    (∀ prior, SortFits (powerClaim n false) prior 65536 ↔ prior ≤ 65536) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨prior,h⟩
    rw [form_capacity] at h
    exact (allocation_cliff n).mp ⟨prior,(fits_index ..).mpr
      (Nat.le_trans h (Nat.add_le_add_left (by decide) _))⟩
  · intro small
    refine ⟨0,(form_capacity ..).mpr ?_⟩
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _)) (by decide)
  intro prior
  constructor
  · rintro ⟨_,_,_,le⟩
    exact Nat.le_trans (Nat.le_add_right ..) le
  exact fun le => ⟨25,0,(explicit_cost ..).mpr ⟨rfl,rfl⟩,le⟩

end OathKernel
