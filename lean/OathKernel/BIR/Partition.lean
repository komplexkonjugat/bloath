import OathKernel.BIR.Intake

/- A bounded list of singleton ranges followed by symbolic intervals.
   Split signed words at the sign bit. Each interval must replay uniformly;
   the adapter has no success branch for an unexamined remainder. -/
namespace OathKernel.BIR
open Oath.BIR Oath.BIR.Generic
set_option backward.match.sparseCases false

def cut (k : BaseKey) := min 4096 k.input.bound
def lowRanges (k : BaseKey) : List Range := (List.range (cut k)).map (fun i => ⟨i,i⟩)
def highRanges (k : BaseKey) : List Range :=
  if k.input = .i64 then [⟨cut k,2^63-1⟩,⟨2^63,k.domain.hi⟩]
  else if cut k < k.input.bound then [⟨cut k,k.domain.hi⟩] else []

theorem partition (h : Derived r actual p) (req : Required r x) :
    ∃ d, (d ∈ lowRanges r.key ∨ d ∈ highRanges r.key) ∧ Covers d x := by
  by_cases lt : x < cut r.key
  · exact ⟨⟨x,x⟩,.inl (List.mem_map.mpr ⟨x,List.mem_range.mpr lt,rfl⟩),
      Nat.le_refl _,Nat.le_refl _⟩
  have le := Nat.le_of_not_lt lt
  by_cases signed : r.key.input = .i64
  · rw [highRanges,ite_eq_left signed]
    by_cases small : x < 2^63
    · exact ⟨_,.inr List.mem_cons_self,le,Nat.le_sub_one_of_lt small⟩
    exact ⟨_,.inr (List.mem_cons_of_mem _ List.mem_cons_self),Nat.le_of_not_lt small,(h.domain.mp req).2⟩
  refine ⟨⟨cut r.key,r.key.domain.hi⟩,.inr ?_,le,(h.domain.mp req).2⟩
  rw [highRanges,ite_eq_right signed,ite_eq_left (Nat.lt_of_le_of_lt le req)]
  exact List.mem_singleton_self _

abbrev Column := List (Option Symbol)

structure Image where
  low : Column
  high : Column
  deriving DecidableEq

def image (k : BaseKey) (s : Side) : Image :=
  ⟨(lowRanges k).map (observe k s),(highRanges k).map (observe k s)⟩

def Image.total (a : Image) := a.low.all Option.isSome && a.high.all Option.isSome

theorem image_total (h : Derived r actual p) (req : Required r x)
    (sel : Selected r.key link s) (complete : (image r.key s).total = true) :
    ∃ v, v < r.key.result.bound ∧ Runs s x v := by
  obtain ⟨d,pos,covered⟩ := partition h req
  have someValue : (observe r.key s d).isSome = true := by
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp complete
    rcases pos with a|a
    · exact List.all_eq_true.mp lo _ (List.mem_map.mpr ⟨d,a,rfl⟩)
    exact List.all_eq_true.mp hi _ (List.mem_map.mpr ⟨d,a,rfl⟩)
  obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp someValue
  exact ⟨_,observe_sound sel covered seen⟩

theorem same_column {ds : List Range}
    (same : ds.map (observe k l) = ds.map (observe k u))
    (pos : d ∈ ds) : observe k l d = observe k u d := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    simp only [List.map_cons,List.cons.injEq] at same
    rcases List.mem_cons.mp pos with rfl|mem
    · exact same.1
    exact ih same.2 mem

theorem image_agree (h : Derived r actual p) (req : Required r x)
    (complete : (image r.key p.reference).total = true)
    (same : image r.key p.reference = image r.key p.implementation) :
    ∃ v, v < r.key.result.bound ∧ Runs p.reference x v ∧ Runs p.implementation x v := by
  obtain ⟨d,pos,covered⟩ := partition h req
  have both : (observe r.key p.reference d).isSome = true ∧
      observe r.key p.reference d = observe r.key p.implementation d := by
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp complete
    rcases pos with a|a
    · exact ⟨List.all_eq_true.mp lo _ (List.mem_map.mpr ⟨d,a,rfl⟩),
        same_column (congrArg Image.low same) a⟩
    exact ⟨List.all_eq_true.mp hi _ (List.mem_map.mpr ⟨d,a,rfl⟩),
      same_column (congrArg Image.high same) a⟩
  obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp both.1
  have left := observe_sound h.left covered seen
  have right := observe_sound h.right covered (both.2.symm.trans seen)
  exact ⟨_,left.1,left.2,right.2⟩

def TotalAt (r : Review) (p : Plan) (x : Nat) :=
  ∃ v, v < r.key.result.bound ∧ Runs p.reference x v

def EqualAt (r : Review) (p : Plan) (x : Nat) :=
  ∃ v, v < r.key.result.bound ∧ Runs p.reference x v ∧ Runs p.implementation x v

theorem direct (h : EqualAt r p x) :
    Recursion.Direct.Agree p.reference.image p.implementation.image
      p.reference.layout p.implementation.layout x := by
  obtain ⟨v,_,l,u⟩ := h
  exact ⟨v,l .frozen,u .frozen⟩

def DistinctAt (r : Review) (p : Plan) (x a b : Nat) :=
  Required r x ∧ a ≠ b ∧ Runs p.reference x a ∧ Runs p.implementation x b

theorem DistinctAt.refutes (h : DistinctAt r p x a b) :
    ¬ Recursion.Direct.Agree p.reference.image p.implementation.image
      p.reference.layout p.implementation.layout x := by
  rintro ⟨v,l,u⟩
  have left := (h.2.2.1 .frozen).deterministic l
  have right := (h.2.2.2 .frozen).deterministic u
  cases left
  cases right
  exact h.2.1 rfl

end OathKernel.BIR
