import OathKernel.Hierarchy

/- Finite case distinctions inside the object language. In the metalogic
   an arbitrary finite vector of propositions has a Boolean valuation
   under double negation. No decision procedure for the propositions is
   assumed or obtained. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Bits (I : Type) := I → Bool
abbrev Word (m : Nat) := Bits (Fin m)
def Enumerates {I : Type} (l : List I) := ∀ i, i ∈ l
def Presents {I : Type} (p : I → Prop) (v : Bits I) := ∀ i, p i ↔ v i = true

variable {A I : Type} {s : A → Scope} {b : Bool} {k m : Nat}

def writeBit [DecidableEq I] (i : I) (v : Bool) (f : Bits I) : Bits I :=
  fun j => if j = i then v else f j

def patterns [DecidableEq I] : List I → List (Bits I)
  | [] => [fun _ => false]
  | i :: l => (patterns l).map (writeBit i false) ++ (patterns l).map (writeBit i true)

theorem patterns_size [DecidableEq I] (l : List I) : (patterns l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l h => simp [patterns, h, Nat.pow_succ, Nat.mul_two]

theorem patterns_all [DecidableEq I] {l : List I} (h : Enumerates l) : Enumerates (patterns l) := by
  intro v
  suffices ∀ xs : List I, ∃ f ∈ patterns xs, ∀ i ∈ xs, f i = v i by
    obtain ⟨f, mem, e⟩ := this l
    have eq : f = v := funext fun i => e i (h i)
    rwa [← eq]
  intro xs
  induction xs with
  | nil => exact ⟨_, List.mem_cons_self, fun _ h => by contradiction⟩
  | cons i xs ih =>
    obtain ⟨f,mem,e⟩ := ih
    refine ⟨writeBit i (v i) f, ?_, ?_⟩
    · rw [patterns, List.mem_append]
      cases v i
      · exact .inl (List.mem_map.mpr ⟨_,mem,rfl⟩)
      exact .inr (List.mem_map.mpr ⟨_,mem,rfl⟩)
    intro j hj
    by_cases eq : j = i
    · simp [eq, writeBit]
    rw [writeBit, ite_eq_right eq]
    exact e j ((List.mem_cons.mp hj).resolve_left eq)

theorem double_cases (p : Prop) : ¬¬(p ∨ ¬p) :=
  fun h => h (.inr (fun q => h (.inl q)))

theorem double_present [DecidableEq I] {l : List I} (h : Enumerates l) (p : I → Prop) :
    ¬¬∃ v, Presents p v := by
  suffices ∀ xs : List I, ¬¬∃ v : Bits I, ∀ i ∈ xs, p i ↔ v i = true by
    intro no
    exact this l (fun ⟨v,e⟩ => no ⟨v,fun i => e i (h i)⟩)
  intro xs
  induction xs with
  | nil => exact fun no => no ⟨fun _ => false, fun _ h => by contradiction⟩
  | cons i xs ih =>
    intro no
    apply ih
    rintro ⟨v,e⟩
    have add (a : Bool) (ok : p i ↔ a = true) : False := by
      refine no ⟨writeBit i a v, fun j mem => ?_⟩
      by_cases eq : j = i
      · rw [eq, writeBit, ite_eq_left rfl]; exact ok
      rw [writeBit, ite_eq_right eq]
      exact e j ((List.mem_cons.mp mem).resolve_left eq)
    apply double_cases (p i)
    exact fun f => f.elim (fun t => add true (by simp [t])) (fun t => add false (by simp [t]))

theorem Presents.unique {p : I → Prop} {v u : Bits I} (a : Presents p v) (d : Presents p u) :
    v = u := by
  funext i
  have f := (a i).symm.trans (d i)
  cases he : v i <;> cases hg : u i <;> simp [he,hg] at f ⊢

theorem Slice.finiteAll (l : List I) {P : I → A → Predicate}
    (u : ∀ i, Slice b k s (P i)) : Slice b k s (fun z x => ∀ i ∈ l, P i z x) := by
  induction l with
  | nil => exact Slice.top.congr (by simp)
  | cons i l ih => exact ((u i).and ih).congr (by simp)

theorem Slice.finiteAny (l : List I) {P : I → A → Predicate}
    (u : ∀ i, Slice b k s (P i)) : Slice b k s (fun z x => ∃ i ∈ l, P i z x) := by
  induction l with
  | nil => exact Slice.bot.congr (by simp)
  | cons i l ih => exact ((u i).or ih).congr (by simp)

theorem Slice.flag (c : Bool) : Slice b k s (fun _ _ => c = true) := by
  cases c
  · exact Slice.bot.congr (by simp)
  exact Slice.top.congr (by simp)

def bitsAt (P : I → A → Predicate) (z : A) (x : Tree) := fun i => P i z x

theorem Slice.presents {l : List I} (all : Enumerates l) (v : Bits I) {P : I → A → Predicate}
    (u : ∀ i, Slice b k s (P i)) :
    Slice b k s (fun z x => Presents (bitsAt P z x) v) := by
  have f : Slice b k s (fun z x => ∀ i ∈ l, P i z x ↔ v i = true) :=
    Slice.finiteAll l (P := fun i z x => P i z x ↔ v i = true)
      (fun i => (u i).iff (.flag (v i)))
  exact f.congr (fun _ _ => ⟨fun a i => a i (all i), fun a i _ => a i⟩)

def finiteTest (P : I → A → Predicate) (f : Bits I → Bool) (z : A) (x : Tree) :=
  ∃ v, Presents (bitsAt P z x) v ∧ f v = true

theorem Slice.test [DecidableEq I] {l : List I} (all : Enumerates l) (f : Bits I → Bool)
    {P : I → A → Predicate} (u : ∀ i, Slice b k s (P i)) : Slice b k s (finiteTest P f) := by
  have v := Slice.finiteAny (patterns l)
    (P := fun v z x => Presents (bitsAt P z x) v ∧ f v = true)
    (fun v => (Slice.presents all v u).and (.flag (f v)))
  exact v.congr (fun _ _ => ⟨fun ⟨v,_,h⟩ => ⟨v,h⟩,
    fun ⟨v,h⟩ => ⟨v, patterns_all all v,h⟩⟩)

theorem finite_test_exact {P : I → A → Predicate} {z : A} {x : Tree} {v : Bits I}
    (h : Presents (bitsAt P z x) v) (f : Bits I → Bool) :
    finiteTest P f z x ↔ f v = true := by
  constructor
  · rintro ⟨w,assign,e⟩
    rwa [h.unique assign]
  exact fun e => ⟨v,h,e⟩

def cube (m : Nat) : List (Word m) := patterns (List.finRange m)

theorem cube_all (m : Nat) : Enumerates (cube m) := patterns_all List.mem_finRange

theorem cube_count (m : Nat) : (cube m).length = 2^m := by
  rw [cube, patterns_size, List.length_finRange]

end OathKernel
