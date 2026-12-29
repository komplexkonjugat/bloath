import Oath.Wasm.Float.Lanes

/- Keep the accumulator on the operand stack. Intermediate arithmetic
   choices can change a payload, but cannot undo a NaN. Conversely, use
   the canonical intermediate values to realize any permitted final word. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Produced Quiet Paired Simd)
open Linear (Seq)
open Heap (Atom Known)
set_option backward.match.sparseCases false

def additions (f : FP) : List Atom → Seq
  | [] => []
  | x::xs => (read f x [floatType f] ++ arith f 16) ++ additions f xs

def reduce (f : FP) (x : Atom) (xs : List Atom) :=
  read f x ++ additions f xs ++ pack f

def Sum (f : FP) (a : Nat) (as : List Nat) (z : Nat) :=
  let r := as.foldl (f.binary 16) a
  r = z ∨ (2 ≤ (a::as).length ∧ r = f.nan ∧ Quiet f z)

variable {c : Site} {ls : Locals} {a b n z : Nat} {f : FP} {x : Atom}
  {xs : List Atom} {as : List Nat}

theorem sum_cons : Sum f a (b::as) z ↔ ∃ y, Produced f (f.binary 16 a b) y ∧ Sum f y as z := by
  cases as with
  | nil =>
    constructor
    · rintro (eq|⟨_,q⟩)
      · exact ⟨_,.inl eq,.inl rfl⟩
      · exact ⟨_,.inr q,.inl rfl⟩
    · rintro ⟨y,h,eq|⟨bad,_⟩⟩
      · change y = z at eq; subst y
        exact h.imp_right (fun q => ⟨Nat.le_refl _,q⟩)
      · contradiction
  | cons d ds =>
    have many : 2 ≤ (a::b::d::ds).length := Nat.le_add_left 2 (ds.length+1)
    have next (y) : 2 ≤ (y::d::ds).length := Nat.le_add_left 2 ds.length
    constructor
    · exact fun h => ⟨_,.inl rfl,h.imp_right (fun q => ⟨next _,q.2⟩)⟩
    · rintro ⟨y,rfl|⟨eq,q⟩,h⟩
      · exact h.imp_right (fun q => ⟨many,q.2⟩)
      · have nan : f.infinity < f.nan := by cases f <;> decide
        have first : (d::ds).foldl (f.binary 16) (f.binary 16 a b) = f.nan := by
          rw [eq]
          exact BIR.Generic.Safety.nan_fold f ⟨_,.head _,by cases f <;> decide⟩
        have later : (d::ds).foldl (f.binary 16) y = f.nan :=
          BIR.Generic.Safety.nan_fold f ⟨_,.head _,Nat.lt_of_lt_of_le nan q.2⟩
        simp only [Sum,List.foldl_cons] at h ⊢
        rw [List.foldl_cons] at first later
        rw [first]
        rw [later] at h
        exact h.imp_right (fun q => ⟨many,q.2⟩)

theorem fold_run (small : a < 2^f.width) (h : Data c ls n f.width xs as) :
    Runs c ls [bits f a] (additions f xs) (Sum f a as) (fun _ => ls) (fun z => [bits f z]) := by
  induction h generalizing a with
  | nil =>
    refine (Exact.nil (c := c) (ls := ls) (xs := [bits f a])).map
      (fun _ _ => ⟨a,.inl rfl,rfl,rfl⟩) ?_
    rintro z (eq|⟨bad,_⟩)
    · change a = z at eq; subst z; exact ⟨(),trivial,rfl,rfl⟩
    · contradiction
  | cons head _ ih =>
    exact ((read_float head.1 head.2).pre (calculate small head.2 (by decide : 16 ≤ 16 ∧ 16 ≤ 19))).bind
      (fun _ h => ih (chosen (f.binary_lt ..) h)) (fun _ => sum_cons)

theorem reduction (head : Holds c ls n f.width x a) (tail : Data c ls n f.width xs as) :
    Yields c ls (reduce f x xs) (Sum f a as) := by
  refine ((read_float head.1 head.2).pre (fold_run head.2 tail)).post ?_
  intro z h
  apply Exact.pack
  exact chosen (Simd.reduce_order f head.2 as).2 (h.imp_right And.right)

end Oath.Wasm.Structural.Float
