import Oath.Wasm.Float.Cast

/- Scalarize to fresh locals. One evaluation per produced lane, even
   when a later read duplicates the vector. Comparisons store 0 or 1. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Produced Paired Simd)
open Linear (Seq)
open Heap (Atom Known)
set_option backward.match.sparseCases false

def scatter (fmt : Option FP) (n : Nat) : List Seq → Seq
  | [] => []
  | s::ss => commit s n fmt ++ scatter fmt (n+1) ss

def place (ls : Locals) (n : Nat) : List Nat → Locals
  | [] => ls
  | a::as => place (put ls n (raw a)) (n+1) as

def indices (n : Nat) : Nat → List Atom
  | 0 => []
  | k+1 => .localAt n :: indices (n+1) k

def slots (c : Site) (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (c.ty n = some .i64) && slots c (n+1) k

abbrev Holds (c : Site) (ls : Locals) (n w : Nat) :=
  fun x a => Known c ls n x a ∧ a < 2^w

abbrev Data (c : Site) (ls : Locals) (n w : Nat) := Paired (Holds c ls n w)

def Kept (c : Site) (ls : Locals) (n : Nat) (ls' : Locals) (m : Nat) :=
  ∀ {x a}, Known c ls n x a → Known c ls' m x a

variable {c : Site} {ls ls' : Locals} {m n w k a b : Nat} {f : FP} {x : Atom}
  {xs ys ms : List Atom} {as bs zs : List Nat} {s : Seq} {ss : List Seq}
  {r : Nat → Nat → Prop} {fmt : Option FP}

theorem keep_place (ls : Locals) (n : Nat) (zs : List Nat) :
    Kept c ls n (place ls n zs) (n+zs.length) := by
  intro x a h
  induction zs generalizing ls n with
  | nil => exact h
  | cons z zs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih _ _ (h.bump z)

theorem keep_data (h : Data c ls n w xs as) (keep : Kept c ls n ls' m) :
    Data c ls' m w xs as := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨keep head.1,head.2⟩ ih

theorem data_small (h : Data c ls n w xs as) : ∀ a ∈ as, a < 2^w := by
  induction h with
  | nil => intro _ h; contradiction
  | cons head _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact head.2
    · exact ih a tail

theorem placed (types : slots c n zs.length) (cap : w ≤ 64)
    (small : ∀ a ∈ zs, a < 2^w) :
    Data c (place ls n zs) (n+zs.length) w (indices n zs.length) zs := by
  induction zs generalizing ls n with
  | nil => exact .nil
  | cons z zs ih =>
    obtain ⟨ty,rest⟩ := Bool.and_eq_true_iff.mp types
    have h := small z (.head _)
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact .cons ⟨keep_place _ _ zs (Heap.fresh (of_decide_eq_true ty)
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) cap))),h⟩
      (ih rest (fun a mem => small a (.tail _ mem)))

def Ready (c : Site) (ls : Locals) (n : Nat) (fmt : Option FP)
    (r : Nat → Nat → Prop) (s : Seq) (a : Nat) :=
  ∀ {ls' m}, Kept c ls n ls' m → Outputs c ls' s fmt (r a)

theorem Ready.later (h : Ready c ls n fmt r s a) (keep : Kept c ls n ls' m) :
    Ready c ls' m fmt r s a :=
  fun next => h (fun ok => next (keep ok))

theorem batch (h : Paired (Ready c ls n fmt r) ss as) (types : slots c n ss.length) :
    Runs c ls [] (scatter fmt n ss) (Paired r as) (place ls n) (fun _ => []) := by
  induction ss generalizing as ls n with
  | nil =>
    cases h
    exact (Exact.nil (c := c) (ls := ls) (xs := [])).map
      (fun _ _ => ⟨[],.nil,rfl,rfl⟩) (fun _ h => by cases h; exact ⟨(),trivial,rfl,rfl⟩)
  | cons s ss ih =>
    cases h
    rename_i a as head tail
    obtain ⟨ty,rest⟩ := Bool.and_eq_true_iff.mp types
    have run := (head (ls' := ls) (m := n) (fun h => h)).store (of_decide_eq_true ty)
    let rel := fun z zs => ∃ more, Paired r as more ∧ zs = z::more
    refine run.bind (r := rel) ?_ ?_
    · intro z _
      have later : Paired (Ready c (put ls n (raw z)) (n+1) fmt r) ss as := by
        clear ih rest types rel
        induction tail with
        | nil => exact .nil
        | cons first _ next => exact .cons (first.later (fun h => h.bump z)) next
      exact (ih later rest).map (fun more ok => ⟨z::more,⟨more,ok,rfl⟩,rfl,rfl⟩)
        (fun _ ⟨more,ok,eq⟩ => ⟨more,ok,by rw [eq]; rfl,rfl⟩)
    · intro zs
      constructor
      · intro p
        cases p with
        | cons first next => exact ⟨_,first,_,next,rfl⟩
      · rintro ⟨_,first,_,next,rfl⟩; exact .cons first next

def laneResult (f : FP) (k : Nat) : Nat → Nat → Prop :=
  if 21 ≤ k then Eq else Produced f

def laneFormat (f : FP) (k : Nat) : Option FP := if 21 ≤ k then none else some f

theorem binary_lanes (left : Data c ls n f.width xs as) (right : Data c ls n f.width ys bs)
    (tag : (16 ≤ k ∧ k ≤ 19) ∨ (21 ≤ k ∧ k ≤ 26)) :
    Paired (Ready c ls n (laneFormat f k) (laneResult f k)) (xs.zipWith (binary f k) ys)
      (as.zipWith (f.binary k) bs) := by
  induction left generalizing ys bs with
  | nil => exact .nil
  | cons l _ ih =>
    cases right with
    | nil => exact .nil
    | cons h t =>
      refine .cons ?_ (ih t)
      intro ls' m keep
      rcases tag with ar|cmp
      · have lo := Nat.not_le_of_lt (Nat.lt_of_le_of_lt ar.2 (by decide : 19 < 21))
        rw [laneResult,laneFormat,ite_eq_right lo,ite_eq_right lo]
        exact arithmetic (keep l.1) (keep h.1) l.2 h.2 ar
      · rw [laneResult,laneFormat,ite_eq_left cmp.1,ite_eq_left cmp.1]
        exact exact_word (compare (keep l.1) (keep h.1) l.2 h.2 cmp)

def selects (ms xs ys : List Atom) := ms.zipWith (fun m p => select m p.1 p.2) (xs.zip ys)

theorem select_lanes (mask : Data c ls n 1 ms zs) (left : Data c ls n w xs as)
    (right : Data c ls n w ys bs) :
    Paired (Ready c ls n none Eq) (selects ms xs ys) (Simd.select zs as bs) := by
  induction mask generalizing xs as ys bs with
  | nil => exact .nil
  | cons bit _ ih =>
    cases left with
    | nil => exact .nil
    | cons a l =>
      cases right with
      | nil => exact .nil
      | cons b r =>
        refine .cons ?_ (ih l r)
        intro ls' m keep
        exact exact_word (select_bits (keep bit.1) (keep a.1) (keep b.1) bit.2)

theorem paired_eq : Paired Eq as bs ↔ as = bs := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => rw [h,ih]
  · rintro rfl
    induction as with
    | nil => exact .nil
    | cons _ _ ih => exact .cons rfl ih

end Oath.Wasm.Structural.Float
