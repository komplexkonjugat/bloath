import Std

/- Shared list indexing for the checker and wire readers. In 4.37 the
   sparse matcher in List.get?Internal uses Nat.bitwise, whose termination
   proof depends on classical choice. Ordinary list cases suffice here. -/
namespace Oath
set_option backward.match.sparseCases false

def BIR.Wire.itemAt : List α → Nat → Option α
  | [],_ => none
  | a::_,0 => some a
  | _::xs,n+1 => BIR.Wire.itemAt xs n

open BIR.Wire (itemAt)
namespace Index
variable {xs ys : List α} {i : Nat}

theorem get (h : i < xs.length) : itemAt xs i = some xs[i] := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem miss (h : xs.length ≤ i) : itemAt xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => contradiction
    | succ i => exact ih (Nat.le_of_succ_le_succ h)

theorem found (h : itemAt xs i = some a) : ∃ lt : i < xs.length, xs[i] = a := by
  have lt := Nat.lt_of_not_ge (fun ge => by rw [miss ge] at h; contradiction)
  exact ⟨lt,Option.some.inj ((get lt).symm.trans h)⟩

theorem left (h : i < xs.length) : itemAt (xs ++ ys) i = itemAt xs i := by
  have lt : i < (xs ++ ys).length := by rw [List.length_append]; exact Nat.lt_add_right _ h
  rw [get lt,get h,List.getElem_append_left h]

theorem right (h : xs.length ≤ i) : itemAt (xs ++ ys) i = itemAt ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

theorem last (xs : List α) (a : α) : itemAt (xs ++ [a]) xs.length = some a := by
  rw [right (Nat.le_refl _),Nat.sub_self]; rfl

theorem take_left (h : i ≤ xs.length) : (xs ++ ys).take i = xs.take i := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg (x :: ·) (ih (Nat.le_of_succ_le_succ h))

theorem take_next (xs : List α) (i : Nat) :
    xs.take (i+1) = xs.take i ++ (itemAt xs i).toList := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (x :: ·) (ih xs)

theorem map (f : α → β) (xs : List α) (i : Nat) :
    itemAt (xs.map f) i = (itemAt xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem array (a : Array α) (i : Nat) : itemAt a.toList i = a[i]? := by
  by_cases h : i < a.size
  · rw [get (show i < a.toList.length from h),Array.getElem?_eq_getElem h]; rfl
  · rw [miss (show a.toList.length ≤ i from Nat.le_of_not_lt h),Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem array_map (f : α → β) (a : Array α) (i : Nat) :
    (a.map f)[i]? = (a[i]?).map f := by
  rw [← array,Array.toList_map,map,array]

theorem push_map (f : α → β) (a : Array α) (x : α) :
    (a.push x).map f = (a.map f).push (f x) := by
  apply Array.toList_inj.mp
  rw [Array.toList_map,Array.toList_push,Array.toList_push,Array.toList_map,List.map_append]; rfl

theorem back_map (f : α → β) (a : Array α) :
    (a.map f).back? = a.back?.map f := by
  rw [Array.back?,Array.size_map,array_map]; rfl

theorem reverse (h : i < xs.length) :
    itemAt xs.reverse (xs.length - 1 - i) = itemAt xs i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.reverse_cons,List.length_cons,Nat.add_sub_cancel]
    cases i with
    | zero => rw [Nat.sub_zero,← List.length_reverse (as := xs),last]; rfl
    | succ i =>
      have lt := Nat.lt_of_succ_lt_succ h
      rw [left (by rw [List.length_reverse]; exact Nat.sub_lt (Nat.zero_lt_of_lt lt) (Nat.succ_pos _)),
        Nat.add_comm i 1,← Nat.sub_sub,Nat.one_add]
      exact ih lt

end Index
end Oath
