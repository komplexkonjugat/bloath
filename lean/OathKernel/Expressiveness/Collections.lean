import OathKernel.Expressiveness.Witness

/- A sequence uses the right spine. Each left child is one whole element,
   even when it is nil. Indices use unary spines. Lookup and update return
   none outside the bounds, so a stored nil remains distinguishable. -/
namespace OathKernel.Expressiveness.Collections

open Wire
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def encode : List Tree → Tree
  | [] => .nil
  | x :: xs => .fork x (encode xs)

def elements : Tree → List Tree
  | .nil => []
  | .fork x xs => x :: elements xs

theorem elements_encode (xs : List Tree) : elements (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem encode_elements (xs : Tree) : encode (elements xs) = xs := by
  induction xs with
  | nil => rfl
  | fork x xs _ ih => exact congrArg (Tree.fork x) ih

def join (xs ys : Tree) := Tree.fold ys (fun t => .fork t.left.left t.right.right) xs

theorem elements_join (xs ys : Tree) : elements (join xs ys) = elements xs ++ elements ys := by
  induction xs with
  | nil => rfl
  | fork x xs _ ih => exact congrArg (List.cons x) ih

def unary : Nat → Tree
  | 0 => .nil
  | n+1 => .fork .nil (unary n)

def length (xs : Tree) := (elements xs).length
def sizeOfSpine := Tree.fold .nil (fun t => .fork .nil t.right.right)
def Indexed (n xs : Tree) := n = sizeOfSpine xs

theorem length_unary (n : Nat) : length (unary n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem size_exact (xs : Tree) : sizeOfSpine xs = unary (length xs) := by
  induction xs with
  | nil => rfl
  | fork x xs _ ih => exact congrArg (Tree.fork .nil) ih

theorem indexed_iff {n : Nat} {xs : Tree} : Indexed (unary n) xs ↔ n = length xs := by
  rw [Indexed, size_exact]
  exact ⟨fun h => by simpa only [length_unary] using congrArg length h, congrArg unary⟩

theorem join_indexed {n m : Nat} {xs ys : Tree}
    (a : Indexed (unary n) xs) (b : Indexed (unary m) ys) :
    Indexed (unary (n+m)) (join xs ys) := by
  rw [indexed_iff, indexed_iff.mp a, indexed_iff.mp b]
  simp only [length, elements_join, List.length_append]

def drop (i : Nat) (xs : Tree) := encode ((elements xs).drop i)
def take (n : Nat) (xs : Tree) := encode ((elements xs).take n)
def slice (xs : Tree) (lo hi : Nat) := drop lo (take hi xs)

theorem drop_zero (xs : Tree) : drop 0 xs = xs := encode_elements xs

theorem drop_prefix (xs ys : Tree) : drop (length xs) (join xs ys) = ys := by
  rw [drop, length, elements_join, List.drop_left, encode_elements]

theorem drop_next (i : Nat) (xs : Tree) : drop (i+1) xs = (drop i xs).right := by
  induction i generalizing xs with
  | zero =>
    rw [drop_zero]
    cases xs with
    | nil => rfl
    | fork _ rest => exact drop_zero rest
  | succ i ih =>
    cases xs with
    | nil => rfl
    | fork _ rest => exact ih rest

def dropTree (index xs : Tree) := Tree.fold xs (fun t => t.right.right.right) index

theorem dropTree_exact (index xs : Tree) : dropTree index xs = drop (length index) xs := by
  induction index with
  | nil => exact (drop_zero xs).symm
  | fork _ rest _ ih =>
    exact (congrArg Tree.right ih).trans (drop_next (length rest) xs).symm

def nth (xs : Tree) (i : Nat) : Option Tree :=
  match drop i xs with
  | .nil => none
  | .fork x _ => some x

def At (xs : Tree) (i : Nat) (x : Tree) := ∃ rest, drop i xs = .fork x rest

theorem nth_iff {xs x : Tree} {i : Nat} : nth xs i = some x ↔ At xs i x := by
  unfold nth At
  cases drop i xs <;> simp

theorem nth_zero (x xs : Tree) : nth (.fork x xs) 0 = some x := by
  rw [nth, drop_zero]

theorem nth_succ (x xs : Tree) (i : Nat) : nth (.fork x xs) (i+1) = nth xs i := rfl

theorem bounds (xs : Tree) (i : Nat) : (∃ x, At xs i x) ↔ i < length xs := by
  induction xs generalizing i with
  | nil => cases i <;> simp [At, drop, elements, encode, length]
  | fork x xs _ ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => ⟨x, xs, drop_zero _⟩⟩
    | succ i => exact (ih i).trans Nat.succ_lt_succ_iff.symm

theorem nth_ext {xs ys : Tree} (h : ∀ i, nth xs i = nth ys i) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | fork y ys => have e := (h 0).trans (nth_zero y ys); contradiction
  | fork x xs _ ih =>
    cases ys with
    | nil => have e := (nth_zero x xs).symm.trans (h 0); contradiction
    | fork y ys =>
      have hd := Option.some.inj ((nth_zero x xs).symm.trans ((h 0).trans (nth_zero y ys)))
      exact congr (congrArg Tree.fork hd) (ih fun i => h (i+1))

-- A write at a selected nonempty suffix changes its first projection
-- and preserves the entire tail. Both equations are checked for every
-- old element, tail and replacement, with no shape restriction on data.
def writeHead (suffix value : Tree) := Tree.fork value suffix.right

def witness : Witness :=
  close [
    variableAt 0, variableAt 1, variableAt 2, pair 2 3, rhs 5, pair 4 6, -- 2..7
    lhs 7, rhs 7, equal 8 4, equal 9 3, both 10 11, -- 8..12
    allOf 12 2, allOf 13 1, allOf 14 0] 15 [
    equal 9 6, equal 6 3, -- 16, 17
    {op := 38, a := 1, b := 10}, {op := 38, a := 1, b := 16}, {op := 38, a := 1, b := 17},
    {op := 68, a := 1, b := 11, c := 1, d := 2}, {op := 65, a := 1, b := 12, d := 3},
    generalize 13 4 2, generalize 14 5 1, generalize 15 6 0] 7

theorem replay : witness.Replays := by decide +kernel

theorem write_head (x xs v : Tree) :
    (writeHead (.fork x xs) v).left = v ∧ (writeHead (.fork x xs) v).right = xs :=
  Witness.sound replay (fun _ _ => False) (plain fun _ => .nil) True.intro x xs v

def update : Tree → Nat → Tree → Option Tree
  | .nil, _, _ => none
  | .fork x xs, 0, v => some (writeHead (.fork x xs) v)
  | .fork x xs, i+1, v => (update xs i v).map (.fork x)

theorem update_bounds (xs v : Tree) (i : Nat) :
    (∃ ys, update xs i v = some ys) ↔ i < length xs := by
  induction xs generalizing i with
  | nil => simp [update, length, elements]
  | fork x xs _ ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => ⟨_, rfl⟩⟩
    | succ i =>
      refine Iff.trans ?_ ((ih i).trans Nat.succ_lt_succ_iff.symm)
      rw [update]
      cases update xs i v <;> simp

theorem update_spec {xs ys v : Tree} {i : Nat} (ok : update xs i v = some ys) :
    length ys = length xs ∧ ∀ j, nth ys j = if i = j then some v else nth xs j := by
  induction xs generalizing i ys with
  | nil => contradiction
  | fork x xs _ ih =>
    cases i with
    | zero =>
      cases ok
      obtain ⟨hd, tl⟩ := write_head x xs v
      have eq := congr (congrArg Tree.fork hd) tl
      change writeHead (.fork x xs) v = .fork v xs at eq
      rw [eq]
      refine ⟨rfl, ?_⟩
      intro j
      cases j with
      | zero => exact nth_zero _ _
      | succ => rfl
    | succ i =>
      obtain ⟨zs, done, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, reads⟩ := ih done
      refine ⟨congrArg Nat.succ len, ?_⟩
      intro j
      cases j with
      | zero => rw [nth_zero, ite_eq_right (Nat.succ_ne_zero _), nth_zero]
      | succ j => simp only [nth_succ, Nat.succ.injEq, reads]

theorem slice_length (xs : Tree) (lo hi : Nat) :
    length (slice xs lo hi) = min hi (length xs) - lo := by
  simp only [length, slice, drop, take, elements_encode, List.length_drop, List.length_take]

theorem nth_drop (xs : Tree) (lo j : Nat) : nth (drop lo xs) j = nth xs (lo+j) := by
  induction lo generalizing xs with
  | zero => rw [drop_zero, Nat.zero_add]
  | succ lo ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => cases j <;> rfl
    | fork _ xs => exact ih xs

theorem nth_take (xs : Tree) (hi j : Nat) :
    nth (take hi xs) j = if j < hi then nth xs j else none := by
  induction hi generalizing xs j with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; cases j <;> rfl
  | succ hi ih =>
    cases xs with
    | nil => split <;> cases j <;> rfl
    | fork x xs =>
      cases j with
      | zero => rw [ite_eq_left (Nat.zero_lt_succ _), nth_zero]; exact nth_zero x (take hi xs)
      | succ j => simp only [Nat.succ_lt_succ_iff]; exact ih xs j

theorem nth_slice (xs : Tree) (lo hi j : Nat) :
    nth (slice xs lo hi) j = if lo+j < hi then nth xs (lo+j) else none := by
  rw [slice, nth_drop, nth_take]

theorem slice_frame {xs ys v : Tree} {i lo hi : Nat} (ok : update xs i v = some ys)
    (outside : i < lo ∨ hi ≤ i) : slice ys lo hi = slice xs lo hi := by
  apply nth_ext
  intro j
  rw [nth_slice, nth_slice, (update_spec ok).2]
  by_cases lt : lo+j < hi
  · have ne : i ≠ lo+j := by
      intro e
      subst i
      exact outside.elim (Nat.not_lt_of_ge (Nat.le_add_right ..)) (Nat.not_le_of_lt lt)
    rw [ite_eq_right ne]
  rw [ite_eq_right lt, ite_eq_right lt]

theorem slice_update {xs ys v : Tree} {i lo hi : Nat} (ok : update xs i v = some ys)
    (lower : lo ≤ i) (upper : i < hi) :
    update (slice xs lo hi) (i-lo) v = some (slice ys lo hi) := by
  have fits := (update_bounds xs v i).mp ⟨ys, ok⟩
  have inside : i-lo < length (slice xs lo hi) := by
    rw [slice_length, Nat.lt_sub_iff_add_lt, Nat.sub_add_cancel lower]
    exact Nat.lt_min.mpr ⟨upper, fits⟩
  obtain ⟨zs, done⟩ := (update_bounds _ v _).mpr inside
  rw [done]
  apply congrArg some
  apply nth_ext
  intro j
  rw [(update_spec done).2, nth_slice, nth_slice, (update_spec ok).2]
  have position : i-lo = j ↔ i = lo+j := by
    rw [← Nat.add_right_inj (n := lo), Nat.add_sub_of_le lower]
  simp only [position]
  by_cases e : i = lo+j
  · subst i
    simp only [upper, ite_true]
  rw [ite_eq_right e, ite_eq_right e]

end OathKernel.Expressiveness.Collections
