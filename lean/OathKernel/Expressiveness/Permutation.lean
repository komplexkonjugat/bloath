import OathKernel.Expressiveness.Collections

/- Equality of per-record counts suffices to eliminate a permutation into
   any relation closed under the four sequence rules. The reverse direction
   uses a checked local count exchange. No ordering of records is required. -/
namespace OathKernel.Expressiveness.Permutation

open Collections Wire
set_option backward.match.sparseCases false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def bump (flag n : Tree) := flag.select n (.fork .nil n)

-- Substitute one of nil, the companion variable, or the fork into
-- P(b) := bump b (succ n) = succ (bump b n). Each copy uses nine plugs.
private def instancePlugs (arg dst start : Nat) : List Row :=
  [plug 2 arg 0 arg, plug 4 4 0 arg, plug 5 5 0 arg,
   liftPlug 6 dst start (start+1) (start+2), plug 3 3 0 arg,
   liftPlug 7 (dst+1) start (start+4) (start+1), plug 0 0 0 arg,
   liftPlug 8 (dst+2) (start+6) (start+5), liftPlug 9 (dst+3) (start+3) (start+7)]

private def instanceNodes (flag start : Nat) : List Row :=
  [{op := 5, a := flag, b := 4, c := 5}, {op := 5, a := flag, b := 3, c := 4},
   pair 0 (start+1), equal start (start+2)]

-- Structural case analysis of the arbitrary flag by rule 70. Rule 71
-- lifts the smaller selection under the successor in both branches.
def witness : Witness :=
  close ([variableAt 0, variableAt 1, pair 0 3, pair 0 4] ++ instanceNodes 2 6 ++
    [allOf 9 0, allOf 10 1]) 11 (
    [variableAt 2, pair 2 12] ++
    instanceNodes 0 14 ++ instanceNodes 12 18 ++ instanceNodes 13 22 ++
    [both 9 21, equal 0 0, equal 14 4, equal 15 3, equal 16 4, equal 4 16,
     equal 22 5, equal 23 4, equal 24 5, equal 5 24] ++
    instancePlugs 0 14 0 ++ instancePlugs 12 18 9 ++ instancePlugs 13 22 18 ++
    [{op := 36, a := 1, b := 27}, {op := 38, a := 1, b := 28}, {op := 38, a := 1, b := 29},
     {op := 71, a := 1, b := 30, d := 2}, {op := 53, a := 1, b := 31, c := 3},
     {op := 68, a := 1, b := 17, c := 1, d := 4},
     {op := 36, a := 26, b := 27}, {op := 38, a := 26, b := 32}, {op := 38, a := 26, b := 33},
     {op := 71, a := 26, b := 34, c := 6, d := 8}, {op := 53, a := 26, b := 35, c := 9},
     {op := 68, a := 26, b := 25, c := 7, d := 10},
     {op := 70, a := 17, b := 9, c := 5, d := 11, e := 8, f := 26},
     generalize 10 12 0, generalize 11 13 1]) 14

theorem replay : witness.Replays := by decide +kernel

theorem bump_succ (n b : Tree) : bump b (.fork .nil n) = .fork .nil (bump b n) :=
  Witness.sound replay (fun _ _ => False) (plain fun _ => .nil) True.intro n b

theorem bump_comm (a b n : Tree) : bump a (bump b n) = bump b (bump a n) := by
  cases a with
  | nil => rfl
  | fork => exact (bump_succ n b).symm

def flag (b : Bool) : Tree := if b then .fork .nil .nil else .nil
def tally (test : Tree → Bool) :=
  Tree.fold .nil fun t => bump (flag (test t.left.left)) t.right.right
def count (test : Tree → Bool) (xs : Tree) := length (tally test xs)
def occurs (k x : Tree) := decide (x = k)
def Multiplicity (k xs n : Tree) := n = tally (occurs k) xs
def Perm (xs ys : Tree) := ∀ k, count (occurs k) xs = count (occurs k) ys

theorem tally_cons (test : Tree → Bool) (x xs : Tree) :
    tally test (.fork x xs) = bump (flag (test x)) (tally test xs) := rfl

theorem count_cons (test : Tree → Bool) (x xs : Tree) :
    count test (.fork x xs) = (if test x then 1 else 0) + count test xs := by
  unfold count
  rw [tally_cons]
  cases test x
  · exact (Nat.zero_add _).symm
  · exact (Nat.one_add _).symm

theorem tally_exact (test : Tree → Bool) (xs : Tree) :
    tally test xs = Collections.unary (count test xs) := by
  induction xs with
  | nil => rfl
  | fork x xs _ ih =>
    rw [tally_cons, count_cons, ih]
    cases test x <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, Nat.one_add] <;> rfl

theorem multiplicity_iff (xs ys : Tree) :
    Perm xs ys ↔ ∀ k n, Multiplicity k xs n ↔ Multiplicity k ys n := by
  constructor
  · intro h k n
    rw [Multiplicity, Multiplicity, tally_exact, tally_exact, h k]
  intro h k
  exact congrArg length ((h k _).mp rfl)

variable {xs ys zs : Tree}

theorem refl (xs : Tree) : Perm xs xs := fun _ => rfl
theorem symm (p : Perm xs ys) : Perm ys xs := fun k => (p k).symm
theorem trans (p : Perm xs ys) (q : Perm ys zs) : Perm xs zs := fun k => (p k).trans (q k)

theorem cons_iff (x : Tree) : Perm (.fork x xs) (.fork x ys) ↔ Perm xs ys := by
  unfold Perm
  simp only [count_cons, Nat.add_right_inj]

theorem swap (x y xs : Tree) : Perm (.fork x (.fork y xs)) (.fork y (.fork x xs)) := by
  intro k
  unfold count
  simp only [tally_cons]
  exact congrArg length (bump_comm ..)

structure Rules (R : Predicate) : Prop where
  identity : ∀ xs, R (.fork xs xs)
  keep : ∀ x xs ys, R (.fork xs ys) → R (.fork (.fork x xs) (.fork x ys))
  exchange : ∀ x y xs, R (.fork (.fork x (.fork y xs)) (.fork y (.fork x xs)))
  chain : ∀ xs ys zs, R (.fork xs ys) → R (.fork ys zs) → R (.fork xs zs)

-- Remove exactly one occurrence and exhibit the swaps moving it to
-- the front. Repeated equal elements remain in the returned suffix.
private theorem extract {R : Predicate} (rules : Rules R) (x : Tree)
    (pos : 0 < count (occurs x) ys) :
    ∃ rest, Perm (.fork x rest) ys ∧ R (.fork (.fork x rest) ys) := by
  induction ys with
  | nil => exact False.elim (Nat.not_lt_zero _ pos)
  | fork y ys _ ih =>
    by_cases same : y = x
    · subst y
      exact ⟨ys, refl _, rules.identity _⟩
    simp only [count_cons, occurs, decide_eq_true_eq, same, ite_false, Nat.zero_add] at pos
    obtain ⟨rest, p, q⟩ := ih pos
    exact ⟨.fork y rest, trans (swap x y rest) ((cons_iff y).mpr p),
      rules.chain _ _ _ (rules.exchange x y rest) (rules.keep y _ _ q)⟩

theorem eliminate {R : Predicate} (rules : Rules R) (p : Perm xs ys) : R (.fork xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact rules.identity _
    | fork y ys =>
      have bad := p y
      simp only [count_cons, occurs, decide_true, ite_true, Nat.one_add] at bad
      exact False.elim (Nat.succ_ne_zero _ bad.symm)
  | fork x xs _ ih =>
    have pos : 0 < count (occurs x) ys := by
      rw [← p x, count_cons]
      simp only [occurs, decide_true, ite_true, Nat.one_add]
      exact Nat.zero_lt_succ _
    obtain ⟨rest, q, moveHead⟩ := extract rules x pos
    have tail := (cons_iff x).mp (trans p (symm q))
    exact rules.chain _ _ _ (rules.keep x _ _ (ih tail)) moveHead

theorem universal (xs ys : Tree) :
    Perm xs ys ↔ ∀ R, Rules R → R (.fork xs ys) := by
  refine ⟨fun h _ rules => eliminate rules h, ?_⟩
  intro h
  exact h (fun t => Perm t.left t.right)
    ⟨refl, fun x _ _ => (cons_iff x).mpr, swap, fun _ _ _ => trans⟩

def total (weight : Tree → Nat) : Tree → Nat
  | .nil => 0
  | .fork x rest => weight x + total weight rest

theorem permutation_total (weight : Tree → Nat) (p : Perm xs ys) :
    total weight xs = total weight ys := by
  apply eliminate (R := fun t => total weight t.left = total weight t.right) _ p
  exact ⟨fun _ => rfl, fun x _ _ h => congrArg (Nat.add (weight x)) h,
    fun _ _ _ => Nat.add_left_comm .., fun _ _ _ a b => a.trans b⟩

theorem permutation_length (p : Perm xs ys) : length xs = length ys := by
  apply eliminate (R := fun t => length t.left = length t.right) _ p
  exact ⟨fun _ => rfl, fun _ _ _ h => congrArg Nat.succ h,
    fun _ _ _ => rfl, fun _ _ _ a b => a.trans b⟩

theorem permutation_count (test : Tree → Bool) (p : Perm xs ys) : count test xs = count test ys := by
  have eq (s : Tree) : count test s = total (fun x => if test x then 1 else 0) s := by
    induction s with
    | nil => rfl
    | fork _ _ _ ih => rw [count_cons, ih, total]
  exact (eq xs).trans ((permutation_total _ p).trans (eq ys).symm)

-- Both algorithms compare keys but preserve counts of whole records.
variable (key : Tree → Nat)

def insert (x : Tree) : Tree → Tree
  | .nil => .fork x .nil
  | .fork y rest =>
    if key x ≤ key y then .fork x (.fork y rest) else .fork y (insert x rest)

def insertionSort : Tree → Tree
  | .nil => .nil
  | .fork x rest => insert key x (insertionSort rest)

theorem insert_perm (x xs : Tree) : Perm (.fork x xs) (insert key x xs) := by
  induction xs with
  | nil => exact refl _
  | fork y ys _ ih =>
    rw [insert]
    split
    · exact refl _
    exact trans (swap x y ys) ((cons_iff y).mpr ih)

theorem insertion_perm (xs : Tree) : Perm xs (insertionSort key xs) := by
  induction xs with
  | nil => exact refl _
  | fork x _ _ ih => exact trans ((cons_iff x).mpr ih) (insert_perm key _ _)

theorem insertion_count (test : Tree → Bool) (xs : Tree) :
    count test (insertionSort key xs) = count test xs :=
  (permutation_count test (insertion_perm key xs)).symm

-- Nested structural traversals, retaining the left record on ties.
private def mergeRight (x xs : Tree) (more : Tree → Tree) : Tree → Tree
  | .nil => .fork x xs
  | .fork y rest =>
    if key x ≤ key y then .fork x (more (.fork y rest)) else .fork y (mergeRight x xs more rest)

def merge : Tree → Tree → Tree
  | .nil => id
  | .fork x xs => mergeRight key x xs (merge xs)

theorem merge_count (test : Tree → Bool) (xs ys : Tree) :
    count test (merge key xs ys) = count test xs + count test ys := by
  induction xs generalizing ys with
  | nil => exact (Nat.zero_add _).symm
  | fork x xs _ outer =>
    rw [merge]
    induction ys with
    | nil => rfl
    | fork y ys _ inner =>
      rw [mergeRight]
      split
      · rw [count_cons, outer, count_cons test x xs, Nat.add_assoc]
      · rw [count_cons, inner, count_cons test y ys, Nat.add_left_comm]

-- Occupied run slots combine the newer run on the left and carry it
-- to the next slot. A vacant slot stops propagation.
def pushRun : Tree → Tree → Tree
  | .nil, r => .fork r .nil
  | .fork .nil rest, r => .fork r rest
  | .fork (.fork x xs) rest, r => .fork .nil (pushRun rest (merge key r (.fork x xs)))

def collapse : Tree → Tree
  | .nil => .nil
  | .fork r rest => merge key r (collapse rest)

def runs : Tree → Tree
  | .nil => .nil
  | .fork x rest => pushRun key (runs rest) (.fork x .nil)

def mergeSort (xs : Tree) := collapse key (runs key xs)

theorem push_count (test : Tree → Bool) (rows r : Tree) :
    count test (collapse key (pushRun key rows r)) =
      count test r + count test (collapse key rows) := by
  induction rows generalizing r with
  | nil => exact merge_count key test r .nil
  | fork head rest _ ih =>
    cases head with
    | nil => exact merge_count key test r (collapse key rest)
    | fork x xs =>
      change count test (collapse key (pushRun key rest (merge key r (.fork x xs)))) =
        count test r + count test (merge key (.fork x xs) (collapse key rest))
      rw [ih, merge_count, merge_count, Nat.add_assoc]

theorem merge_sort_count (test : Tree → Bool) (xs : Tree) :
    count test (mergeSort key xs) = count test xs := by
  unfold mergeSort
  induction xs with
  | nil => rfl
  | fork x xs _ ih => rw [runs, push_count, ih, count_cons, count_cons test x xs]; rfl

theorem merge_sort_perm (xs : Tree) : Perm xs (mergeSort key xs) :=
  fun _ => (merge_sort_count key _ xs).symm

end OathKernel.Expressiveness.Permutation
