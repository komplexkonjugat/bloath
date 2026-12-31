import OathKernel.Boundaries

/- A Boolean test at index i can rule out either of its two replies.
   At each finite time some reply survives. A simultaneous selector
   supplies one function working at all times and all indices. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

abbrev Signals := Nat → Bool → Nat → Bool
def OpenRows (f : Signals) := ∀ i n, ∃ b, ∀ j, j < n → f i b j = true
def ParallelLLPO := ∀ f : Signals, OpenRows f → ∃ w : Nat → Bool, ∀ i n, f i (w i) n = true

/- Finite words store the newest bit at the head. A Boolean test on
   words defines the tree of words passing the test at every prefix. -/
def bitsBefore (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => f n :: bitsBefore f n

def WKL := ∀ t : List Bool → Bool,
  (∀ n, ∃ f, ∀ j, j ≤ n → t (bitsBefore f j) = true) →
    ∃ f, ∀ j, t (bitsBefore f j) = true

variable {X Y : Type} {f : Signals} {n m : Nat}

theorem bits_length (w : Nat → Bool) (n : Nat) : (bitsBefore w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bitsBefore,List.length_cons,ih]

def inspectRows (f : Signals) (n : Nat) : List Bool → Bool
  | [] => true
  | b::u => ((List.range n).all (f u.length b)) && inspectRows f n u

theorem inspect_iff (f : Signals) (n : Nat) (w : Nat → Bool) (m : Nat) :
    inspectRows f n (bitsBefore w m) = true ↔ ∀ i, i < m → ∀ j, j < n → f i (w i) j = true := by
  induction m with
  | zero => exact ⟨fun _ i l => (Nat.not_lt_zero i l).elim,fun _ => rfl⟩
  | succ m ih =>
    rw [bitsBefore,inspectRows,Bool.and_eq_true,bits_length,List.all_eq_true,ih]
    simp only [List.mem_range]
    constructor
    · rintro ⟨h,t⟩ i l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|rfl
      · exact t i q
      exact h
    intro p
    exact ⟨p _ (Nat.lt_succ_self _),fun i l => p i (Nat.lt_succ_of_lt l)⟩

theorem OpenRows.rectangle (h : OpenRows f) (n m : Nat) :
    ∃ w : Nat → Bool, ∀ i, i < m → ∀ j, j < n → f i (w i) j = true := by
  induction m with
  | zero => exact ⟨fun _ => false,fun i l => (Nat.not_lt_zero i l).elim⟩
  | succ m ih =>
    obtain ⟨w,u⟩ := ih
    obtain ⟨b,v⟩ := h m n
    refine ⟨fun i => if i = m then b else w i,?_⟩
    intro i l
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with p|rfl
    · rw [ite_eq_right (Nat.ne_of_lt p)]
      exact u i p
    rw [ite_eq_left rfl]
    exact v

theorem WKL.parallel (h : WKL) : ParallelLLPO := by
  intro f p
  let t := fun w : List Bool => inspectRows f w.length w
  have e (w : Nat → Bool) (n : Nat) : t (bitsBefore w n) = true ↔
      ∀ i, i < n → ∀ j, j < n → f i (w i) j = true := by
    simp only [t,bits_length,inspect_iff]
  have fin (n : Nat) : ∃ w, ∀ j, j ≤ n → t (bitsBefore w j) = true := by
    obtain ⟨w,q⟩ := p.rectangle n n
    exact ⟨w,fun j l => (e w j).mpr (fun i a k b =>
      q i (Nat.lt_of_lt_of_le a l) k (Nat.lt_of_lt_of_le b l))⟩
  obtain ⟨w,q⟩ := h t fin
  exact ⟨w,fun i n => (e w _).mp (q (max i n + 1)) i
    (Nat.lt_succ_of_le (Nat.le_max_left ..)) n (Nat.lt_succ_of_le (Nat.le_max_right ..))⟩

/- Retractions supply explicit countable indices, including for all
   pairs of states, with no choice of an index for each element. -/
structure Indexing (X : Type) where
  put : X → Nat
  get : Nat → X
  ok : ∀ x, get (put x) = x

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n + 1

def pairIndex (i j : Nat) := triangle (i+j) + j

theorem pair_inverse (i j : Nat) : diagPair (pairIndex i j) = (i,j) := by
  suffices ∀ m i j, i+j = m → diagPair (triangle m + j) = (i,j) from this _ i j rfl
  intro m
  induction m with
  | zero =>
    intro i j h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    rfl
  | succ m ih =>
    intro i j
    induction j generalizing i with
    | zero =>
      intro e
      rw [Nat.add_zero] at e
      subst i
      rw [Nat.add_zero,triangle,diagPair,ih 0 m (Nat.zero_add _)]
      rfl
    | succ j tail =>
      intro e
      rw [Nat.add_succ,diagPair,tail (i+1) (by rw [Nat.succ_add]; exact e)]
      rfl

def Indexing.prod (a : Indexing X) (b : Indexing Y) : Indexing (X × Y) where
  put x := pairIndex (a.put x.1) (b.put x.2)
  get n := (a.get (diagPair n).1,b.get (diagPair n).2)
  ok := by rintro ⟨x,y⟩; simp only [pair_inverse,a.ok,b.ok]

def indexNat : Indexing Nat := ⟨id,id,fun _ => rfl⟩
def indexBool : Indexing Bool :=
  ⟨fun b => if b then 0 else 1,booleans.atIndex,fun b => by cases b <;> rfl⟩

def wordIndex : List Bool → Nat
  | [] => 0
  | b::w => pairIndex (indexBool.put b) (wordIndex w)

def wordAt : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, i => indexBool.get (diagPair i).1 :: wordAt n (diagPair i).2

theorem word_inverse (w : List Bool) : wordAt w.length (wordIndex w) = w := by
  induction w with
  | nil => rfl
  | cons b w h => simp only [List.length_cons,wordIndex,wordAt,pair_inverse,indexBool.ok,h]

def indexWords : Indexing (List Bool) where
  put w := pairIndex w.length (wordIndex w)
  get i := wordAt (diagPair i).1 (diagPair i).2
  ok w := by rw [pair_inverse]; exact word_inverse w

def Descending (p : X → Bool → Nat → Bool) :=
  ∀ x b, Falls (fun n => p x b n = true)

theorem ParallelLLPO.better (s : ParallelLLPO) (e : Indexing X) {p : X → Bool → Nat → Bool}
    (d : Descending p) :
    ∃ pick : X → Bool, ∀ x n b, p x b n = true → p x (pick x) n = true := by
  let f : Signals := fun i b n => p (e.get i) b n || !p (e.get i) (!b) n
  have all : OpenRows f := by
    intro i n
    let k := e.get i
    have win (b : Bool) (bad : ∃ j, j < n ∧ f i b j = false) :
        ∀ j, j < n → f i (!b) j = true := by
      obtain ⟨a,_,q⟩ := bad
      have fail : p k b a = false ∧ p k (!b) a = true := by
        simpa only [f,Bool.or_eq_false_iff,Bool.not_eq_false'] using q
      intro j _
      simp only [f,Bool.not_not,Bool.or_eq_true,Bool.not_eq_true']
      rcases Nat.le_total j a with l|l
      · exact .inl (d k _ _ _ l fail.2)
      right
      cases r : p (e.get i) b j with
      | false => rfl
      | true =>
        have t : p k b a = true := d k b _ _ l r
        rw [fail.1] at t
        contradiction
    cases u : (List.range n).any (fun j => !f i false j) with
    | true =>
      obtain ⟨j,l,h⟩ := List.any_eq_true.mp u
      exact ⟨_,win false ⟨j,List.mem_range.mp l,(Bool.not_eq_true' _).mp h⟩⟩
    | false =>
      refine ⟨false,?_⟩
      intro j l
      cases a : f i false j with
      | true => rfl
      | false =>
        have t : (List.range n).any (fun j => !f i false j) = true :=
          List.any_eq_true.mpr ⟨j,List.mem_range.mpr l,(Bool.not_eq_true' _).mpr a⟩
        rw [u] at t
        contradiction
  obtain ⟨g,best⟩ := s f all
  refine ⟨fun x => g (e.put x),?_⟩
  intro x n b t
  have h := best (e.put x) n
  simp only [f,e.ok,Bool.or_eq_true,Bool.not_eq_true'] at h
  rcases h with h|h
  · exact h
  dsimp only
  cases a : g (e.put x) <;> rw [a] at h <;> cases b <;>
    first | exact t | exact False.elim (Bool.noConfusion (h.symm.trans t))

def levels (t : List Bool → Bool) : Nat → List Bool → Bool
  | 0, w => t w
  | n+1, w => t w && (levels t n (false::w) || levels t n (true::w))

theorem levels_down {t : List Bool → Bool} {w : List Bool} (h : levels t (n+1) w = true) :
    levels t n w = true := by
  induction n generalizing w with
  | zero => exact (Bool.and_eq_true ..).mp h |>.1
  | succ n ih =>
    rw [levels,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨h.1,h.2.imp (fun q => ih q) (fun q => ih q)⟩

def branchAt (pick : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => pick (branchAt pick n) :: branchAt pick n

theorem ParallelLLPO.wkl (s : ParallelLLPO) : WKL := by
  intro t h
  have d : Descending (fun w b n => levels t n (b::w)) := by
    intro w b n m le
    induction le with
    | refl => exact id
    | step _ ih => exact fun g => ih (levels_down g)
  obtain ⟨pick,e⟩ := s.better indexWords d
  have available (k n : Nat) (f : Nat → Bool)
      (p : ∀ j, j ≤ k+n → t (bitsBefore f j) = true) : levels t n (bitsBefore f k) = true := by
    induction n generalizing k with
    | zero => exact p _ (Nat.le_refl _)
    | succ n ih =>
      rw [levels,Bool.and_eq_true,Bool.or_eq_true]
      have u := ih (k+1) (by rw [Nat.succ_add]; exact p)
      rw [bitsBefore] at u
      refine ⟨p _ (Nat.le_add_right ..),?_⟩
      cases q : f k <;> rw [q] at u
      · exact .inl u
      exact .inr u
  have good (j n : Nat) : levels t n (branchAt pick j) = true := by
    induction j generalizing n with
    | zero =>
      obtain ⟨f,p⟩ := h n
      exact available 0 n f (by rwa [Nat.zero_add])
    | succ j ih =>
      have a := ih (n+1)
      rw [levels,Bool.and_eq_true,Bool.or_eq_true] at a
      exact a.2.elim (e _ n false) (e _ n true)
  let f := fun n => pick (branchAt pick n)
  refine ⟨f,fun n => ?_⟩
  have eq : bitsBefore f n = branchAt pick n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [bitsBefore,ih]; rfl
  rw [eq]
  exact good _ 0

theorem parallel_iff_wkl : ParallelLLPO ↔ WKL := ⟨ParallelLLPO.wkl,WKL.parallel⟩

end OathKernel
