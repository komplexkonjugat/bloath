import OathKernel.Dimension

/- The number of tests in each row is unbounded, even for one index.
   The effect of width on revisions is controlled by covering arrays.
   At each fixed width above one the marginal cost is eventually one
   more revision per two more indices. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {m w k s : Nat} {p : Face m}

def startsWith (m : Nat) : {s : Nat} → Word s → Face (m+s)
  | 0, _ => blank m
  | _+1, u => front (some (u 0)) (startsWith m (omitFront u))

def prefixBits (m : Nat) : (s : Nat) → Word (m+s) → Word s
  | 0, _ => Fin.elim0
  | s+1, u => front (u 0) (prefixBits m s (omitFront u))

theorem starts_dim (m : Nat) (u : Word s) : dimension (startsWith m u) = m := by
  induction s with
  | zero => exact dimension_blank _
  | succ _ ih => exact ih (omitFront u)

theorem prefix_match (u : Word s) {v : Word (m+s)} (h : Matches (startsWith m u) v) :
    prefixBits m s v = u := by
  induction s with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ s ih =>
    have t : Matches (startsWith m (omitFront u)) (omitFront v) := fun i => h i.succ
    rw [prefixBits,ih _ t,h 0 (u 0) rfl,front_rest]

theorem CoveringArray.size (h : CoveringArray m w s) (l : s ≤ m) : 2^s ≤ w := by
  generalize e : m-s = d
  have eq : d+s = m := by rw [← e,Nat.sub_add_cancel l]
  clear e l
  subst m
  obtain ⟨M,t⟩ := h
  apply (exact_cardinality ..).mp
  refine ⟨fun i => prefixBits d s (M i),fun u => ?_⟩
  obtain ⟨i,a⟩ := t (startsWith d u) (by rw [starts_dim]; exact Nat.le_refl _)
  exact ⟨i,(same_word_iff ..).mpr (prefix_match u a)⟩

theorem array_zero (m : Nat) (h : 0 < w) : CoveringArray m w 0 := by
  refine ⟨fun _ _ => false,fun p a => ⟨⟨0,h⟩,?_⟩⟩
  rw [dimension_full p a]
  exact fun _ _ e => by contradiction

theorem one_constant (h : m ≤ dimension p + 1) : ∃ b, Matches p (fun _ => b) := by
  induction m with
  | zero => exact ⟨false,fun i => Fin.elim0 i⟩
  | succ m ih =>
    rw [dimension] at h
    cases a : p 0 with
    | none =>
      rw [a] at h
      obtain ⟨b,t⟩ := ih (p := omitFront p) (Nat.le_of_succ_le_succ h)
      refine ⟨b,fun i => ?_⟩
      cases i using Fin.cases
      · rw [a]; exact fun _ e => by contradiction
      exact t _
    | some b =>
      rw [a] at h
      have tail := dimension_full (omitFront p) (Nat.le_of_succ_le_succ h)
      refine ⟨b,fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact fun _ e => Option.some.inj (a.symm.trans e)
      | succ i =>
        have n : p i.succ = none := congrFun tail i
        rw [n]
        exact fun _ e => by contradiction

theorem array_one (m : Nat) (h : 2 ≤ w) : CoveringArray m w 1 := by
  refine ⟨fun a _ => decide (a.val = 1),fun _ e => ?_⟩
  obtain ⟨b,u⟩ := one_constant e
  cases b with
  | false => exact ⟨⟨0,Nat.le_trans (by decide : 1 ≤ 2) h⟩,u⟩
  | true => exact ⟨⟨1,h⟩,u⟩

theorem revision_bound (h : Enough w k (blank m)) (l : w < 2^(s+1)) :
    m+1 ≤ k*(s+1) := by
  cases k with
  | zero => exact h.elim
  | succ k =>
    induction k generalizing m with
    | zero =>
      rw [Nat.one_mul]
      apply Nat.succ_le_succ
      apply Nat.le_of_not_gt
      intro t
      exact Nat.not_le_of_lt l (Nat.le_trans (Nat.pow_le_pow_right (by decide) t)
        ((one_matrix ..).mp h))
    | succ k ih =>
      obtain ⟨a,ma,u,e⟩ := (array_step ..).mp h
      have z := ih e
      have le : a ≤ s := Nat.le_of_not_gt (fun t =>
        Nat.not_le_of_lt l (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) (u.size ma)))
      rw [Nat.succ_mul]
      have f : m ≤ m-(a+1) + (a+1) := Nat.sub_le_iff_le_add.mp (Nat.le_refl _)
      have r : m+1 ≤ (m-(a+1)+1) + (a+1) := by
        rw [Nat.add_right_comm (m-(a+1)) 1]
        exact Nat.succ_le_succ f
      exact Nat.le_trans r (Nat.add_le_add z (Nat.succ_le_succ le))

theorem width_one (m k : Nat) : Learns m 1 k ↔ m+1 ≤ k := by
  rw [(revision_exact ..).1]
  constructor
  · intro h
    have t : m+1 ≤ k*1 := revision_bound (s := 0) h (by decide)
    rwa [Nat.mul_one] at t
  cases k with
  | zero => exact fun l => (Nat.not_succ_le_zero _ l).elim
  | succ k =>
    induction k generalizing m with
    | zero =>
      intro h
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)]
      exact zero_cube (by decide) _
    | succ k ih =>
      intro h
      apply (array_step ..).mpr
      refine ⟨0,Nat.zero_le _,array_zero _ (by decide),ih _ ?_⟩
      exact Nat.succ_le_succ (Nat.sub_le_iff_le_add.mpr (Nat.le_of_succ_le_succ h))

theorem width_two (a : 2 ≤ w) (b : w < 4) (m k : Nat) :
    Learns m w k ↔ m+1 ≤ k*2 := by
  rw [(revision_exact ..).1]
  constructor
  · exact fun h => revision_bound (s := 1) h b
  have u := Nat.le_trans (show 1 ≤ 2 by decide) a
  cases k with
  | zero => rw [Nat.zero_mul]; exact fun l => (Nat.not_succ_le_zero _ l).elim
  | succ k =>
    induction k generalizing m with
    | zero =>
      intro h
      apply (one_matrix ..).mpr
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le_succ h)) a
    | succ k ih =>
      intro h
      cases m with
      | zero => exact zero_cube u _
      | succ m =>
        apply (array_step ..).mpr
        refine ⟨1,Nat.succ_le_succ (Nat.zero_le _),array_one _ a,ih _ ?_⟩
        cases m
        · rw [Nat.succ_mul]; exact Nat.le_trans (show 1 ≤ 2 by decide) (Nat.le_add_left ..)
        rw [Nat.succ_mul] at h
        exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)

def markBit (p : Face m) (i : Fin m) (b : Bool) : Face m :=
  fun j => if j = i then some b else p j

theorem mark_dim (p : Face m) (i : Fin m) (b : Bool) :
    dimension p ≤ dimension (markBit p i b) + 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [dimension,dimension]
    cases i using Fin.cases with
    | zero =>
      have u : omitFront (markBit p 0 b) = omitFront p := by
        funext i
        rw [omitFront,markBit,ite_eq_right (Fin.succ_ne_zero i)]
        rfl
      rw [u,show markBit p 0 b 0 = some b from ite_eq_left rfl]
      cases p 0
      · exact Nat.le_refl _
      exact Nat.le_succ _
    | succ i =>
      have u : omitFront (markBit p i.succ b) = markBit (omitFront p) i b := by
        funext j
        simp only [omitFront,markBit,Fin.succ_inj]
      have e : markBit p i.succ b 0 = p 0 := ite_eq_right (Fin.succ_ne_zero i).symm
      rw [u,e]
      cases p 0
      · exact Nat.succ_le_succ (ih _ _)
      exact ih _ _

theorem filter_short {A : Type} (f : A → Bool) (x : A) (l : List A) (p : x ∈ l)
    (e : f x = false) : (l.filter f).length < l.length := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.filter_cons,List.length_cons]
    cases a : f y with
    | false => exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    | true =>
      have h := (List.mem_cons.mp p).resolve_left (by rintro rfl; rw [a] at e; contradiction)
      exact Nat.succ_lt_succ (ih h)

theorem cube_injection {A : Type} (l : List A) (distinct : l.Nodup) (c : A → Word w)
    (one : ∀ i j, c i = c j → i = j) (r : List (Word w)) (all : ∀ i ∈ l, c i ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    let f := fun y => !sameWord y (c i)
    have loss := filter_short f (c i) r (all _ List.mem_cons_self)
      (by rw [show f (c i) = !sameWord (c i) (c i) from rfl,(same_word_iff ..).mpr rfl]; rfl)
    apply Nat.lt_of_le_of_lt _ loss
    apply ih tail
    intro j h
    apply List.mem_filter.mpr
    refine ⟨all _ (List.mem_cons_of_mem _ h),(Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr ?_)⟩
    exact fun e => absent (one j i ((same_word_iff ..).mp e) ▸ h)

/- The strength-two maximum of Katona and of Kleitman and Spencer.
   Count intervals in cyclic orders, keeping multiplicities as natural
   numbers throughout. The final division cancels a positive factor. -/
variable {n a b : Nat} {A B : Type}

def binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => binomial n k + binomial n (k+1)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

theorem factorial_succ (n : Nat) : factorial (n+1) = (n+1) * factorial n := rfl

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem binomial_above (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero => cases k; contradiction; rfl
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      have t := Nat.lt_of_succ_lt_succ h
      rw [binomial,ih t,ih (Nat.lt_succ_of_lt t)]

theorem binomial_self (n : Nat) : binomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binomial,ih,binomial_above (Nat.lt_succ_self _)]

theorem binomial_factorial (eq : a+b = n) :
    binomial n a * (factorial a * factorial b) = factorial n := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Nat.eq_zero_of_add_eq_zero eq
    rfl
  | succ n ih =>
    cases a with
    | zero =>
      rw [Nat.zero_add] at eq
      rw [eq,binomial,show factorial 0 = 1 from rfl,Nat.one_mul,Nat.one_mul]
    | succ a =>
      cases b with
      | zero =>
        rw [Nat.add_zero] at eq
        rw [eq,binomial_self,show factorial 0 = 1 from rfl,Nat.mul_one,Nat.one_mul]
      | succ b =>
        have left := ih (a := a) (b := b+1) (Nat.succ.inj ((Nat.succ_add ..).symm.trans eq))
        have right := ih (a := a+1) (b := b) (Nat.succ.inj eq)
        rw [binomial,Nat.add_mul]
        calc
          _ = (a+1) * factorial n + (b+1) * factorial n := by
            congr 1
            · rw [← left, factorial_succ a,Nat.mul_assoc,Nat.mul_left_comm]
            · rw [← right, factorial_succ b,Nat.mul_left_comm (factorial (a+1)),Nat.mul_left_comm]
          _ = _ := by rw [← Nat.add_mul,eq,factorial]

theorem halves (n : Nat) : n/2 + (n+1)/2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+1 = n+2 from rfl, Nat.add_div_right _ (by decide : 0 < 2),
      ← Nat.add_assoc, Nat.add_comm ((n+1)/2), ih]

theorem half_le (w : Nat) : w/2 + w/2 ≤ w := by
  rw [← Nat.mul_two]
  exact Nat.div_mul_le_self ..

theorem balanced_factorial (h : k ≤ w/2) :
    factorial (w/2) * factorial (w-w/2) ≤ factorial k * factorial (w-k) := by
  suffices ∀ j, k ≤ j → j ≤ w/2 →
      factorial j * factorial (w-j) ≤ factorial k * factorial (w-k) from
    this _ h (Nat.le_refl _)
  intro j l
  induction l with
  | refl => exact fun _ => Nat.le_refl _
  | @step i _ ih =>
    intro u
    have v := Nat.le_trans (Nat.add_le_add u u) (half_le w)
    have le : i+1 ≤ w-(i+1) := Nat.le_sub_of_add_le v
    have fit := Nat.le_trans (Nat.le_add_right ..) v
    have eq : w-i = w-(i+1)+1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le
        (by rwa [Nat.add_comm] : 1+i ≤ w))]
    apply Nat.le_trans _ (ih (Nat.le_of_succ_le u))
    rw [eq,factorial_succ i,factorial_succ (w-(i+1)),Nat.mul_assoc,
      Nat.mul_left_comm (factorial i)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ_of_le le)

/- Elementary finite sums. A shift preserves a full period even when
   the shift and period have a common divisor. -/
def sumOn (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem sumOn.mono {xs : List A} {f g : A → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [sumOn,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ t => h _ (List.mem_cons_of_mem _ t)))

theorem sumOn.const (xs : List A) (c : Nat) : sumOn xs (fun _ => c) = xs.length * c := by
  rw [sumOn,List.map_const',List.sum_replicate_nat]

theorem sumOn.add (xs : List A) (f g : A → Nat) :
    sumOn xs (fun i => f i + g i) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [sumOn,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc,Nat.add_left_comm (g i),Nat.add_assoc]

theorem sumOn.swap (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (Nat.mul_zero ys.length).symm.trans (sumOn.const ys 0).symm
  | cons i xs ih =>
    change sumOn ys (f i) + sumOn xs _ = sumOn ys (fun j => f i j + sumOn xs (fun x => f x j))
    rw [ih,sumOn.add]

theorem sumOn.mask (xs : List A) (p : A → Bool) (c : Nat) :
    sumOn xs (fun i => if p i then c else 0) = xs.countP p * c := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons i xs ih =>
    change (if p i then c else 0) + sumOn xs _ = _
    rw [ih,List.countP_cons,Nat.add_comm]
    cases p i <;> simp only [Bool.false_eq_true,ite_true,ite_false,Nat.add_zero,Nat.succ_mul]

theorem sumOn.period {f : Nat → Nat} (h : ∀ i, f (i+n) = f i) (s : Nat) :
    sumOn (List.range n) (fun i => f (i+s)) = sumOn (List.range n) f := by
  have split (u v : Nat) : sumOn (List.range (u+v)) f =
      sumOn (List.range u) f + sumOn (List.range v) (fun i => f (i+u)) := by
    rw [List.range_add,sumOn,List.map_append,List.sum_append_nat,List.map_map]
    simp only [Function.comp_def,Nat.add_comm u,sumOn]
  have e := split s n
  rw [Nat.add_comm s,split,funext h,Nat.add_comm] at e
  exact (Nat.add_left_cancel e).symm

theorem sumOn.count (xs : List A) (p : A → Bool) :
    sumOn xs (fun i => if p i then 1 else 0) = xs.countP p := by
  rw [sumOn.mask,Nat.mul_one]

theorem sumOn.incidence (xs : List A) (ys : List B) (p : A → B → Bool) :
    sumOn xs (fun i => ys.countP (p i)) = sumOn ys (fun j => xs.countP (fun i => p i j)) := by
  have eq := sumOn.swap xs ys (fun i j => if p i j then 1 else 0)
  simp only [sumOn.count] at eq
  exact eq

/- Assign positions to rows without replacement. Only the two color
   counts of the remaining positions affect the number of matches. -/
def orders : (n : Nat) → List Nat → List (Fin n → Nat)
  | 0, _ => [Fin.elim0]
  | n+1, xs => xs.flatMap fun i => (orders n (xs.erase i)).map (front i)

theorem take_position {i : Nat} {xs : List Nat} (h : i ∈ xs) :
    xs.Perm (i :: xs.erase i) := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.erase_cons]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left (show (i == i) = true from Nat.beq_refl i)]
    rw [ite_eq_right (fun v : (j == i) = true => e (Nat.eq_of_beq_eq_true v))]
    exact ((ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))).cons j).trans (.swap ..)

theorem remaining_length {i : Nat} {xs : List Nat} (h : i ∈ xs) (l : xs.length = n+1) :
    (xs.erase i).length = n :=
  Nat.succ.inj ((take_position h).length_eq.symm.trans l)

theorem orders_length (xs : List Nat) (l : xs.length = n) :
    (orders n xs).length = factorial n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [orders,List.length_flatMap]
    have eq (i) (t : i ∈ xs) :
        ((orders n (xs.erase i)).map (front i)).length = factorial n := by
      rw [List.length_map,ih _ (remaining_length t l)]
    rw [List.map_congr_left eq,List.map_const',List.sum_replicate_nat,l,factorial_succ]

def weight : {n : Nat} → Word n → Nat
  | 0, _ => 0
  | _+1, u => weight (omitFront u) + if u 0 then 1 else 0

theorem weight_le (u : Word n) : weight u ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [weight]
    exact Nat.add_le_add (ih _) (by cases u 0 <;> decide)

theorem weight_flip (u : Word n) : weight u + weight (fun i => !u i) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,weight]
    have t := ih (omitFront u)
    cases u 0 <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,Nat.add_zero,Nat.add_succ,Nat.succ_add] <;> exact congrArg Nat.succ t

theorem same_front (u : Word (n+1)) (p : Nat → Bool) (x : Nat) (v : Fin n → Nat) :
    sameWord u (p ∘ front x v) = ((p x == u 0) && sameWord (omitFront u) (p ∘ v)) := by
  rw [Bool.eq_iff_iff,same_word_iff,Bool.and_eq_true,same_bit_iff,same_word_iff]
  constructor
  · intro h
    exact ⟨(congrFun h 0).symm,funext (fun i => congrFun h i.succ)⟩
  rintro ⟨e,t⟩
  funext i
  cases i using Fin.cases
  · exact e.symm
  exact congrFun t _

theorem orders_count (u : Word n) (xs : List Nat) (p : Nat → Bool)
    (l : xs.length = n) (c : xs.countP p = weight u) :
    (orders n xs).countP (fun v => sameWord u (p ∘ v)) =
      factorial (weight u) * factorial (n-weight u) := by
  induction n generalizing xs with
  | zero =>
    have eq : u = p ∘ (Fin.elim0 : Fin 0 → Nat) := funext (fun i => Fin.elim0 i)
    rw [orders,List.countP_cons,(same_word_iff ..).mpr eq]
    rfl
  | succ n ih =>
    let t := omitFront u
    let z := factorial (weight t) * factorial (n-weight t)
    let test := fun i => p i == u 0
    have child (i) (e : i ∈ xs) :
        ((orders n (xs.erase i)).map (front i)).countP (fun v => sameWord u (p ∘ v)) =
          if test i then z else 0 := by
      rw [List.countP_map]
      change (orders n (xs.erase i)).countP (fun v =>
        sameWord u (p ∘ front i v)) = _
      simp only [same_front]
      change (orders n (xs.erase i)).countP (fun v =>
        test i && sameWord t (p ∘ v)) = _
      cases b : test i with
      | false =>
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨_,_,v⟩ := List.countP_pos_iff.mp pos
        exact Bool.false_ne_true v
      | true =>
        simp only [Bool.true_and,ite_true]
        apply ih _ _ (remaining_length e l)
        have h := (take_position e).countP_eq p
        rw [c,weight,List.countP_cons,(same_bit_iff ..).mp b] at h
        exact (Nat.add_right_cancel h).symm
    rw [orders,List.countP_flatMap]
    change (xs.map (fun i => ((orders n (xs.erase i)).map (front i)).countP
      (fun v => sameWord u (p ∘ v)))).sum = _
    rw [List.map_congr_left child]
    change sumOn xs (fun i => if test i then z else 0) = _
    rw [sumOn.mask,weight]
    rw [weight] at c
    unfold test
    cases e : u 0 with
    | true =>
      rw [e] at c
      have r : xs.countP (fun i => p i == true) = weight t + 1 := by
        rw [show (fun i => p i == true) = p from funext (fun i => by cases p i <;> rfl)]
        exact c
      rw [r,ite_eq_left rfl,Nat.succ_sub_succ_eq_sub,factorial_succ,Nat.mul_assoc]
    | false =>
      rw [e] at c
      have r : xs.countP (fun i => p i == false) = n+1-weight t := by
        have zc := List.length_eq_countP_add_countP (l := xs) p
        rw [l,c,Nat.add_comm (weight (omitFront u) + _)] at zc
        rw [show (fun i => p i == false) = (fun i => decide (¬p i = true))
              from funext (fun i => by cases p i <;> rfl)]
        exact (Nat.sub_eq_of_eq_add zc).symm
      rw [r,ite_eq_right Bool.false_ne_true,Nat.add_zero (weight (omitFront u))]
      change (n+1-weight t) * z = factorial (weight t) * factorial (n+1-weight t)
      rw [Nat.succ_sub (weight_le t),factorial_succ,Nat.mul_left_comm (factorial (weight t))]

/- Two columns realize every consistent pair of bits, including the
   single-column case. Complementing a column preserves this property. -/
def Crosses (c : Fin m → Word w) : Prop :=
  ∀ i j x y, (i = j → x = y) → ∃ r, c i r = x ∧ c j r = y

theorem CoveringArray.crosses (h : CoveringArray m w s) (a : 2 ≤ s) :
    ∃ c : Fin m → Word w, Crosses c := by
  obtain ⟨M,t⟩ := h
  refine ⟨fun i r => M r i,fun i j x y e => ?_⟩
  let p := markBit (blank m) i x
  let q := markBit p j y
  have le : m ≤ dimension q + s := by
    have u := mark_dim (blank m) i x
    rw [dimension_blank] at u
    exact Nat.le_trans u (Nat.le_trans (Nat.succ_le_succ (mark_dim p j y))
      (Nat.add_le_add_left a (dimension q)))
  obtain ⟨r,b⟩ := t q le
  refine ⟨r,b i x ?_,b j y (ite_eq_left rfl)⟩
  by_cases v : i = j
  · rw [e v]; exact ite_eq_left v
  rw [show q i = p i from ite_eq_right v]
  exact ite_eq_left rfl

theorem Crosses.orient {c : Fin m → Word w} (h : Crosses c) :
    ∃ d : Fin m → Word w, Crosses d ∧ ∀ i, weight (d i) ≤ w/2 := by
  let flip := fun i => weight (c i) ≤ weight (fun r => !c i r)
  let f := fun (i : Fin m) (x : Bool) => if flip i then x else !x
  refine ⟨fun i r => f i (c i r),?_,?_⟩
  · have inv (i x) : f i (f i x) = x := by
      unfold f
      by_cases e : flip i
      · rw [ite_eq_left e,ite_eq_left e]
      rw [ite_eq_right e,ite_eq_right e,Bool.not_not]
    intro i j x y e
    obtain ⟨r,a,b⟩ := h i j (f i x) (f j y) (by intro u; rw [e u,u])
    exact ⟨r,(congrArg (f i) a).trans (inv ..),(congrArg (f j) b).trans (inv ..)⟩
  intro i
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.mul_two]
  apply Nat.le_trans _ (Nat.le_of_eq (weight_flip (c i)))
  unfold f
  by_cases e : flip i
  · simp only [ite_eq_left e]
    exact Nat.add_le_add_left e _
  simp only [ite_eq_right e]
  exact Nat.add_le_add_right (Nat.le_of_not_ge e) _

/- A cut at offset s makes an initial interval of length k. The
   position assigned to a row is read modulo w after adding s. -/
def arc (w k s x : Nat) := decide ((x+s) % w < k)

theorem arc_period (w k s : Nat) : arc w k (s+w) = arc w k s := by
  funext x
  rw [arc,arc,← Nat.add_assoc,Nat.add_mod_right]

theorem arc_count (s : Nat) (le : k ≤ w) :
    (List.range w).countP (arc w k s) = k := by
  let f := fun x => if decide (x % w < k) then 1 else 0
  have period (x) : f (x+w) = f x := by unfold f; rw [Nat.add_mod_right]
  have segment (n) (lo : k ≤ n) (hi : n ≤ w) :
      (List.range n).countP (fun x => decide (x % w < k)) = k := by
    induction lo with
    | refl =>
      apply Eq.trans _ (List.length_range (n := k))
      apply List.countP_eq_length.mpr
      intro x t
      have u := List.mem_range.mp t
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u le)]
      exact decide_eq_true u
    | @step i li ih =>
      rw [List.range_succ,List.countP_append,ih (Nat.le_of_succ_le hi),
        List.countP_cons,Nat.mod_eq_of_lt hi,decide_eq_false (Nat.not_lt_of_ge li)]
      rfl
  rw [← sumOn.count]
  exact (sumOn.period period s).trans ((sumOn.count ..).trans (segment w le (Nat.le_refl _)))

theorem arc_apart {s x : Nat} (ha : a ≤ w/2) (hb : b ≤ w/2)
    (u : arc w a s x = true) (v : arc w b (s+w/2) x = true) : False := by
  have t := Nat.lt_of_lt_of_le (of_decide_eq_true u) ha
  have z := Nat.lt_of_lt_of_le (of_decide_eq_true v) hb
  have lo := Nat.lt_of_lt_of_le (Nat.add_lt_add_right t (w/2)) (half_le w)
  rw [← Nat.add_assoc,← Nat.mod_add_mod,Nat.mod_eq_of_lt lo] at z
  exact Nat.not_lt_of_ge (Nat.le_add_left ..) z

theorem unique_count (l : List A) (d : l.Nodup) (p : A → Bool)
    (u : ∀ i j, p i = true → p j = true → i = j) : l.countP p ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp d
    rw [List.countP_cons]
    cases e : p i with
    | false => exact ih tail
    | true =>
      have z : l.countP p = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨j,t,v⟩ := List.countP_pos_iff.mp pos
        exact absent (u j i v e ▸ t)
      rw [z]
      exact Nat.le_refl _

def aligned (c : Fin m → Word w) (v : Fin w → Nat) (s : Nat) (i : Fin m) :=
  sameWord (c i) (arc w (weight (c i)) s ∘ v)

theorem Crosses.unique {c : Fin m → Word w} (h : Crosses c) (v : Fin w → Nat) (s : Nat) :
    (List.finRange m).countP (aligned c v s) ≤ 1 := by
  apply unique_count _ (List.nodup_finRange _) _
  intro i j a b
  have sub (i j) (a : aligned c v s i = true) (b : aligned c v s j = true)
      (le : weight (c i) ≤ weight (c j)) : i = j := by
    by_cases e : i = j
    · exact e
    obtain ⟨r,p,q⟩ := h i j true false (fun u => (e u).elim)
    have t : arc w (weight (c i)) s (v r) = true :=
      (congrFun ((same_word_iff ..).mp a) r).symm.trans p
    have z : arc w (weight (c j)) s (v r) = true :=
      decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true t) le)
    exact (Bool.false_ne_true (q.symm.trans ((congrFun ((same_word_iff ..).mp b) r).trans z))).elim
  rcases Nat.le_total (weight (c i)) (weight (c j)) with e|e
  · exact sub i j a b e
  exact (sub j i b a e).symm

theorem Crosses.cycle {c : Fin m → Word w} (h : Crosses c) (small : ∀ i, weight (c i) ≤ w/2)
    (v : Fin w → Nat) :
    sumOn (List.range w) (fun s => (List.finRange m).countP (aligned c v s)) ≤ w/2 := by
  let f := fun s => (List.finRange m).countP (aligned c v s)
  have period (s) : f (s+w) = f s := by
    apply congrArg (fun p => (List.finRange m).countP p)
    funext i
    rw [aligned,aligned,arc_period]
  have apart (s) : f s + f (s+w/2) ≤ 1 := by
    by_cases a : 0 < f s
    · have z : f (s+w/2) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro b
        obtain ⟨i,_,u⟩ := List.countP_pos_iff.mp a
        obtain ⟨j,_,t⟩ := List.countP_pos_iff.mp b
        obtain ⟨r,p,q⟩ := h i j true true (fun _ => rfl)
        exact arc_apart (s := s) (x := v r) (small i) (small j)
          ((congrFun ((same_word_iff ..).mp u) r).symm.trans p)
          ((congrFun ((same_word_iff ..).mp t) r).symm.trans q)
      rw [z,Nat.add_zero]
      exact h.unique v s
    rw [Nat.eq_zero_of_not_pos a,Nat.zero_add]
    exact h.unique v _
  have le := sumOn.mono (xs := List.range w) (f := fun s => f s + f (s+w/2))
    (g := fun _ => 1) (fun s _ => apart s)
  rw [sumOn.add,sumOn.period period,sumOn.const,List.length_range,Nat.mul_one,← Nat.mul_two] at le
  exact (Nat.le_div_iff_mul_le (by decide)).mpr le

/- Double count triples (cut, order, column). Each column contributes
   at least the balanced product at every cut. Each order contributes
   at most half the number of cuts, rounded down, over all columns. -/
theorem Crosses.count {c : Fin m → Word w} (h : Crosses c) (small : ∀ i, weight (c i) ≤ w/2) :
    w * (m * (factorial (w/2) * factorial (w-w/2))) ≤ factorial w * (w/2) := by
  let vs := orders w (List.range w)
  let is := List.finRange m
  let ss := List.range w
  let d := factorial (w/2) * factorial (w-w/2)
  let score := fun s v => is.countP (aligned c v s)
  have lower (s) : m * d ≤ sumOn vs (score s) := by
    have col (i : Fin m) : d ≤ vs.countP (fun v => aligned c v s i) := by
      unfold vs aligned
      rw [orders_count _ _ _ List.length_range (arc_count _ (weight_le _))]
      exact balanced_factorial (small i)
    have z := sumOn.mono (xs := is) (f := fun _ => d)
      (g := fun i => vs.countP (fun v => aligned c v s i)) (fun i _ => col i)
    rw [sumOn.const,show is.length = m from List.length_finRange,
      sumOn.incidence is vs (fun i v => aligned c v s i)] at z
    exact z
  have lo := sumOn.mono (xs := ss) (f := fun _ => m*d) (g := fun s => sumOn vs (score s))
    (fun s _ => lower s)
  have hi := sumOn.mono (xs := vs) (f := fun v => sumOn ss (fun s => score s v))
    (g := fun _ => w/2) (fun v _ => h.cycle small v)
  rw [sumOn.const,show ss.length = w from List.length_range,sumOn.swap] at lo
  rw [sumOn.const,show vs.length = factorial w from orders_length _ List.length_range] at hi
  exact Nat.le_trans lo hi

theorem column_halves (hw : 2 ≤ w) :
    (w-2)/2 + 1 = w/2 ∧ (w-2)/2 + (w+1)/2 = w-1 ∧ w-w/2 = (w+1)/2 := by
  have x : (w-2)/2 + 1 = w/2 := by
    rw [← Nat.add_div_right _ (by decide : 0 < 2),Nat.sub_add_cancel hw]
  have y := halves w
  refine ⟨x,?_,Nat.sub_eq_of_eq_add ((Nat.add_comm ..).trans y).symm⟩
  rw [← x,Nat.add_right_comm] at y
  exact (Nat.sub_eq_of_eq_add y.symm).symm

theorem column_symmetry (hw : 2 ≤ w) :
    binomial (w-1) ((w+1)/2) = binomial (w-1) ((w-2)/2) := by
  have eq := (column_halves hw).2.1
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_pos ((w-2)/2)) (factorial_pos ((w+1)/2)))
  rw [binomial_factorial eq,Nat.mul_comm (factorial _),binomial_factorial ((Nat.add_comm ..).trans eq)]

theorem column_product (hw : 2 ≤ w) :
    w * (binomial (w-1) ((w+1)/2) * (factorial (w/2) * factorial (w-w/2))) =
      factorial w * (w/2) := by
  obtain ⟨x,y,z⟩ := column_halves hw
  have eq := binomial_factorial y
  have pos : 1 ≤ w := Nat.le_trans (by decide : 1 ≤ 2) hw
  have big : factorial w = w * factorial (w-1) := by
    have t := factorial_succ (w-1)
    rwa [Nat.sub_add_cancel pos] at t
  rw [column_symmetry hw,z,← x,factorial_succ,Nat.mul_assoc ((w-2)/2+1),
    Nat.mul_left_comm (binomial ..),eq,Nat.mul_comm ((w-2)/2+1),big,Nat.mul_assoc w]

theorem CoveringArray.columns (h : CoveringArray m w s) (a : 2 ≤ s) (hw : 2 ≤ w) :
    m ≤ binomial (w-1) ((w+1)/2) := by
  obtain ⟨_,u⟩ := h.crosses a
  obtain ⟨_,v,t⟩ := u.orient
  have l := v.count t
  rw [← column_product hw] at l
  have p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hw
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left l p)
    (Nat.mul_pos (factorial_pos _) (factorial_pos _))

/- Attainment. Prepend a common one to distinct equal-weight columns
   on the other rows. Their two supports cannot cover those rows. -/
theorem single_mark (h : m ≤ dimension p + 1) :
    p = blank m ∨ ∃ i x, ∀ j y, p j = some y → j = i ∧ y = x := by
  induction m with
  | zero => exact .inl (funext fun i => Fin.elim0 i)
  | succ m ih =>
    rw [dimension] at h
    cases e : p 0 with
    | none =>
      rw [e] at h
      rcases ih (p := omitFront p) (Nat.le_of_succ_le_succ h) with u|⟨i,x,t⟩
      · exact .inl (by rw [← front_rest p,e,u,blank_succ])
      refine .inr ⟨i.succ,x,fun j y => ?_⟩
      cases j using Fin.cases with
      | zero => rw [e]; exact fun v => by contradiction
      | succ j =>
        intro v
        obtain ⟨eq,a⟩ := t j y v
        exact ⟨congrArg Fin.succ eq,a⟩
    | some x =>
      rw [e] at h
      have u := dimension_full (omitFront p) (Nat.le_of_succ_le_succ h)
      refine .inr ⟨0,x,fun j y v => ?_⟩
      cases j using Fin.cases with
      | zero => exact ⟨rfl,Option.some.inj (v.symm.trans e)⟩
      | succ j =>
        have z : p j.succ = none := congrFun u j
        rw [z] at v
        contradiction

theorem Crosses.array {c : Fin m → Word w} (h : Crosses c) (hw : 0 < w) :
    ∀ p : Face m, m ≤ dimension p + 2 → Hit p (fun r i => c i r) := by
  induction m with
  | zero => exact fun _ _ => ⟨⟨0,hw⟩,fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro p l
    rw [dimension] at l
    cases e : p 0 with
    | none =>
      rw [e] at l
      have g : Crosses (fun i : Fin m => c i.succ) :=
        fun i j x y a => h _ _ x y (fun t => a (Fin.succ_inj.mp t))
      obtain ⟨r,t⟩ := ih g (omitFront p) (Nat.le_of_succ_le_succ l)
      refine ⟨r,fun i => ?_⟩
      cases i using Fin.cases
      · rw [e]; exact fun _ v => by contradiction
      exact t _
    | some x =>
      rw [e] at l
      have tail : ∃ r, c 0 r = x ∧ Matches (omitFront p) (fun i => c i.succ r) := by
        rcases single_mark (p := omitFront p) (Nat.le_of_succ_le_succ l) with u|⟨i,y,t⟩
        · obtain ⟨r,a,_⟩ := h 0 0 x x (fun _ => rfl)
          rw [u]
          exact ⟨r,a,fun _ _ v => by contradiction⟩
        obtain ⟨r,a,b⟩ := h 0 i.succ x y (fun z => (Fin.succ_ne_zero i z.symm).elim)
        refine ⟨r,a,fun j z v => ?_⟩
        obtain ⟨rfl,rfl⟩ := t j z v
        exact b
      obtain ⟨r,a,t⟩ := tail
      refine ⟨r,fun i => ?_⟩
      cases i using Fin.cases
      · exact fun _ v => a.trans (Option.some.inj (e.symm.trans v))
      exact t _

theorem constant_weight (n k : Nat) :
    ∃ c : Fin (binomial n k) → Word n, (∀ i, weight (c i) = k) ∧
      ∀ i j, c i = c j → i = j := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [binomial]
      exact ⟨fun _ => Fin.elim0,fun _ => rfl,fun _ _ _ => Subsingleton.elim ..⟩
    | succ => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨c,t,_⟩ := ih 0
      rw [binomial]
      refine ⟨fun _ => front false (c ⟨0,?_⟩),?_,fun _ _ _ => Subsingleton.elim ..⟩
      · cases n <;> exact Nat.zero_lt_succ _
      exact fun _ => t _
    | succ k =>
      obtain ⟨c,t,u⟩ := ih k
      obtain ⟨d,a,b⟩ := ih (k+1)
      rw [binomial]
      let g := Fin.addCases (motive := fun _ => Word (n+1))
        (fun i => front true (c i)) (fun j => front false (d j))
      refine ⟨g,fun i => ?_,fun i j => ?_⟩
      · cases i using Fin.addCases with
        | left i => rw [show g _ = front true (c i) from Fin.addCases_left i]; exact congrArg Nat.succ (t i)
        | right j => rw [show g _ = front false (d j) from Fin.addCases_right j]; exact a j
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [g,Fin.addCases_left,Fin.addCases_right] <;> intro e
      · exact congrArg (Fin.castAdd _) (u _ _ (congrArg omitFront e))
      · exact (Bool.false_ne_true (congrFun e.symm 0)).elim
      · exact (Bool.false_ne_true (congrFun e 0)).elim
      exact congrArg (Fin.natAdd _) (b _ _ (congrArg omitFront e))

theorem weight_mono {u v : Word n} (h : ∀ i, u i = true → v i = true) :
    weight u ≤ weight v ∧ (weight u = weight v → u = v) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ => funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨l,t⟩ := ih (u := omitFront u) (v := omitFront v) (fun i => h i.succ)
    rw [weight,weight]
    by_cases e : u 0 = v 0
    · rw [e]
      refine ⟨Nat.add_le_add_right l _,fun a => ?_⟩
      have eq := t (Nat.add_right_cancel a)
      exact (front_rest u).symm.trans (by rw [e,eq,front_rest])
    have a := Bool.eq_false_iff.mpr (fun z => e (z.trans (h 0 z).symm))
    have b : v 0 = true := by
      cases z : v 0
      · exact (e (a.trans z.symm)).elim
      rfl
    rw [a,b]
    exact ⟨Nat.le_succ_of_le l,fun z => (Nat.ne_of_lt (Nat.lt_succ_of_le l) z).elim⟩

theorem weight_outside {u v : Word n} (l : weight v ≤ weight u) (ne : u ≠ v) :
    ∃ r, u r = true ∧ v r = false := by
  let test := fun i => u i && !v i
  cases e : (List.finRange n).any test with
  | true =>
    obtain ⟨r,_,t⟩ := List.any_eq_true.mp e
    unfold test at t
    rw [Bool.and_eq_true] at t
    obtain ⟨a,b⟩ := t
    exact ⟨r,a,(Bool.not_eq_true' _).mp b⟩
  | false =>
    have sub (i) (a : u i = true) : v i = true := by
      cases b : v i with
      | true => rfl
      | false =>
        have t : (List.finRange n).any test = true :=
          List.any_eq_true.mpr ⟨i,List.mem_finRange _,by unfold test; rw [a,b]; rfl⟩
        rw [t] at e
        contradiction
    obtain ⟨a,b⟩ := weight_mono sub
    exact (ne (b (Nat.le_antisymm a l))).elim

theorem star_array (lt : k+k < n) (le : m ≤ binomial n k) : CoveringArray m (n+1) 2 := by
  obtain ⟨c,t,u⟩ := constant_weight n k
  let d := fun i : Fin m => c (i.castLE le)
  let g := fun i => front true (d i)
  have diff (i j) (ne : i ≠ j) : ∃ r, d i r = true ∧ d j r = false := by
    apply weight_outside
    · unfold d; rw [t,t]; exact Nat.le_refl _
    intro eq
    have f := congrArg Fin.val (u _ _ eq)
    exact ne (Fin.ext f)
  have h : Crosses g := by
    intro i j x y e
    cases x <;> cases y
    · have l : weight (d j) < weight (fun r => !d i r) := by
        have z : weight (d i) + weight (d j) < weight (d i) + weight (fun r => !d i r) := by
          rw [weight_flip]
          unfold d
          rwa [t,t]
        exact Nat.lt_of_add_lt_add_left z
      obtain ⟨r,a,b⟩ := weight_outside (Nat.le_of_lt l)
        (fun eq => Nat.ne_of_lt l (congrArg weight eq.symm))
      exact ⟨r.succ,(Bool.not_eq_true' _).mp a,b⟩
    · obtain ⟨r,a,b⟩ := diff j i (fun v => Bool.false_ne_true (e v.symm))
      exact ⟨r.succ,b,a⟩
    · obtain ⟨r,a,b⟩ := diff i j (fun v => Bool.false_ne_true (e v).symm)
      exact ⟨r.succ,a,b⟩
    exact ⟨0,rfl,rfl⟩
  exact ⟨_,h.array (Nat.zero_lt_succ _)⟩

theorem array_two_iff (hw : 2 ≤ w) :
    CoveringArray m w 2 ↔ m ≤ binomial (w-1) ((w+1)/2) := by
  refine ⟨fun h => h.columns (Nat.le_refl _) hw,fun l => ?_⟩
  rw [column_symmetry hw] at l
  have e := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hw)
  have t : (w-2)/2 + (w-2)/2 < w-1 := by
    have z : w-2+1 = w-1 := by
      rw [show w-2 = w-1-1 from (Nat.sub_sub w 1 1).symm,
        Nat.sub_add_cancel (Nat.le_sub_of_add_le hw)]
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (half_le _)) z
  exact e ▸ star_array t l

theorem column_values :
    [2,3,4,5,6,7,8,9].map (fun w => binomial (w-1) ((w+1)/2)) = [1,1,3,4,10,15,35,56] := rfl

theorem eventual_revisions (a : 2 ≤ w) (l : binomial (w-1) ((w+1)/2) < m) (k : Nat) :
    Learns m w (k+2) ↔ Learns (m-2) w (k+1) := by
  rw [(revision_exact ..).1,(revision_exact ..).1,array_step]
  constructor
  · rintro ⟨s,_,u,e⟩
    have small : s < 2 := Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt l (u.columns h a))
    exact e.fewer (Nat.sub_le_sub_left small _)
  exact fun t => ⟨1,Nat.lt_of_le_of_lt (Nat.zero_le _) l,array_one m a,t⟩

end OathKernel
