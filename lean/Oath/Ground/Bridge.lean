import Std

/- The target chooses each edge, including the schedule and any replies.
   The source may take a different number of steps for each such choice. -/
namespace Oath.Ground

variable {T S U : Type} {a : T → T → Prop} {b : S → S → Prop} {c : U → U → Prop}
  {t : T} {s : S} {n : Nat}

inductive Path (r : T → T → Prop) (x : T) : Nat → T → Prop where
  | nil : Path r x 0 x
  | more : Path r x k y → r y z → Path r x (k+1) z

theorem join {m : Nat} {u v : T} (p : Path a t n u) (q : Path a u m v) :
    Path a t (n+m) v := by
  induction q with
  | nil => exact p
  | more _ e ih => exact .more ih e

theorem first {u : T} (p : Path a t n u) :
    (n = 0 ∧ t = u) ∨ ∃ v m, a t v ∧ Path a v m u := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | more _ e ih =>
    right
    rcases ih with ⟨_,rfl⟩ | ⟨v,m,f,q⟩
    · exact ⟨_,0,e,.nil⟩
    · exact ⟨v,m+1,f,.more q e⟩

structure Link (a : T → T → Prop) (b : S → S → Prop) where
  rel : T → S → Prop
  rank : T → S → Nat
  next : ∀ {x y i}, rel x i → a x y →
    ∃ m j, Path b i m j ∧ rel y j ∧ (m = 0 → rank y j < rank x i)

theorem track (l : Link a b) {u : T} (h : l.rel t s) (p : Path a t n u) :
    ∃ m j, Path b s m j ∧ l.rel u j ∧ (m = 0 → n + l.rank u j ≤ l.rank t s) := by
  induction p with
  | nil => exact ⟨0,s,.nil,h,fun _ => Nat.zero_add _ ▸ Nat.le_refl _⟩
  | more _ e ih =>
    obtain ⟨m,i,v,r,d⟩ := ih
    obtain ⟨k,j,w,r',drop⟩ := l.next r e
    refine ⟨m+k,j,join v w,r',?_⟩
    intro zero
    obtain ⟨z,z'⟩ := Nat.add_eq_zero_iff.mp zero
    rw [Nat.succ_add, ← Nat.add_succ]
    exact Nat.le_trans (Nat.add_le_add_left (drop z') _) (d z)

theorem progress (l : Link a b) {u : T} (h : l.rel t s)
    (p : Path a t (l.rank t s + 1) u) :
    ∃ m j, Path b s (m+1) j ∧ l.rel u j := by
  obtain ⟨m,j,w,r,d⟩ := track l h p
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right _ _) (d rfl)))
  | succ k => exact ⟨k,j,w,r⟩

/-- The observation can include the entire trace and the exit reason.
    A source epilogue may still need to run after the target stops. -/
theorem reflect {O : Type} (l : Link a b) (out : T → O → Prop) (src : S → O → Prop)
    (finish : ∀ {x i o}, l.rel x i → out x o → ∃ k j, Path b i k j ∧ src j o)
    {u : T} {o : O} (h : l.rel t s) (p : Path a t n u) (stop : out u o) :
    ∃ k j, Path b s k j ∧ src j o := by
  obtain ⟨_,_,w,g,_⟩ := track l h p
  obtain ⟨_,_,q,e⟩ := finish g stop
  exact ⟨_,_,join w q,e⟩

/-- Keep the middle state as a witness. If no source step occurs, either
    the inner rank falls or it stays fixed and the outer rank falls. -/
theorem twoRanks (l : Link a b) (k : Link b c) {u : U} {v : T}
    (h : l.rel t s) (g : k.rel s u) (e : a t v) :
    ∃ m i j, Path c u m j ∧ l.rel v i ∧ k.rel i j ∧
      (m = 0 → k.rank i j < k.rank s u ∨
        (k.rank i j = k.rank s u ∧ l.rank v i < l.rank t s)) := by
  obtain ⟨n,i,w,r,d⟩ := l.next h e
  obtain ⟨m,j,p,f,q⟩ := track k g w
  refine ⟨m,i,j,p,r,f,?_⟩
  intro z
  cases n with
  | zero =>
    cases w
    cases z
    cases p
    exact .inr ⟨rfl,d rfl⟩
  | succ n =>
    specialize q z
    rw [Nat.succ_add] at q
    exact .inl (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left _ _)) q)

/- An infinite execution needs a consistent sequence of choices. Supply
   the actual segments as data. Each new segment extends the same prefix. -/
inductive Steps (r : S → S → Prop) (start : S) : S → Type where
  | nil : Steps r start start
  | more : Steps r start i → r i j → Steps r start j

namespace Steps

variable {i j : S}

def length : {i : S} → Steps b s i → Nat
  | _, .nil => 0
  | _, .more w _ => w.length + 1

def append (p : Steps b s i) : {j : S} → Steps b i j → Steps b s j
  | _, .nil => p
  | _, .more q e => .more (append p q) e

def get : {i : S} → Steps b s i → Nat → S
  | _, .nil, _ => s
  | y, .more w _, k => if k ≤ w.length then w.get k else y

theorem path (p : Steps b s i) : Path b s p.length i := by
  induction p with
  | nil => exact .nil
  | more _ e ih => exact .more ih e

theorem last (p : Steps b s i) : p.get p.length = i := by
  cases p with
  | nil => rfl
  | more w _ => exact ite_eq_right (Nat.not_succ_le_self w.length)

theorem edge (p : Steps b s i) (h : n < p.length) : b (p.get n) (p.get (n+1)) := by
  induction p with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | more w e ih =>
    have le := Nat.le_of_lt_succ h
    rw [get, get, ite_eq_left le]
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [ite_eq_right (Nat.not_succ_le_self _), w.last]
      exact e
    · rw [ite_eq_left (show n+1 ≤ w.length from lt)]
      exact ih lt

theorem extend (p : Steps b s i) (q : Steps b i j) :
    (p.append q).length = p.length + q.length ∧
    ∀ k, k ≤ p.length → (p.append q).get k = p.get k := by
  induction q with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | more w _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    intro k h
    have le : k ≤ (p.append w).length := ih.1.symm ▸ Nat.le_trans h (Nat.le_add_right _ _)
    rw [append, get, ite_eq_left le]
    exact ih.2 k h

end Steps

def Matcher (a : T → T → Prop) (b : S → S → Prop) (rel : T → S → Prop) (rank : T → S → Nat) :=
  ∀ {x y i}, rel x i → a x y →
    Σ j, {w : Steps b i j // rel y j ∧ (w.length = 0 → rank y j < rank x i)}

def Link.ofMatcher {rel : T → S → Prop} {rank : T → S → Nat} (step : Matcher a b rel rank) :
    Link a b where
  rel := rel
  rank := rank
  next h e := by
    obtain ⟨j,w,r,d⟩ := step h e
    exact ⟨w.length,j,w.path,r,d⟩

/-- `cut n` locates the source state matching target step count `n`.
    Repeated cuts are allowed, but every source index is eventually covered. -/
structure Correspondence {E : Type} (l : Link a b) (target : T → List E) (source : S → List E)
    (run : Nat → T) (src : Nat → S) (cut : Nat → Nat) : Prop where
  zero : cut 0 = 0
  mono : ∀ n, cut n ≤ cut (n+1)
  cofinal : ∀ k, ∃ n, k ≤ cut n
  related : ∀ n, l.rel (run n) (src (cut n))
  trace : ∀ n, target (run n) = source (src (cut n))

theorem forever {E : Type} (l : Link a b) (step : Matcher a b l.rel l.rank)
    (target : T → List E) (source : S → List E)
    (observe : ∀ {x i}, l.rel x i → target x = source i)
    (run : Nat → T) (start : l.rel (run 0) s) (edges : ∀ n, a (run n) (run (n+1))) :
    ∃ (src : Nat → S) (cut : Nat → Nat), src 0 = s ∧ (∀ k, b (src k) (src (k+1))) ∧
      Correspondence l target source run src cut := by
  let At := fun n => Σ i, {_w : Steps b s i // l.rel (run n) i}
  let walk : (n : Nat) → At n := Nat.rec (motive := At) ⟨s,.nil,start⟩ fun n p =>
    let m := step p.2.property (edges n)
    ⟨m.1,p.2.val.append m.2.val,m.2.property.1⟩
  let path := fun n => (walk n).2.val
  let cut := fun n => (path n).length
  let rank := fun n => l.rank (run n) (walk n).1
  have next (n : Nat) : cut n ≤ cut (n+1) ∧ (cut (n+1) = cut n → rank (n+1) < rank n) ∧
      ∀ k, k ≤ cut n → (path (n+1)).get k = (path n).get k := by
    let m := step (walk n).2.property (edges n)
    have ext := (path n).extend m.2.val
    have len : cut (n+1) = cut n + m.2.val.length := ext.1
    refine ⟨len.symm ▸ Nat.le_add_right _ _,fun h => m.2.property.2 ?_,ext.2⟩
    exact Nat.add_left_cancel (len.symm.trans h)
  have stable {n m : Nat} (le : n ≤ m) : cut n ≤ cut m ∧
      ∀ k, k ≤ cut n → (path m).get k = (path n).get k := by
    induction le with
    | refl => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    | @step i _ ih =>
      exact ⟨Nat.le_trans ih.1 (next i).1,fun k h =>
        ((next i).2.2 k (Nat.le_trans h ih.1)).trans (ih.2 k h)⟩
  -- Compute a bound for each lookup by skipping at most rank + 1 edges.
  have grow (n : Nat) : cut n < cut (n + (rank n + 1)) := by
    have bound (d : Nat) (eq : cut (n+d) = cut n) : d + rank (n+d) ≤ rank n := by
      induction d with
      | zero => exact Nat.zero_add _ ▸ Nat.le_refl _
      | succ d ih =>
        have same := Nat.le_antisymm (Nat.le_trans (next (n+d)).1 (Nat.le_of_eq eq))
          (stable (Nat.le_add_right n d)).1
        have drop := (next (n+d)).2.1 (eq.trans same.symm)
        rw [Nat.succ_add, ← Nat.add_succ]
        exact Nat.le_trans (Nat.add_le_add_left drop _) (ih same)
    apply Nat.lt_of_le_of_ne (stable (Nat.le_add_right n (rank n + 1))).1
    intro eq
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right _ _) (bound _ eq.symm))
  let index : Nat → Nat := Nat.rec 0 fun _ n => n + (rank n + 1)
  have covered (k : Nat) : k ≤ cut (index k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (grow (index k))
  let src := fun k => (path (index k)).get k
  have read (k n : Nat) (h : k ≤ cut n) : src k = (path n).get k := by
    rcases Nat.le_total n (index k) with le | le
    · exact (stable le).2 k h
    · exact ((stable le).2 k (covered k)).symm
  have rel (n : Nat) : l.rel (run n) (src (cut n)) := by
    rw [read _ n (Nat.le_refl _), show (path n).get (cut n) = _ from (path n).last]
    exact (walk n).2.property
  refine ⟨src,cut,rfl,?_,rfl,fun n => (next n).1,fun k => ⟨_,covered k⟩,rel,
    fun n => observe (rel n)⟩
  intro k
  rw [read k (index (k+1)) (Nat.le_of_lt (covered (k+1)))]
  exact (path _).edge (covered (k+1))

end Oath.Ground
