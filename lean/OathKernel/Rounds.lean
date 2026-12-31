import OathKernel.Visits

/- Matching construction. In a composition F(G(p)) the body of the
   first quantifier of F keeps a proposed service. Its compatibility
   condition releases that quantifier before calling G. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def Bounded {A : Type} (s : A → Scope) (d k m : Nat) (F : A → Predicate) :=
  ∃ c, visits d c ≤ m ∧ ∀ z x, evaluate true c k (s z) x ↔ F z x

variable {A : Type} {s : A → Scope} {d i k m n : Nat} {F G : A → Predicate}
  {P Q : Operator} {f : Tree → Tree}

theorem trim_visits (i d : Nat) (c : Tree) (free : i = 0 ∨ d ≠ 0) :
    visits d (trim i c) = 0 := by
  induction c using classify.induct generalizing i d with
  | case1 | case2 => rfl
  | case3 op x y ih₁ ih₂ =>
    rw [trim]
    split
    · rfl
    next e =>
      have not7 : op ≠ key 7 := fun h => e (.inl h)
      split
      next eq =>
        have nz := free.resolve_left (fun h => e (.inr ⟨eq,h⟩))
        rw [visits,ite_eq_left eq,ite_eq_right nz,ih₁ _ _ (.inr (Nat.succ_ne_zero _))]
      next not6 =>
        split
        next eq =>
          rw [visits,ite_eq_right not6,ite_eq_right not7,ite_eq_left eq,ih₂ _ _ free]
        next not5 =>
          rw [visits,ite_eq_right not6,ite_eq_right not7,ite_eq_right not5,
            ih₁ _ _ free,ih₂ _ _ free,Nat.max_self]

theorem Bounded.use (p : Describes i P) (fit : i ≤ k) (free : i = 0 ∨ d ≠ 0) :
    Bounded s d k m (fun z => P (s z).current) := by
  obtain ⟨a,h⟩ := p
  exact ⟨trim i a,by rw [trim_visits i d a free]; exact Nat.zero_le _,
    fun z x => by rw [trim_exact _ _ _ fit]; exact h _ _⟩

theorem Bounded.more (h : Bounded s d k m F) (le : m ≤ n) : Bounded s d k n F := by
  obtain ⟨c,u,v⟩ := h
  exact ⟨c,Nat.le_trans u le,v⟩

theorem Bounded.congr (h : Bounded s d k m F) (e : ∀ z x, F z x ↔ G z x) :
    Bounded s d k m G := by
  obtain ⟨c,u,v⟩ := h
  exact ⟨c,u,fun z x => (v z x).trans (e z x)⟩

theorem Bounded.bot : Bounded s d k m (fun _ _ => False) :=
  ⟨.nil,Nat.zero_le _,fun _ _ => .rfl⟩

theorem Bounded.tag (a c : Tree) : Bounded s d k m (fun _ _ => a = c) :=
  .use (Describes.eq (.constant a) (.constant c)) (Nat.zero_le _) (.inl rfl)

theorem Bounded.equal : Bounded s d k m (fun _ x => x.left = x.right) :=
  .use Describes.equal (Nat.zero_le _) (.inl rfl)

theorem Bounded.and (p : Bounded s d k m F) (q : Bounded s d k m G) :
    Bounded s d k m (fun z x => F z x ∧ G z x) := by
  obtain ⟨a,u,e⟩ := p
  obtain ⟨b,v,g⟩ := q
  refine ⟨node 0 a b,Nat.max_le.mpr ⟨u,v⟩,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e,g]

theorem Bounded.or (p : Bounded s d k m F) (q : Bounded s d k m G) :
    Bounded s d k m (fun z x => F z x ∨ G z x) := by
  obtain ⟨a,u,e⟩ := p
  obtain ⟨b,v,g⟩ := q
  refine ⟨node 1 a b,Nat.max_le.mpr ⟨u,v⟩,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e,g]

theorem Bounded.imp (p : Bounded s d k m F) (q : Bounded s d k m G) :
    Bounded s d k m (fun z x => F z x → G z x) := by
  obtain ⟨a,u,e⟩ := p
  obtain ⟨b,v,g⟩ := q
  refine ⟨node 2 a b,Nat.max_le.mpr ⟨u,v⟩,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e,g]

theorem Bounded.iff (p : Bounded s d k m F) (q : Bounded s d k m G) :
    Bounded s d k m (fun z x => F z x ↔ G z x) :=
  ((p.imp q).and (q.imp p)).congr (fun _ _ => iff_iff_implies_and_implies.symm)

theorem Bounded.all (p : Bounded s d k m F) :
    Bounded s d k m (fun z x => ∀ y, F z (.fork y x)) := by
  obtain ⟨a,u,e⟩ := p
  refine ⟨node 3 a .nil,Nat.max_le.mpr ⟨u,Nat.zero_le _⟩,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e]

theorem Bounded.ex (p : Bounded s d k m F) :
    Bounded s d k m (fun z x => ∃ y, F z (.fork y x)) := by
  obtain ⟨a,u,e⟩ := p
  refine ⟨node 4 a .nil,Nat.max_le.mpr ⟨u,Nat.zero_le _⟩,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e]

theorem Bounded.pull (p : Bounded s d k m F) (q : Routed f) :
    Bounded s d k m (fun z x => F z (f x)) := by
  obtain ⟨a,u,e⟩ := p
  obtain ⟨b,h⟩ := q
  refine ⟨node 5 b a,u,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e,h]

theorem Bounded.back (p : Bounded s 0 (k+1) m F) :
    Bounded (deepScope true s) 1 k m (fun z => F z.old) := by
  obtain ⟨a,u,e⟩ := p
  refine ⟨node 7 a .nil,u,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,e,deepScope,Scope.enter,leaveAt]

theorem Bounded.enter {B : A → Predicate → Predicate}
    (p : Bounded (deepScope true s) 1 k m (fun z => B z.old (first z.full))) :
    Bounded s 0 (k+1) (m+1) (fun z x => ∃ q, B z q x) := by
  obtain ⟨a,u,e⟩ := p
  refine ⟨node 6 a .nil,Nat.succ_le_succ u,fun z x => ?_⟩
  simp [node,evaluate,combine,binaryCase,key,enterAt]
  exact ⟨fun ⟨q,h,b⟩ => ⟨_,(e ⟨z,q,h⟩ x).mp b⟩,fun ⟨q,b⟩ =>
    ⟨packPred q (s z).current,fun _ => .rfl,
      (e ⟨z,packPred q (s z).current,fun _ => .rfl⟩ x).mpr b⟩⟩

theorem visit_lower (p : visitClass k m Q) (a : Tree) :
    Bounded baseScope 0 (k+1) (m+1) (fun z => lowerAt (k+1) (Q z) a) := by
  have old : Bounded baseScope 0 (k+1) m Q := p
  have test : Bounded (deepScope true baseScope) 1 k m (fun z => rest (first z.full)) :=
    .use (Describes.read.pull (Routed.nil.pair ((Routed.constant (key 1)).pair .input)))
      (Nat.zero_le _) (.inl rfl)
  have e : Bounded (deepScope true baseScope) 1 k m
      (fun z _ => Extends (Q z.old) (first z.full)) :=
    ((test.pull Routed.input.left).iff (old.back.pull Routed.input.left)).all
  have sub : Describes k (fun p => truth k p a) := ⟨a,fun _ _ => .rfl⟩
  have child : Bounded (deepScope true baseScope) 1 k m
      (fun z => truth k (first z.full) a) :=
    Bounded.use (sub.pre (Describes.read.pull (Routed.nil.pair .input)))
      (Nat.le_refl _) (.inr (Nat.succ_ne_zero _))
  exact Bounded.enter (B := fun z q x => Extends (Q z) q ∧ truth k q a x) (e.and child)

theorem visit_substitute (p : Describes (k+1) P) (q : visitClass k m Q) :
    visitClass k (m+1) (P ∘ Q) := by
  obtain ⟨c,e⟩ := p
  change Bounded baseScope 0 (k+1) (m+1) (P ∘ Q)
  apply Bounded.congr (F := fun z => truth (k+1) (Q z) c) _ (fun _ _ => e _ _)
  clear e
  have tag (a b : Tree) := Bounded.tag (d := 0) (k := k+1) (m := m+1) (s := baseScope) a b
  induction c using classify.induct with
  | case1 => simpa only [truth_eq,classify] using
      (Bounded.bot (s := baseScope) (d := 0) (k := k+1) (m := m+1))
  | case2 op =>
    have old : Bounded baseScope 0 (k+1) m Q := q
    apply (((tag op (key 0)).and .equal).or
      ((tag op (key 1)).and (old.more (Nat.le_succ _)))).congr
    intro z x; rw [truth_eq]; rfl
  | case3 op a d ih₁ ih₂ =>
    have t (i : Nat) := tag op (key i)
    have out := ((t 0).and (ih₁.and ih₂)).or (((t 1).and (ih₁.or ih₂)).or
      (((t 2).and (ih₁.imp ih₂)).or (((t 3).and ih₁.all).or (((t 4).and ih₁.ex).or
        (((t 5).and (ih₂.pull ⟨a,fun _ => rfl⟩)).or ((t 6).and (visit_lower q a)))))))
    apply out.congr
    intro z u; simp only [truth_eq]; rfl

theorem visits_exact (k m : Nat) (F : Operator) :
    visitClass k m F ↔ Level (rounds k m) F := by
  refine ⟨visits_upper,?_⟩
  induction m generalizing F with
  | zero =>
    intro h
    exact Bounded.use (s := baseScope) (d := 0) (k := k+1) (m := 0) (Level.zero.mp h)
      (Nat.zero_le _) (.inl rfl)
  | succ m ih =>
    intro h
    obtain ⟨_,_,p,q,rfl⟩ := (factor_stage k (rounds k m) F).mp h
    exact visit_substitute p (ih _ q)

theorem height_union (k : Nat) (F : Operator) :
    Height (k+1) F ↔ ∃ m, Level (rounds k m) F := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,(visits_exact ..).mp ⟨c,Nat.le_refl _,h⟩⟩
  rintro ⟨m,h⟩
  obtain ⟨c,_,e⟩ := (visits_exact ..).mpr h
  exact ⟨c,e⟩

end OathKernel
