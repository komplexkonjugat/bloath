import OathKernel.Contexts

/- The next level may refer back to its caller's table. The resulting
   equations are neither positive nor stratified by binder count. All
   demand for the caller is confined to proper subformulas. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def Laws (p h r : Predicate) (l : Tree → Predicate) :=
  ¬r .nil ∧
  (∀ x, ¬query r .nil x) ∧
  (∀ op x, query r (.fork op .nil) x ↔ leafCase p op x) ∧
  (∀ a b op x, query r (.fork op (.fork a b)) x ↔
    combine op a (query r a) (query r b) (l a) (query h a) x)

def Equations (back : Bool) : Nat → Predicate → Predicate → Predicate → Prop
  | 0, p, h, r => Laws p h r (fun _ => zeroPred)
  | k+1, p, h, r => Laws p h r (fun a x =>
    ∃ q t, Extends p q ∧ Equations back k q (parent back r) t ∧ query t a x)

def Suffix (f g : Predicate) : Tree → Prop
  | .nil => query f .nil = query g .nil
  | .fork op .nil => query f (.fork op .nil) = query g (.fork op .nil)
  | .fork op (.fork a b) =>
    query f (.fork op (.fork a b)) = query g (.fork op (.fork a b)) ∧ Suffix f g a ∧ Suffix f g b

variable {b : Bool} {k : Nat} {s : Scope} {p h j r t : Predicate}
  {l m : Tree → Predicate} {c : Tree}

theorem Suffix.local (same : Suffix r t c) : query r c = query t c := by
  cases c using classify.induct with
  | case1 => exact same
  | case2 => exact same
  | case3 => exact same.1

theorem Suffix.refl (p : Predicate) (c : Tree) : Suffix p p c := by
  induction c using classify.induct with
  | case1 | case2 => exact Eq.refl _
  | case3 _ _ _ a d => exact ⟨Eq.refl _, a, d⟩

theorem Suffix.parent_eq (same : Suffix r t c) (b : Bool) :
    Suffix (parent b r) (parent b t) c := by
  cases b
  · exact Suffix.refl _ _
  exact same

theorem Laws.local (left : Laws p h r l) (right : Laws p j t m)
    (lower : ∀ a, Suffix r t a → l a = m a) (agree : Suffix h j c) : Suffix r t c := by
  induction c using classify.induct with
  | case1 =>
    exact funext fun x => propext ⟨fun a => (left.2.1 x a).elim, fun a => (right.2.1 x a).elim⟩
  | case2 op =>
    exact funext fun x => propext ((left.2.2.1 op x).trans (right.2.2.1 op x).symm)
  | case3 op a d ih₁ ih₂ =>
    have a₁ := ih₁ agree.2.1
    have a₂ := ih₂ agree.2.2
    refine ⟨?_, a₁, a₂⟩
    funext x
    apply propext
    rw [left.2.2.2, right.2.2.2, a₁.local, a₂.local, lower a a₁, agree.2.1.local]

def Solves (b : Bool) (k : Nat) := ∀ s : Scope,
  Equations b k s.current (outer b k s) (answers b k s)

def Locality (b : Bool) (k : Nat) := ∀ {p h j r t : Predicate},
  Equations b k p h r → Equations b k p j t → ∀ {c}, Suffix h j c → Suffix r t c

theorem fixed_laws (back : Bool) (n : Nat) (u : Scope) :
    Laws u.current (outer back n u) (answers back n u)
      (fun a => enterAt back (evaluate back a) n u) := by
  refine ⟨id, fun _ => id, fun _ _ => .rfl, fun a d op x => ?_⟩
  change evaluate back (.fork op (.fork a d)) n u x ↔ _
  rw [evaluate, leave_outer]
  rfl

theorem has_table (existsEq : Solves b k) (p h : Predicate) :
    ∃ r, Equations b k p h r := ⟨_, existsEq (.root p h)⟩

theorem no_junk (a : Equations b k p h r) : ¬r .nil := by
  cases k <;> exact a.1

theorem unique_table (locality : Locality b k)
    (a : Equations b k p h r) (d : Equations b k p h t) : r = t := by
  funext u
  cases u with
  | nil => exact propext ⟨fun f => (no_junk a f).elim, fun f => (no_junk d f).elim⟩
  | fork c x => exact congrFun (locality a d (Suffix.refl h c)).local x

theorem next_solution (existsEq : Solves b k) (locality : Locality b k) : Solves b (k+1) := by
  intro u
  rw [Equations]
  have e : (fun a x => ∃ q t, Extends u.current q ∧
      Equations b k q (parent b (answers b (k+1) u)) t ∧ query t a x) =
      fun a => enterAt b (evaluate b a) (k+1) u := by
    funext a x
    have next (q : Predicate) : Equations b k q (parent b (answers b (k+1) u))
        (answers b k (u.enter b q)) := by
      have h := existsEq (u.enter b q)
      rw [outer_enter, enter_current] at h
      exact h
    apply propext
    constructor
    · rintro ⟨q, t, ext, l, hit⟩
      rw [unique_table locality l (next q)] at hit
      exact ⟨q, ext, hit⟩
    · rintro ⟨q, ext, hit⟩
      exact ⟨q, _, ext, next q, hit⟩
  rw [e]
  exact fixed_laws _ _ _

theorem next_locality (existsEq : Solves b k) (locality : Locality b k) :
    Locality b (k+1) := by
  intro p h j r t a d c agree
  rw [Equations] at a d
  refine a.local d ?_ agree
  intro u ok
  funext x
  apply propext
  constructor
  · rintro ⟨q, s, ext, eqn, hit⟩
    obtain ⟨v, e⟩ := has_table existsEq q (parent b t)
    refine ⟨q, v, ext, e, ?_⟩
    rwa [← (locality eqn e (ok.parent_eq b)).local]
  · rintro ⟨q, s, ext, eqn, hit⟩
    obtain ⟨v, e⟩ := has_table existsEq q (parent b r)
    refine ⟨q, v, ext, e, ?_⟩
    rwa [(locality e eqn (ok.parent_eq b)).local]

theorem solve_local (b : Bool) (k : Nat) : Solves b k ∧ Locality b k := by
  induction k with
  | zero =>
    refine ⟨fun u => fixed_laws b 0 u, ?_⟩
    intro p h j r t a d c agree
    rw [Equations] at a d
    exact a.local d (fun _ _ => rfl) agree
  | succ k ih => exact ⟨next_solution ih.1 ih.2, next_locality ih.1 ih.2⟩

theorem equations_iff (b : Bool) (k : Nat) (p h r : Predicate) :
    Equations b k p h r ↔ r = answers b k (.root p h) := by
  have sol := solve_local b k
  have ok : Equations b k p h (answers b k (.root p h)) := sol.1 (.root p h)
  exact ⟨fun f => unique_table sol.2 f ok, fun g => g.symm ▸ ok⟩

def inputLaw (b : Bool) (k : Nat) (p r : Predicate) (x : Tree) :=
  Equations b k p zeroPred r ∧ query r x x

def outputLaw (b : Bool) (k : Nat) (p t : Predicate) (x : Tree) :=
  Equations b k p zeroPred t → query t x x

def Between (b : Bool) (k : Nat) (p i : Predicate) :=
  (∀ r x, inputLaw b k p r x → i x) ∧ (∀ t x, i x → outputLaw b k p t x)

theorem direct_link (b : Bool) (k : Nat) (p r t : Predicate) (x : Tree) :
    inputLaw b k p r x → outputLaw b k p t x := by
  rintro ⟨a, h⟩ d
  rwa [← unique_table (solve_local b k).2 a d]

theorem forced_summary (b : Bool) (k : Nat) (p i : Predicate) :
    Between b k p i ↔ i = publicQuery b k p := by
  let t := answers b k (.root p zeroPred)
  have ok := (equations_iff b k p zeroPred t).mpr rfl
  constructor
  · intro l
    exact funext fun x => propext ⟨fun h => l.2 t x h ok, fun h => l.1 t x ⟨ok,h⟩⟩
  · rintro rfl
    exact ⟨fun r x h => direct_link b k p r t x h ok,
      fun r x h => direct_link b k p t r x ⟨ok,h⟩⟩

theorem projected_query (b : Bool) (k : Nat) (p : Predicate) (c x : Tree) :
    (∃ r, Equations b k p zeroPred r ∧ query r c x) ↔ rootEval b k p c x := by
  constructor
  · rintro ⟨r, ok, h⟩
    rw [(equations_iff ..).mp ok] at h
    exact h
  · exact fun h => ⟨_, (equations_iff ..).mpr rfl, h⟩

end OathKernel
