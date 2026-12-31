import OathKernel.Request

/- Local rule checking and direct, proof-relevant dependency accounting. -/
namespace OathKernel

set_option backward.match.sparseCases false

abbrev Facts := Array Fact

def infer (t : Table) (g : Grants) (u : Plugs) (f : Facts) (r : Row) : Option Fact :=
  if r.op = 32 then
    match g[r.e]? with
    | none => none
    | some a =>
      if hd t r.a = .top ∧ r.b = a.statement ∧ r.c = 0 ∧ r.d = 0 ∧ r.f = 0
      then some ⟨r.a, r.b, single r.e⟩ else none
  else if r.op < 48 then
    if r.c = 0 ∧ r.d = 0 ∧ r.f = 0 ∧ nullary t u r = true
    then some ⟨r.a, r.b, 0⟩ else none
  else
    match f[r.c]? with
    | none => none
    | some p =>
      if r.op < 64 then
        if r.d = 0 ∧ unary t u r p = true then some ⟨r.a, r.b, p.used⟩ else none
      else match f[r.d]? with
      | none => none
      | some q =>
        if r.op = 70 then
          if inductionTest t u r p q then some ⟨p.a, r.b, union p.used q.used⟩ else none
        else if binary t u r p q then some ⟨r.a, r.b, union p.used q.used⟩ else none

def inScope (g : Grants) (s : Nat) := ∀ i, hit s i = true → i < g.size

structure Justified (d : Den) (g : Grants) (f : Fact) : Prop where
  size : f.used < 2 ^ 64
  authorized : inScope g f.used
  derivation : Requires d g f.used → f.holds d

def Ledger (d : Den) (g : Grants) (f : Facts) := ∀ p ∈ f, Justified d g p

variable {ω : Relations} {t : Table} {u : Plugs} {d : Den} {r : Row} {p q : Fact}
  {g : Grants} {f : Facts} {a b k : Nat}

theorem Ledger.get (l : Ledger d g f) (h : f[k]? = some p) : Justified d g p :=
  l p (Array.mem_of_getElem? h)

theorem union_requires (x y : Nat) :
    Requires d g (union x y) ↔ Requires d g x ∧ Requires d g y := by
  constructor
  · intro h
    exact ⟨fun i a e => h i a (by simp [hit_union, e]), fun i a e => h i a (by simp [hit_union, e])⟩
  · intro h i a e
    rw [hit_union, Bool.or_eq_true] at e
    exact e.elim (h.1 i a) (h.2 i a)

theorem Justified.join (x : Justified d g p) (y : Justified d g q)
    (h : p.holds d → q.holds d → Entails d a b) :
    Justified d g ⟨a, b, union p.used q.used⟩ := by
  refine ⟨union_lt x.size y.size, ?_, ?_⟩
  · intro j e
    simp only [hit_union, Bool.or_eq_true] at e
    exact e.elim (x.authorized j) (y.authorized j)
  · intro req
    obtain ⟨l, k⟩ := (union_requires _ _).mp req
    exact h (x.derivation l) (y.derivation k)

theorem infer_sound (m : Model ω t d) (size : g.size ≤ 64)
    (c : Correct u d) (l : Ledger d g f) (h : infer t g u f r = some p) : Justified d g p := by
  unfold infer at h
  split at h
  · split at h
    · contradiction
    next item eq =>
      split at h
      next ok =>
        cases h
        obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp eq
        have bound := Nat.lt_of_lt_of_le lt size
        refine ⟨bits_lt .., ?_, ?_⟩
        · intro i e
          simp only [hit_single bound, decide_eq_true_eq] at e
          exact e ▸ lt
        · intro req ρ _
          rw [ok.2.1]
          exact req _ _ (by simp only [hit_single bound, decide_eq_true_eq]) eq ρ
      contradiction
  split at h
  · split at h
    next ok =>
      cases h
      exact ⟨show 0 < 2 ^ 64 by decide, fun j e => False.elim (by simp only [hit_zero] at e; contradiction),
        fun _ => nullary_sound m c ok.2.2.2⟩
    contradiction
  split at h
  · contradiction
  next x hx =>
    have j := l.get hx
    split at h
    · split at h
      next ok =>
        cases h
        exact ⟨j.size, j.authorized, fun req => unary_sound m c (j.derivation req) ok.2⟩
      contradiction
    split at h
    · contradiction
    next y hy =>
      split at h
      · split at h
        next ok =>
          cases h
          exact j.join (l.get hy) (fun u v => induction_sound m c u v ok)
        contradiction
      split at h
      next ok =>
        cases h
        exact j.join (l.get hy) (fun u v => binary_sound m c u v ok)
      contradiction

/- Independent description of paths: a named leaf, no leaf, one child
   or the disjunction of the two earlier path predicates. -/
abbrev Paths := Array (Nat → Prop)
def follows (f : Paths) (j k : Nat) := ∃ x, f[j]? = some x ∧ x k

def parents (f : Paths) (r : Row) (k : Nat) : Prop :=
  if r.op = 32 then r.e = k
  else if r.op < 48 then False
  else if r.op < 64 then follows f r.c k
  else follows f r.c k ∨ follows f r.d k

def Tracks (f : Facts) (w : Paths) := f.size = w.size ∧
  ∀ i p, f[i]? = some p → ∀ k, hit p.used k = true ↔ follows w i k

theorem infer_exact {w : Paths} (size : g.size ≤ 64) (tr : Tracks f w)
    (h : infer t g u f r = some p) (i : Nat) :
    hit p.used i = true ↔ parents w r i := by
  unfold infer at h
  unfold parents
  split at h
  next eq =>
    rw [ite_eq_left eq]
    split at h
    · contradiction
    next a b =>
      split at h
      · cases h
        obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp b
        have bound := Nat.lt_of_lt_of_le lt size
        simp only [hit_single bound, decide_eq_true_eq]
      contradiction
  next neq =>
    rw [ite_eq_right neq]
    split at h
    next lt =>
      split at h
      · cases h; simp [lt, hit_zero]
      contradiction
    next nlt =>
      rw [ite_eq_right nlt]
      split at h
      · contradiction
      next x hx =>
        split at h
        next lt =>
          split at h
          · cases h; rw [ite_eq_left lt]; exact tr.2 _ _ hx i
          contradiction
        next ge =>
          rw [ite_eq_right ge]
          split at h
          · contradiction
          next y hy =>
            split at h <;> split at h <;> try contradiction
            all_goals
              cases h
              simp only [hit_union, Bool.or_eq_true, tr.2 _ _ hx i, tr.2 _ _ hy i]

end OathKernel
