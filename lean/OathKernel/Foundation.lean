import OathKernel.Tree
import OathKernel.Masks

namespace OathKernel

set_option backward.match.sparseCases false

structure Row where
  op : Nat
  a : Nat := 0
  b : Nat := 0
  c : Nat := 0
  d : Nat := 0
  e : Nat := 0
  f : Nat := 0
  deriving DecidableEq

inductive Head where
  | bad
  | nil
  | var (i : Nat)
  | fork (x y : Nat)
  | left (x : Nat)
  | right (x : Nat)
  | sel (x y z : Nat)
  | fold (x z s i : Nat)
  | top
  | bot
  | eq (x y : Nat)
  | conj (p q : Nat)
  | disj (p q : Nat)
  | imp (p q : Nat)
  | all (p i : Nat)
  | ex (p i : Nat)
  | atom (x k : Nat)
  | probe (x k : Nat)
  | hide (p k : Nat)
  deriving DecidableEq

structure Cell where
  head : Head
  vars : Nat
  rels : Nat

abbrev Table := Array Cell

def peek (t : Table) (i : Nat) : Cell := t[i]?.getD ⟨.bad, 0, 0⟩
def hd (t : Table) (i : Nat) : Head := (peek t i).head
def fv (t : Table) (i : Nat) : Nat := (peek t i).vars
def fresh (t : Table) (i v : Nat) := hit (fv t i) v = false
def fr (t : Table) (i : Nat) := (peek t i).rels
def absent (t : Table) (i v : Nat) := hit (fr t i) v = false

instance freshDec (t : Table) (i v : Nat) : Decidable (fresh t i v) :=
  inferInstanceAs (Decidable (hit (fv t i) v = false))

instance absentDec (t : Table) (i v : Nat) : Decidable (absent t i v) :=
  inferInstanceAs (Decidable (hit (fr t i) v = false))

def value (t : Table) (i : Nat) : Bool :=
  match hd t i with
  | .nil | .var _ | .fork .. | .left _ | .right _ | .sel .. | .fold .. => true
  | _ => false

def formula (t : Table) (i : Nat) : Bool :=
  match hd t i with
  | .top | .bot | .eq .. | .conj .. | .disj .. | .imp .. | .all .. | .ex .. | .atom .. => true
  | .probe .. | .hide .. => true
  | _ => false

def arity (t : Table) : Head → Bool
  | .bad => false
  | .nil | .top | .bot => true
  | .var i => decide (i < 64)
  | .fork x y | .eq x y => value t x && value t y
  | .left x | .right x | .atom x _ => value t x
  | .probe x i => value t x && decide (i < 64)
  | .sel x y z => value t x && value t y && value t z
  | .fold x z s i => value t x && value t z && value t s && decide (i < 64)
  | .conj p q | .disj p q | .imp p q => formula t p && formula t q
  | .all p i | .ex p i | .hide p i => formula t p && decide (i < 64)

def mask (t : Table) : Head → Nat
  | .var i => single i
  | .left x | .right x | .atom x _ | .probe x _ | .hide x _ => fv t x
  | .fork x y | .eq x y | .conj x y | .disj x y | .imp x y => union (fv t x) (fv t y)
  | .sel x y z => union (union (fv t x) (fv t y)) (fv t z)
  | .fold x z s i => union (union (fv t x) (fv t z)) (clear (fv t s) i)
  | .all p i | .ex p i => clear (fv t p) i
  | _ => 0

def relMask (t : Table) : Head → Nat
  | .probe _ i => single i
  | .conj p q | .disj p q | .imp p q => union (fr t p) (fr t q)
  | .all p _ | .ex p _ => fr t p
  | .hide p i => clear (fr t p) i
  | _ => 0

def meaning (ω : Relations) (d : Den) : Head → Env → Tree × Prop
  | .bad, _ | .nil, _ | .bot, _ => (.nil, False)
  | .var i, ρ => (ρ.1 i, False)
  | .fork x y, ρ => (.fork (d x ρ).1 (d y ρ).1, False)
  | .left x, ρ => ((d x ρ).1.left, False)
  | .right x, ρ => ((d x ρ).1.right, False)
  | .sel x y z, ρ => ((d x ρ).1.select (d y ρ).1 (d z ρ).1, False)
  | .fold x z s i, ρ => (Tree.fold (d z ρ).1 (fun a => (d s (set ρ i a)).1) (d x ρ).1, False)
  | .top, _ => (.nil, True)
  | .eq x y, ρ => (.nil, (d x ρ).1 = (d y ρ).1)
  | .conj p q, ρ => (.nil, (d p ρ).2 ∧ (d q ρ).2)
  | .disj p q, ρ => (.nil, (d p ρ).2 ∨ (d q ρ).2)
  | .imp p q, ρ => (.nil, (d p ρ).2 → (d q ρ).2)
  | .all p i, ρ => (.nil, ∀ a, (d p (set ρ i a)).2)
  | .ex p i, ρ => (.nil, ∃ a, (d p (set ρ i a)).2)
  | .atom x k, ρ => (.nil, ω k (d x ρ).1)
  | .probe x k, ρ => (.nil, ρ.2 k (d x ρ).1)
  | .hide p k, ρ => (.nil, ∃ r, (d p (bindRel ρ k r)).2)

def before (k : Nat) : Head → Prop
  | .left x | .right x | .atom x _ | .probe x _ | .hide x _ | .all x _ | .ex x _ => x < k
  | .fork x y | .eq x y | .conj x y | .disj x y | .imp x y => x < k ∧ y < k
  | .sel x y z | .fold x y z _ => x < k ∧ y < k ∧ z < k
  | _ => True

structure Model (ω : Relations) (t : Table) (d : Den) : Prop where
  ordered : ∀ i, before i (hd t i)
  eval : ∀ i, d i = meaning ω d (hd t i)
  free : ∀ {i v}, fresh t i v → ∀ ρ z, d i (set ρ v z) = d i ρ
  stable : ∀ {i v}, absent t i v → ∀ ρ r, d i (bindRel ρ v r) = d i ρ
  data : ∀ i ρ v r, (d i (bindRel ρ v r)).1 = (d i ρ).1

variable {ω : Relations} {d d' : Den} {t : Table} {h : Head} {i j : Nat}

theorem Model.atHead (m : Model ω t d) (p : hd t i = h) : d i = meaning ω d h :=
  (m.eval i).trans (congrArg (meaning ω d) p)

theorem Model.bound_free (m : Model ω t d) (p : j = i ∨ fresh t k j)
    (ρ : Env) (z : Tree) : (fun a => d k (set (set ρ j z) i a)) = fun a => d k (set ρ i a) := by
  funext a
  by_cases eq : j = i
  · rw [eq, shadow]
  · rw [commute _ eq, m.free (p.resolve_left eq)]

theorem Model.new_free (m : Model ω t d) (ok : arity t h = true) (p : hit (mask t h) j = false)
    (ρ : Env) (z : Tree) : meaning ω d h (set ρ j z) = meaning ω d h ρ := by
  cases h <;> simp only [mask, hit_union, Bool.or_eq_false_iff, clear_bit] at p <;>
    simp only [meaning]
  case var i =>
    rw [hit_single (of_decide_eq_true ok), decide_eq_false_iff_not] at p
    simp [set, updateVar, p]
  case left | right | atom => rw [m.free p]
  case probe => rw [m.free p]; rfl
  case hide => simp only [rel_commute, m.free p]
  case fork | eq | conj | disj | imp => rw [m.free p.1, m.free p.2]
  case sel => rw [m.free p.1.1, m.free p.1.2, m.free p.2]
  case fold =>
    rw [m.free p.1.1, m.free p.1.2]
    have a := congrFun (m.bound_free p.2 ρ z)
    simp only [a]
  case all | ex =>
    have a := congrFun (m.bound_free p ρ z)
    simp only [a]

theorem Model.new_data (m : Model ω t d) (h : Head) (ρ : Env) (v : Nat) (r : Predicate) :
    (meaning ω d h (bindRel ρ v r)).1 = (meaning ω d h ρ).1 := by
  cases h <;> simp only [meaning, ← rel_commute, m.data] <;> rfl

theorem Model.new_stable (m : Model ω t d) (ok : arity t h = true)
    (p : hit (relMask t h) j = false) (ρ : Env) (r : Predicate) :
    meaning ω d h (bindRel ρ j r) = meaning ω d h ρ := by
  cases h <;> simp only [relMask, hit_union, Bool.or_eq_false_iff, clear_bit] at p <;>
    simp only [meaning, ← rel_commute, m.data] <;> try rfl
  case conj | disj | imp => rw [m.stable p.1, m.stable p.2]
  case all | ex => simp only [m.stable p]
  case probe =>
    rw [hit_single (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2),
      decide_eq_false_iff_not] at p
    simp only [bindRel, updateVar, ite_eq_right p]
  case hide x i =>
    by_cases eq : j = i
    · simp only [eq, bindRel, update_twice]
    · have a (u : Predicate) : bindRel (bindRel ρ j r) i u = bindRel (bindRel ρ i u) j r := by
        simp only [bindRel, update_switch _ eq]
      simp only [a, m.stable (p.resolve_left eq)]

theorem meaning_congr {k : Nat} (p : before k h) (e : ∀ i, i < k → d i = d' i) :
    meaning ω d h = meaning ω d' h := by
  funext ρ
  cases h <;> simp only [meaning, before] at *
  case left | right | atom | probe | hide | all | ex => rw [e _ p]
  case fork | eq | conj | disj | imp => rw [e _ p.1, e _ p.2]
  case sel | fold => rw [e _ p.1, e _ p.2.1, e _ p.2.2]

theorem out_peek (p : t.size ≤ i) : peek t i = ⟨.bad, 0, 0⟩ := by
  simp [peek, Array.getElem?_eq_none p]

theorem value_lt (p : value t i = true) : i < t.size := by
  apply Nat.lt_of_not_ge
  intro q
  simp [value, hd, out_peek q] at p

theorem formula_lt (p : formula t i = true) : i < t.size := by
  apply Nat.lt_of_not_ge
  intro q
  simp [formula, hd, out_peek q] at p

theorem arity_before (a : arity t h = true) : before t.size h := by
  cases h <;> simp only [arity, before, Bool.and_eq_true] at *
  case left | right | atom => exact value_lt a
  case probe => exact value_lt a.1
  case all | ex | hide => exact formula_lt a.1
  case fork | eq => exact ⟨value_lt a.1, value_lt a.2⟩
  case conj | disj | imp => exact ⟨formula_lt a.1, formula_lt a.2⟩
  case sel => exact ⟨value_lt a.1.1, value_lt a.1.2, value_lt a.2⟩
  case fold => exact ⟨value_lt a.1.1.1, value_lt a.1.1.2, value_lt a.1.2⟩

def add (t : Table) (h : Head) : Table := t.push ⟨h, mask t h, relMask t h⟩
def extend (ω : Relations) (d : Den) (k : Nat) (h : Head) : Den :=
  fun i => if i = k then meaning ω d h else d i

theorem old_peek (n : i ≠ t.size) : peek (add t h) i = peek t i := by
  by_cases lt : i < t.size
  · simp only [peek, add, Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
  · have gt := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (Ne.symm n)
    rw [out_peek (t := add t h) (by rw [add, Array.size_push]; exact gt),
      out_peek (Nat.le_of_lt gt)]

theorem new_peek : peek (add t h) t.size = ⟨h, mask t h, relMask t h⟩ := by
  simp [peek, add]

theorem extend_old (lt : i < k) : extend ω d k h i = d i := by
  simp [extend, Nat.ne_of_lt lt]

theorem Model.grow (m : Model ω t d) (p : arity t h = true) :
    Model ω (add t h) (extend ω d t.size h) := by
  have eq : ∀ i, i < t.size → extend ω d t.size h i = d i := fun _ h => extend_old h
  have bd := arity_before p
  constructor
  · intro j
    by_cases q : j = t.size
    · subst j; simpa only [hd, new_peek] using bd
    · simpa only [hd, old_peek q] using m.ordered j
  · intro j
    by_cases q : j = t.size
    · subst j
      rw [hd, new_peek, meaning_congr (h := h) bd eq]
      simp [extend]
    · have old : before t.size (hd t j) := by
        by_cases small : j < t.size
        · have e := m.ordered j
          cases a : hd t j <;> rw [a] at e <;> simp only [before] at * <;>
            first | trivial | exact Nat.lt_trans e small |
              exact ⟨Nat.lt_trans e.1 small, Nat.lt_trans e.2 small⟩ |
              exact ⟨Nat.lt_trans e.1 small, Nat.lt_trans e.2.1 small, Nat.lt_trans e.2.2 small⟩
        · simp [hd, out_peek (Nat.le_of_not_gt small), before]
      change _ = meaning ω _ (peek _ _).head
      rw [old_peek q]
      exact (show extend ω d t.size h j = d j by simp [extend, q]).trans
        ((m.eval j).trans (meaning_congr old eq).symm)
  · intro j v f ρ z
    by_cases q : j = t.size
    · subst j
      simp only [fresh, fv, new_peek] at f
      simpa [extend] using m.new_free p f ρ z
    · simp only [fresh, fv, old_peek q] at f
      simpa [extend, q] using m.free f ρ z
  · intro j v f ρ r
    by_cases q : j = t.size
    · subst j
      simp only [absent, fr, new_peek] at f
      simpa [extend] using m.new_stable p f ρ r
    · simp only [absent, fr, old_peek q] at f
      simpa [extend, q] using m.stable f ρ r
  · intro j ρ v r
    by_cases q : j = t.size
    · simpa [extend, q] using m.new_data h ρ v r
    · simpa [extend, q] using m.data j ρ v r

def emptyDen : Den := fun _ _ => (.nil, False)

theorem empty_model (ω : Relations) : Model ω #[] emptyDen :=
  ⟨fun _ => trivial, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end OathKernel
