import Oath.BIR.Machine

/- A grant covers a half-open range of physical cells. A child suspends
   its parent, including the unused part of the range. Saved scopes contain
   permissions only: unwinding never rolls back writes or ticket allocation. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

inductive LoanKind where
  | sequence | buffer
  deriving DecidableEq

structure Region where
  base : Nat
  size : Nat
  width : Nat
  slot : Nat
  kind : LoanKind
  deriving DecidableEq

def Region.owns (r : Region) (a : Nat) := r.base ≤ a ∧ a < r.base + r.size

structure Rights where
  live : Nat → Option Region
  exclusive : ∀ i j x y a, live i = some x → live j = some y →
    x.owns a → y.owns a → i = j

namespace Rights

def empty : Rights := ⟨fun _ => none, by intros; contradiction⟩

def single (r : Region) : Rights where
  live i := if i = 0 then some r else none
  exclusive := by
    intro i j _ _ _ a b _ _
    split at a <;> split at b <;> first | contradiction | exact ‹i = 0›.trans ‹j = 0›.symm

-- A caller supplying two mutable arguments must separate their physical
-- cells. Equal contents, sizes or element types say nothing about aliasing.
def pair (x y : Region) : Option Rights :=
  if apart : x.base + x.size ≤ y.base ∨ y.base + y.size ≤ x.base then
    some {
      live := fun i => if i = 0 then some x else if i = 1 then some y else none
      exclusive := by
        intro i j u v a hi hj ui vj
        have disjoint (left : x.owns a) (right : y.owns a) : False := by
          rcases apart with h | h
          · exact Nat.not_lt_of_ge (Nat.le_trans h right.1) left.2
          · exact Nat.not_lt_of_ge (Nat.le_trans h left.1) right.2
        split at hi <;> try split at hi
        all_goals split at hj <;> try split at hj
        all_goals cases hi <;> cases hj
        · exact ‹i = 0›.trans ‹j = 0›.symm
        · exact False.elim (disjoint ui vj)
        · exact False.elim (disjoint vj ui)
        · exact ‹i = 1›.trans ‹j = 1›.symm }
  else none

def sub (r : Rights) (p t : Nat) (x : Region) (parent : r.live p = some x)
    (off n slot : Nat) (fits : off+n ≤ x.size) : Rights where
  live i := if i = t then some ⟨x.base+off,n,x.width,slot,x.kind⟩ else if i = p then none else r.live i
  exclusive := by
    intro i j u v a hi hj ui vj
    have inside (h : Region.owns ⟨x.base+off,n,x.width,slot,x.kind⟩ a) : x.owns a := by
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) h.1,Nat.lt_of_lt_of_le h.2 ?_⟩
      exact (Nat.add_assoc x.base off n).symm ▸ Nat.add_le_add_left fits x.base
    split at hi
    · cases hi
      split at hj
      · exact ‹i = t›.trans ‹j = t›.symm
      · split at hj
        · contradiction
        · exact False.elim (‹j ≠ p› (r.exclusive j p _ _ a hj parent vj (inside ui)))
    · split at hi
      · contradiction
      · split at hj
        · cases hj
          exact False.elim (‹i ≠ p› (r.exclusive i p _ _ a hi parent ui (inside vj)))
        · split at hj
          · contradiction
          · exact r.exclusive i j _ _ a hi hj ui vj

end Rights

structure Loans where
  next : Nat
  rights : Rights
  saved : List (Nat × Rights)

def Loans.lend (l : Loans) (p off n slot : Nat) : Option Loans := do
  if p ≥ l.next then failure else
  if (l.rights.live l.next).isSome then failure else
  match h : l.rights.live p with
  | none => failure
  | some r =>
    if fits : off+n ≤ r.size then
      return ⟨l.next+1,l.rights.sub p l.next r h off n slot fits,(l.next,l.rights)::l.saved⟩
    else failure

def Loans.close (l : Loans) (ticket : Nat) : Option Loans := do
  let (t,r)::rest := l.saved | failure
  guard (ticket = t)
  return ⟨l.next,r,rest⟩

theorem Loans.bracket {l b : Loans} (h : l.lend p off n slot = some b) :
    b.next = l.next+1 ∧ b.rights.live p = none ∧
    (∃ x, l.rights.live p = some x ∧ off+n ≤ x.size ∧
      b.rights.live l.next = some ⟨x.base+off,n,x.width,slot,x.kind⟩) ∧
    b.close l.next = some {l with next := l.next+1} ∧
    l.rights.live l.next = none ∧ p < l.next ∧
    (∀ t, t ≠ l.next → b.close t = none) ∧
    (∀ t, t ≠ p → t ≠ l.next → b.rights.live t = l.rights.live t) := by
  unfold lend at h
  split at h
  · contradiction
  next lt =>
    split at h
    · contradiction
    rename_i fresh
    have vacant : l.rights.live l.next = none := by
      cases eq : l.rights.live l.next <;> simp [eq] at fresh ⊢
    split at h
    · contradiction
    next r hr =>
      split at h
      · next fits =>
          cases h
          have ne : p ≠ l.next := Nat.ne_of_lt (Nat.lt_of_not_ge lt)
          exact ⟨rfl,by simp [Rights.sub,ne],⟨r,hr,fits,by simp [Rights.sub]⟩,
            by simp [close,guard],vacant,Nat.lt_of_not_ge lt,
            fun _ other => by simp [close,guard,other],
            fun _ a b => by simp [Rights.sub,a,b]⟩
      · contradiction

abbrev Heap := Nat → Nat

structure Memory where
  heap : Heap
  loans : Loans
  callers : List (Rights × List (Nat × Rights)) := []

def Memory.empty : Memory := ⟨fun _ => 0,⟨0,.empty,[]⟩,[]⟩

def Memory.enter (w : Memory) : Memory :=
  {w with callers := (w.loans.rights,w.loans.saved)::w.callers,
          loans := {w.loans with saved := []}}

def Memory.leave (w : Memory) : Memory :=
  match w.callers with
  | [] => w
  | (r,s)::tail => ⟨w.heap,⟨w.loans.next,r,s⟩,tail⟩

def Memory.unwind (w : Memory) : Memory :=
  let (r,s) := w.callers.getLast?.getD (w.loans.rights,w.loans.saved)
  ⟨w.heap,⟨w.loans.next,(s.getLast?.map Prod.snd).getD r,[]⟩,[]⟩

theorem Memory.restore (w : Memory) (heap : Heap) (l : Loans) :
    ({w.enter with heap, loans := l} : Memory).leave =
      {w with heap, loans := {w.loans with next := l.next}} := rfl

theorem Memory.unwind_frame (w : Memory) :
    w.unwind.heap = w.heap ∧ w.unwind.loans.next = w.loans.next ∧
    w.unwind.loans.saved = [] ∧ w.unwind.callers = [] := ⟨rfl,rfl,rfl,rfl⟩

def Memory.write (w : Memory) (r : Region) (i v : Nat) : Memory :=
  {w with heap := storeByte w.heap (r.base+i) v}

theorem Memory.frame (w : Memory) (t u : Nat) (x y : Region)
    (hx : w.loans.rights.live t = some x) (hy : w.loans.rights.live u = some y)
    (different : t ≠ u) (i j v : Nat) (ix : i < x.size) (jy : j < y.size) :
    (w.write x i v).heap (x.base+i) = v ∧
    (w.write x i v).heap (y.base+j) = w.heap (y.base+j) := by
  refine ⟨load_store_same ..,load_store_other _ _ _ _ ?_⟩
  intro eq
  apply different
  have hit : y.owns (y.base+j) := ⟨Nat.le_add_right ..,Nat.add_lt_add_left jy _⟩
  exact w.loans.rights.exclusive _ _ _ _ (x.base+i) hx hy
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ix _⟩ (eq ▸ hit)

end Oath.BIR.Generic
