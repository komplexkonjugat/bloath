import OathKernel.Classifier

/- A code can introduce a predicate or move back to the enclosing scope.
   At a return the whole newest predicate is forgotten. Returning restores
   the space for a later introduction. No bound on code size is imposed. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000
open Tree

def zeroPred : Predicate := fun _ => False
def query (r : Predicate) (c x : Tree) := r (.fork c x)

def asPred (t : Tree → Predicate) : Predicate
  | .nil => False
  | .fork c x => t c x

theorem query_pred (t : Tree → Predicate) : query (asPred t) = t := rfl

inductive Scope where
  | root (p h : Predicate)
  | push (q : Predicate) (tail : Scope)

def Scope.current : Scope → Predicate
  | .root p _ | .push p _ => p

def Scope.enter (s : Scope) (back : Bool) (q : Predicate) : Scope :=
  if back then .push q s else .root q zeroPred

abbrev ScopedMeaning := Nat → Scope → Predicate

def enterAt (back : Bool) (a : ScopedMeaning) : ScopedMeaning
  | 0, _ => zeroPred
  | k+1, s => fun x => ∃ q, Extends s.current q ∧ a k (s.enter back q) x

def leaveAt (c : Tree) (a : ScopedMeaning) (k : Nat) : Scope → Predicate
  | .root _ h => query h c
  | .push _ s => a (k+1) s

def combine (op a : Tree) (A B L H : Predicate) (x : Tree) :=
  binaryCase (fun _ => L) op a A B x ∨ (op = key 7 ∧ H x)

def evaluate (back : Bool) : Tree → ScopedMeaning
  | .nil, _, _ => zeroPred
  | .fork op .nil, _, s => leafCase s.current op
  | .fork op (.fork a b), k, s =>
    combine op a (evaluate back a k s) (evaluate back b k s)
      (enterAt back (evaluate back a) k s) (leaveAt a (evaluate back a) k s)

def answers (back : Bool) (k : Nat) (s : Scope) :=
  asPred (fun c => evaluate back c k s)

def outer (back : Bool) (k : Nat) : Scope → Predicate
  | .root _ h => h
  | .push _ s => answers back (k+1) s

def parent (back : Bool) (t : Predicate) := if back then t else zeroPred

theorem outer_enter (k : Nat) (s : Scope) (b : Bool) (q : Predicate) :
    outer b k (s.enter b q) = parent b (answers b (k+1) s) := by
  cases b <;> rfl

theorem enter_current (s : Scope) (b : Bool) (q : Predicate) : (s.enter b q).current = q := by
  cases b <;> rfl

theorem leave_outer (k : Nat) (s : Scope) (b : Bool) (a : Tree) :
    leaveAt a (evaluate b a) k s = query (outer b k s) a := by
  cases s <;> rfl

def rootEval (b : Bool) (k : Nat) (p : Predicate) (c : Tree) :=
  evaluate b c k (.root p zeroPred)

theorem no_return (k : Nat) (p : Predicate) (c : Tree) :
    rootEval false k p c = truth k p c := by
  induction c using classify.induct generalizing k p with
  | case1 => rw [truth_eq]; rfl
  | case2 => rw [truth_eq]; rfl
  | case3 op a b ih₁ ih₂ =>
    have eq : enterAt false (evaluate false a) k (.root p zeroPred) = lowerAt k p a := by
      cases k with
      | zero => rfl
      | succ k =>
        funext x
        change (∃ q, Extends p q ∧ rootEval false k q a x) = _
        simp only [ih₁]
        rfl
    change combine op a (rootEval false k p a) (rootEval false k p b)
      (enterAt false (evaluate false a) k (.root p zeroPred)) zeroPred = _
    rw [ih₁, ih₂, eq, truth_eq]
    funext x
    simp only [combine, zeroPred, and_false, or_false]
    rfl

def publicQuery (b : Bool) (k : Nat) (p : Predicate) (x : Tree) :=
  rootEval b k p x x

theorem public_false (k : Nat) (p : Predicate) (x : Tree) :
    publicQuery false k p x = diagonal k p x := by rw [publicQuery, no_return]; rfl

end OathKernel
