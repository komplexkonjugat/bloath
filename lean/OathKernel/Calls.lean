import OathKernel.Words

/- Count entries from the root along a single syntax path. An entry at
   positive depth spends no root allowance. A return may expose another
   root entry. Paths through data and inactive operands do not count. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def visits (d : Nat) : Tree → Nat
  | .nil | .fork _ .nil => 0
  | .fork op (.fork a b) =>
    if op = key 6 then visits (d+1) a + (if d = 0 then 1 else 0) else
    if op = key 7 then (if d = 0 then 0 else visits (d-1) a) else
    if op = key 5 then visits d b else max (visits d a) (visits d b)

/- Root calls from d+1 levels inside. Only the finitely many indicated
   formulas can be read from the root table. Their inputs are unrestricted. -/
def calls (d : Nat) : Tree → List Tree
  | .nil | .fork _ .nil => []
  | .fork op (.fork a b) =>
    if op = key 6 then calls (d+1) a else
    if op = key 7 then (if d = 0 then [a] else calls (d-1) a) else
    if op = key 5 then calls d b else calls d a ++ calls d b

variable {d n k m : Nat} {s t : Scope} {a c : Tree} {p h : Predicate}

theorem call_bound (e : a ∈ calls d c) : visits 0 a ≤ visits (d+1) c := by
  induction c using classify.induct generalizing d with
  | case1 | case2 => contradiction
  | case3 op x y ih₁ ih₂ =>
    rw [calls] at e
    rw [visits]
    split at e
    next eq =>
      rw [ite_eq_left eq,ite_eq_right (Nat.succ_ne_zero _)]
      exact ih₁ e
    next ne =>
      rw [ite_eq_right ne]
      split at e
      next eq =>
        rw [ite_eq_left eq,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
        cases d with
        | zero =>
          simp only [ite_true,List.mem_singleton] at e
          rw [e]; exact Nat.le_refl _
        | succ d =>
          rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one] at e
          exact ih₁ e
      next neq =>
        rw [ite_eq_right neq]
        split at e
        next eq => rw [ite_eq_left eq]; exact ih₂ e
        next no =>
          rw [ite_eq_right no]
          rcases List.mem_append.mp e with l|r
          · exact Nat.le_trans (ih₁ l) (Nat.le_max_left ..)
          exact Nat.le_trans (ih₂ r) (Nat.le_max_right ..)

inductive ReplaceRoot (p h : Predicate) : Nat → Scope → Scope → Prop where
  | bottom (q : Predicate) : ReplaceRoot p h 0 (.push q (baseScope p)) (.root q h)
  | up {s t : Scope} {d : Nat} (q : Predicate) : ReplaceRoot p h d s t →
      ReplaceRoot p h (d+1) (.push q s) (.push q t)

theorem ReplaceRoot.current (e : ReplaceRoot p h d s t) : s.current = t.current := by
  cases e <;> rfl

theorem replace_root (c : Tree) (e : ReplaceRoot p h d s t) (height : n+d = k)
    (agree : ∀ a ∈ calls d c, query h a = rootEval true (k+1) p a) :
    evaluate true c n s = evaluate true c n t := by
  induction c using classify.induct generalizing n s t d with
  | case1 => rfl
  | case2 => rw [evaluate,evaluate,e.current]
  | case3 op x y ih₁ ih₂ =>
    rw [evaluate,evaluate]
    rw [calls] at agree
    by_cases down : op = key 6
    · rw [ite_eq_left down] at agree
      have a : enterAt true (evaluate true x) n s = enterAt true (evaluate true x) n t := by
        cases n with
        | zero => rfl
        | succ n =>
          funext z
          have sub (q : Predicate) :
              evaluate true x n (s.enter true q) = evaluate true x n (t.enter true q) :=
            ih₁ (.up q e) (by rw [Nat.add_succ,← Nat.succ_add]; exact height) agree
          simp only [enterAt,e.current,sub]
      rw [a,down]
      funext z
      simp [combine,binaryCase,key]
    rw [ite_eq_right down] at agree
    by_cases up : op = key 7
    · rw [ite_eq_left up] at agree
      have a : leaveAt x (evaluate true x) n s = leaveAt x (evaluate true x) n t := by
        cases e with
        | bottom =>
          rw [Nat.add_zero] at height
          subst k
          exact (agree x List.mem_cons_self).symm
        | @up s t d _ pair =>
          rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one] at agree
          rw [Nat.add_succ,← Nat.succ_add] at height
          exact ih₁ pair height agree
      rw [a,up]
      funext z
      simp [combine,binaryCase,key]
    rw [ite_eq_right up] at agree
    by_cases pull : op = key 5
    · rw [ite_eq_left pull] at agree
      rw [ih₂ e height agree,pull]
      funext z
      simp [combine,binaryCase,key]
    rw [ite_eq_right pull] at agree
    rw [ih₁ e height (fun a m => agree a (List.mem_append.mpr (.inl m))),
      ih₂ e height (fun a m => agree a (List.mem_append.mpr (.inr m)))]
    funext z
    simp only [combine,binaryCase,down,up,false_and,or_false]

def excerpts (k : Nat) (l : List Tree) (p : Predicate) (y : Tree) :=
  ∃ a ∈ l, y.left = a ∧ rootEval true (k+1) p a y.right

theorem excerpts_read (k : Nat) (p : Predicate) {l : List Tree} (e : a ∈ l) :
    query (excerpts k l p) a = rootEval true (k+1) p a := by
  funext x
  exact propext ⟨fun ⟨_,_,u,h⟩ => (show a = _ from u).symm ▸ h,fun h => ⟨a,e,rfl,h⟩⟩

theorem excerpt_step (k : Nat) (p : Predicate) (a x : Tree) :
    lowerTest true k p (excerpts k (calls 0 a) p) a x ↔
      enterAt true (evaluate true a) (k+1) (baseScope p) x := by
  let h := excerpts k (calls 0 a) p
  have eq (q t : Predicate) (laws : Equations true k q h t) :
      query t a = evaluate true a k ((baseScope p).enter true q) := by
    rw [(equations_iff ..).mp laws]
    exact (replace_root (p := p) (h := h) (k := k) a (.bottom q) (Nat.add_zero k)
      (fun _ m => excerpts_read k p m)).symm
  constructor
  · rintro ⟨q,t,e,d,g⟩
    exact ⟨q,e,by rw [← eq q t d]; exact g⟩
  · rintro ⟨q,e,g⟩
    obtain ⟨t,d⟩ := has_table (solve_local true k).1 q h
    exact ⟨q,t,e,d,by rw [eq q t d]; exact g⟩

end OathKernel
