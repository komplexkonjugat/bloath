import OathKernel.Signed

/- The one-sided induction does not decide satisfaction. In the converse,
   decision of first-order truth at this oracle suffices even for the
   negative universal case: the statement that a counterexample exists
   has its own first-order code. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def Definite (q : Predicate) := ∀ c x, truth 0 q c x ∨ ¬truth 0 q c x

variable {P q : Predicate} {s : Bool} {c d x y : Tree} {A B : Prop}

theorem expand_binary (s : Bool) (op c d x : Tree) :
    expandSigned s (.fork op (.fork c d)) x = BinaryRule s op c d x := by
  rw [expandSigned,ite_eq_right (by intro h; cases h)]
  rfl

theorem sign_sound (e : Expands P) (r : ReadsCorrectly P q)
    (h : P (requestAt s c x)) : Asserts s (truth 0 q c x) := by
  induction c using classify.induct generalizing s x with
  | case1 =>
    have t := e _ h
    rw [expand_eq] at t
    obtain ⟨_,u,_⟩ := t .nil
    change TerminalRule s .nil x at u
    cases s
    · exact id
    rcases u with u|⟨u,_⟩ <;> contradiction
  | case2 op =>
    have t := e _ h
    rw [expand_eq] at t
    obtain ⟨_,u,_⟩ := t .nil
    exact terminal_sound u (fun a => r s x (a ▸ h))
  | case3 op c d l v =>
    have t := e _ h
    rw [expand_eq,expand_binary,BinaryRule] at t
    rw [first_order_truth,binaryTruth]
    split
    next a =>
      rw [ite_eq_left a,pair_rule] at t
      exact sound_and (l (s := s) (x := x)) (v (s := s) (x := x)) t
    rename_i a₀
    rw [ite_eq_right a₀] at t
    split
    next a =>
      rw [ite_eq_left a,pair_rule] at t
      exact sound_or (l (s := s) (x := x)) (v (s := s) (x := x)) t
    rename_i a₁
    rw [ite_eq_right a₁] at t
    split
    next a =>
      rw [ite_eq_left a,pair_rule] at t
      exact sound_imp (l (s := !s) (x := x)) (v (s := s) (x := x)) t
    rename_i a₂
    rw [ite_eq_right a₂] at t
    split
    next a =>
      rw [ite_eq_left a,binder_rule] at t
      exact sound_all (A := fun y => truth 0 q c (.fork y x)) (fun _ => l) t
    rename_i a₃
    rw [ite_eq_right a₃] at t
    split
    next a =>
      rw [ite_eq_left a,binder_rule] at t
      exact sound_ex (A := fun y => truth 0 q c (.fork y x)) (fun _ => l) t
    rename_i a₄
    rw [ite_eq_right a₄] at t
    split
    next a =>
      rw [ite_eq_left a] at t
      obtain ⟨_,rfl,u⟩ := t .nil
      exact v u
    next a =>
      rw [ite_eq_right a] at t
      obtain ⟨_,rfl,_⟩ := t .nil
      exact id

theorem complete_and (a : A ∨ ¬A) (t : Asserts s (A ∧ B)) :
    BothOrEither s (Asserts s A) (Asserts s B) := by
  cases s
  · rcases a with v|v
    · exact .inr (fun b => t ⟨v,b⟩)
    exact .inl v
  exact t

theorem complete_or (t : Asserts s (A ∨ B)) : BothOrEither (!s) (Asserts s A) (Asserts s B) := by
  cases s
  · exact ⟨fun a => t (.inl a),fun b => t (.inr b)⟩
  exact t

theorem complete_imp (a : A ∨ ¬A) (t : Asserts s (A → B)) :
    BothOrEither (!s) (Asserts (!s) A) (Asserts s B) := by
  cases s
  · rcases a with v|v
    · exact ⟨v,fun b => t (fun _ => b)⟩
    exact (t (fun h => (v h).elim)).elim
  exact a.elim (fun h => .inr (t h)) Or.inl

theorem Definite.refutes (j : Definite q)
    (t : ¬∀ y, truth 0 q c (.fork y x)) : ∃ y, ¬truth 0 q c (.fork y x) := by
  have h := j (node 4 (node 2 c .nil) .nil) x
  have eq : truth 0 q (node 4 (node 2 c .nil) .nil) x = (∃ y, ¬truth 0 q c (.fork y x)) := by
    simp [node,first_order_truth,binaryTruth,key]
    rfl
  rw [eq] at h
  rcases h with u|u
  · exact u
  exact (t (fun y => (j ..).resolve_right (fun v => u ⟨y,v⟩))).elim

theorem Definite.complete_all (j : Definite q) (t : Asserts s (∀ y, truth 0 q c (.fork y x))) :
    AllOrOne s (fun a => Asserts s (truth 0 q c (.fork a x))) := by
  cases s
  · exact j.refutes t
  exact t

theorem complete_ex (t : Asserts s (∃ y, truth 0 q c (.fork y x))) :
    AllOrOne (!s) (fun a => Asserts s (truth 0 q c (.fork a x))) := by
  cases s
  · exact fun y v => t ⟨y,v⟩
  exact t

theorem Definite.expands (j : Definite q) : Expands (judges q) := by
  intro u e
  have all := e
  unfold judges at e
  unfold expand
  generalize (polarity u) = s at e ⊢
  generalize u.right.left = c at e ⊢
  generalize u.right.right = x at e ⊢
  cases c using classify.induct with
  | case1 =>
    intro _
    refine ⟨u,?_,all⟩
    change TerminalRule s .nil x
    cases s
    · exact .inr (fun h => by cases h.1)
    exact False.elim e
  | case2 op =>
    intro _
    refine ⟨u,?_,all⟩
    change TerminalRule s (.fork op .nil) x
    by_cases v : op = key 1
    · exact .inl (by rw [v]; rfl)
    right
    change Asserts s (leafCase q op x) at e
    simpa [leafCase,v] using e
  | case3 op c d =>
    rw [first_order_truth,binaryTruth] at e
    rw [expand_binary,BinaryRule]
    split
    next a =>
      rw [ite_eq_left a] at e
      rw [pair_rule,judges_eq,judges_eq]
      exact complete_and (j c x) e
    rename_i a₀
    rw [ite_eq_right a₀] at e
    split
    next a =>
      rw [ite_eq_left a] at e
      rw [pair_rule,judges_eq,judges_eq]
      exact complete_or e
    rename_i a₁
    rw [ite_eq_right a₁] at e
    split
    next a =>
      rw [ite_eq_left a] at e
      rw [pair_rule,judges_eq,judges_eq]
      exact complete_imp (j c x) e
    rename_i a₂
    rw [ite_eq_right a₂] at e
    split
    next a =>
      rw [ite_eq_left a] at e
      simp only [binder_rule,judges_eq]
      exact j.complete_all e
    rename_i a₃
    rw [ite_eq_right a₃] at e
    split
    next a =>
      rw [ite_eq_left a] at e
      simp only [binder_rule,judges_eq]
      exact complete_ex e
    rename_i a₄
    rw [ite_eq_right a₄] at e
    split
    next a =>
      rw [ite_eq_left a] at e
      exact fun _ => ⟨_,rfl,by rw [judges_eq]; exact e⟩
    next a =>
      rw [ite_eq_right a] at e
      cases s
      · exact fun _ => ⟨_,rfl,all⟩
      exact False.elim e

end OathKernel
