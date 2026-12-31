import OathKernel.Service

/- The same two transducers have many different couplings. The marker
   distinguishes histories outside the reachable fragment. An extra
   checked cell strictly strengthens the relation for a fixed marker. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def width : Tree → Nat
  | .nil => 0
  | .fork _ r => width r + 1

def WellFormedHistory (m : Tree) : Nat → Tree → Prop
  | 0,_ => True
  | d+1,t => (t.right = .nil ∨ flag t.left.left = t.left.left ∨ t.left.left = m) ∧
      WellFormedHistory m d t.right

def relatesHistory (d : Nat) (m p : Tree) :=
  p.left = p.right.left ∧ WellFormedHistory m d p.right

variable {d e : Nat} {m n t : Tree}

theorem WellFormedHistory.empty (m : Tree) (d : Nat) : WellFormedHistory m d .nil := by
  induction d with
  | zero => exact True.intro
  | succ _ h => exact ⟨.inl rfl,h⟩

theorem WellFormedHistory.take (ok : WellFormedHistory m d t) (le : e ≤ d) :
    WellFormedHistory m e t := by
  induction d generalizing e t with
  | zero => cases le; exact True.intro
  | succ d ih =>
    cases e with
    | zero => exact True.intro
    | succ e => exact ⟨ok.1,ih ok.2 (Nat.le_of_succ_le_succ le)⟩

theorem WellFormedHistory.push (ok : WellFormedHistory m d t) (r : Tree) :
    WellFormedHistory m d (save r t) := by
  cases d with
  | zero => exact True.intro
  | succ d =>
    refine ⟨.inr (.inl ?_),ok.take (Nat.le_succ d)⟩
    change flag (shift r).left = (shift r).left
    cases r with
    | nil => rfl
    | fork a b => rw [shift_cons]; cases a <;> rfl

theorem history_coupling (ω : Relations) (d : Nat) (m : Tree) :
    ServiceCoupling ω (relatesHistory d m) := by
  intro r x t
  constructor
  · refine ⟨rfl,?_⟩
    cases d with
    | zero => exact True.intro
    | succ d => exact ⟨.inl rfl,.empty m d⟩
  rintro ⟨h,ok⟩
  change x = t.left at h
  subst x
  have next : relatesHistory d m (.fork (ripple r) (save r t)) :=
    ⟨ripple_shift r,WellFormedHistory.push (t := t) ok r⟩
  exact ⟨rfl,(fun a => ⟨a,next⟩),(fun a => ⟨a,next⟩)⟩

def marked (m : Tree) := Tree.fork (.fork m .nil) highBit

theorem marked_iff (bad : flag m ≠ m) (d : Nat) :
    WellFormedHistory n (d+1) (marked m) ↔ m = n := by
  constructor
  · rintro ⟨(h|h|h),_⟩
    · contradiction
    · exact False.elim (bad h)
    exact h
  intro eq
  refine ⟨.inr (.inr eq),?_⟩
  cases d with
  | zero => exact True.intro
  | succ d => exact ⟨.inl rfl,.empty n d⟩

theorem history_obstruction (m n : Tree) (d : Nat) :
    ∃ t, WellFormedHistory m d t ∧ ¬WellFormedHistory n (d+1) t := by
  induction d with
  | zero =>
    let b := Tree.fork .nil (Tree.fork .nil n)
    have bad : flag b ≠ b := by
      intro h
      have e : Tree.nil = .fork .nil n := congrArg Tree.right h
      contradiction
    refine ⟨marked b,True.intro,?_⟩
    intro ok
    have size := congrArg width ((marked_iff bad 0).mp ok)
    exact Nat.not_succ_le_self (width n)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq size))
  | succ d ih =>
    obtain ⟨t,ok,fail⟩ := ih
    exact ⟨.fork .nil t,⟨.inr (.inl rfl),ok⟩,fun h => fail h.2⟩

theorem history_order (bad : flag m ≠ m) :
    (∀ p, relatesHistory (d+1) m p → relatesHistory (e+1) n p) ↔ m = n ∧ e ≤ d := by
  constructor
  · intro h
    have sub (t : Tree) (ok : WellFormedHistory m (d+1) t) :
        WellFormedHistory n (e+1) t := (h (.fork t.left t) ⟨rfl,ok⟩).2
    have accept := (marked_iff (n := m) bad d).mpr rfl
    refine ⟨(marked_iff bad e).mp (sub _ accept),Nat.le_of_not_gt ?_⟩
    intro lt
    obtain ⟨t,ok,fail⟩ := history_obstruction m n (d+1)
    exact fail ((sub t ok).take (Nat.succ_le_succ lt))
  rintro ⟨rfl,le⟩ p ⟨a,h⟩
  exact ⟨a,h.take (Nat.succ_le_succ le)⟩

def tailAt (j t : Tree) := Tree.fold t (fun p => p.right.right.right) j

theorem tail_slide (j t : Tree) : (tailAt j t).right = tailAt j t.right := by
  induction j with
  | nil => rfl
  | fork a b _ ih => exact congrArg Tree.right ih

theorem tail_empty (j : Tree) : tailAt j .nil = .nil := by
  induction j with
  | nil => rfl
  | fork a b _ ih => exact congrArg Tree.right ih

def permitsCell (m t : Tree) :=
  t.right = .nil ∨ flag t.left.left = t.left.left ∨ t.left.left = m

def indexedHistory (m d t : Tree) :=
  ∀ j, (tailAt j d = .nil → False) → permitsCell m (tailAt j t)

theorem indexed_history (m d t : Tree) :
    indexedHistory m d t ↔ WellFormedHistory m (width d) t := by
  induction d generalizing t with
  | nil =>
    exact ⟨fun _ => True.intro,fun _ j h => False.elim (h (tail_empty j))⟩
  | fork a b _ ih =>
    constructor
    · intro h
      refine ⟨h .nil (by intro e; contradiction), (ih _).mp ?_⟩
      intro j valid
      rw [← tail_slide]
      apply h (.fork .nil j)
      change (tailAt j (.fork a b)).right ≠ .nil
      rw [tail_slide]
      exact valid
    intro p j
    cases j with
    | nil => exact fun _ => p.1
    | fork u v =>
      change (tailAt v (.fork a b)).right ≠ .nil → permitsCell m (tailAt v t).right
      rw [tail_slide,tail_slide]
      exact (ih _).mpr p.2 v

def codedHistory (m d p : Tree) := p.left = p.right.left ∧ indexedHistory m d p.right

theorem coded_exact (m d : Tree) : codedHistory m d = relatesHistory (width d) m := by
  funext p
  exact propext (and_congr_right (fun _ => indexed_history ..))

def wholeHistory (m p : Tree) := p.left = p.right.left ∧ ∀ j, permitsCell m (tailAt j p.right)

theorem whole_exact (m p : Tree) : wholeHistory m p ↔ ∀ d, relatesHistory d m p := by
  constructor
  · intro h n
    refine ⟨h.1,?_⟩
    suffices ∀ d t, (∀ j, permitsCell m (tailAt j t)) → WellFormedHistory m d t from
      this n _ h.2
    intro d
    induction d with
    | zero => exact fun _ _ => True.intro
    | succ d ih =>
      intro t f
      refine ⟨f .nil,ih _ (fun j => ?_)⟩
      rw [← tail_slide]
      exact f (.fork .nil j)
  intro h
  refine ⟨(h 0).1,?_⟩
  suffices ∀ j t, WellFormedHistory m (width j + 1) t → permitsCell m (tailAt j t) from
    fun j => this j _ (h _).2
  intro j
  induction j with
  | nil => exact fun _ f => f.1
  | fork a b _ ih =>
    intro t f
    change permitsCell m (tailAt b t).right
    rw [tail_slide]
    exact ih _ f.2

theorem whole_coupling (ω : Relations) (m : Tree) : ServiceCoupling ω (wholeHistory m) := by
  intro r x t
  have f := fun d => history_coupling ω d m r x t
  refine ⟨(whole_exact ..).mpr (fun d => (f d).1),?_⟩
  intro h
  have q := fun d => (f d).2 ((whole_exact ..).mp h d)
  exact ⟨(q 0).1,fun v => ⟨((q 0).2.1 v).1,(whole_exact ..).mpr (fun d => ((q d).2.1 v).2)⟩,
    fun v => ⟨((q 0).2.2 v).1,(whole_exact ..).mpr (fun d => ((q d).2.2 v).2)⟩⟩

theorem whole_outside (m n d : Tree) : wholeHistory m ≠ codedHistory n d := by
  rw [coded_exact]
  obtain ⟨t,ok,bad⟩ := history_obstruction n m (width d)
  intro h
  have yes : wholeHistory m (.fork t.left t) := h.symm ▸
    (show relatesHistory (width d) n (.fork t.left t) from ⟨rfl,ok⟩)
  exact bad (((whole_exact ..).mp yes (width d+1)).2)

end OathKernel
