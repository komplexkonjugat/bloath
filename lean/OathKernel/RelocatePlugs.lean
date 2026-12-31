import OathKernel.Addresses

/- The new tables may already contain an unrelated proof. Each saved
   lookup has to point to a matching entry, even when the answer will
   not use this part of the proof. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000

structure Saved {X : Type} (P : X → Prop) (g : IndexMap) (f : X → X) (a b : Array X) : Prop where
  valid : ∀ {i : Nat} {p}, a[i]? = some p → P p
  get : ∀ {i : Nat} {p}, a[i]? = some p → b[g.atIndex i]? = some (f p)

theorem Saved.empty {X : Type} (P : X → Prop) (g : IndexMap) (f : X → X) (a : Array X) :
    Saved P g f #[] a := ⟨by simp,by simp⟩

theorem Saved.push {X : Type} {P : X → Prop} {g : IndexMap} {f : X → X}
    {a b : Array X} {x : X} (s : Saved P g f a b) (p : P x) (next : g.atIndex a.size = b.size) :
    Saved P g f (a.push x) (b.push (f x)) := by
  suffices ∀ (i : Nat) y, (a.push x)[i]? = some y → P y ∧
      (b.push (f x))[g.atIndex i]? = some (f y) from
    ⟨fun h => (this _ _ h).1,fun h => (this _ _ h).2⟩
  intro i y h
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.size_push] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [Array.getElem?_push_lt l, ← Array.getElem?_eq_getElem l] at h
    have old := s.get h
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp old
    rw [Array.getElem?_push_lt bound, ← Array.getElem?_eq_getElem bound]
    exact ⟨s.valid h,old⟩
  rw [Array.getElem?_push_size,Option.some.injEq] at h
  rw [← h,next,Array.getElem?_push_size]
  exact ⟨p,rfl⟩

def Memorized (t : Table) (m : Maps) (u v : Plugs) :=
  Saved (fun p : Plug => p.arg < t.size) m.sub (Plug.rename m.node) u v

def Derived (t : Table) (m : Maps) (f g : Facts) :=
  Saved (fun p : Fact => p.a < t.size ∧ p.b < t.size) m.fact (Fact.rename m.node) f g

def liftFields (d e : Place) : Fields :=
  {a := .node, b := .node, c := .sub, d := d, e := e}

variable {m : Maps} {t v : Table} {u w : Plugs} {p : Plug} {i j k n : Nat} {r : Row}

theorem move_sub (s : Memorized t m u w) (a : subAt u p n i j = true) :
    subAt w (p.rename m.node) (m.sub.atIndex n) (m.node.atIndex i) (m.node.atIndex j) = true :=
  decide_eq_true (Saved.get s (of_decide_eq_true a))

theorem move_under (b : Renames m.node t v) (s : Memorized t m u w) (lt : p.arg < t.size)
    (a : under t u p n i j k = true) :
    ∃ e : Place, under v w (p.rename m.node) ((e.address m).atIndex n)
      (m.node.atIndex i) (m.node.atIndex j) k = true := by
  unfold under at a
  split at a
  next eq =>
    obtain ⟨e,z⟩ := of_decide_eq_true a
    refine ⟨.literal,?_⟩
    rw [under, ite_eq_left (show k = (p.rename m.node).v from eq)]
    exact decide_eq_true ⟨congrArg _ e,z⟩
  next neq =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
    refine ⟨.sub,?_⟩
    rw [under, ite_eq_right (show k ≠ (p.rename m.node).v from neq)]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (b.fresh lt (of_decide_eq_true x)),move_sub s y⟩

theorem move_lift (b : Renames m.node t v) (s : Memorized t m u w) (lt : p.arg < t.size)
    (a : liftCheck t u p r = true) :
    ∃ d e, liftCheck v w (p.rename m.node) ((liftFields d e).move m r) = true := by
  unfold liftCheck at a
  cases ha : hd t p.src <;> rw [ha] at a <;> try contradiction
  all_goals cases hb : hd t p.dst <;> rw [hb] at a <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    simp only [liftCheck, b.atHead ha, b.atHead hb, Head.rename, Plug.rename]
  all_goals first
    | exact ⟨.sub,.literal, Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨move_sub s a.1.1,move_sub s a.1.2⟩,decide_eq_true a.2⟩⟩
    | exact ⟨.literal,.literal,Bool.and_eq_true_iff.mpr ⟨move_sub s a.1,decide_eq_true a.2⟩⟩
    | exact ⟨.sub,.sub,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨move_sub s a.1.1,move_sub s a.1.2⟩,move_sub s a.2⟩⟩
    | skip
  · obtain ⟨e,z⟩ := move_under b s lt a.1.2
    exact ⟨.sub,e,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨move_sub s a.1.1.1,move_sub s a.1.1.2⟩,z⟩,decide_eq_true a.2⟩⟩
  all_goals
    have l := a.1
    rw [under,ite_eq_right a.2.2.1] at l
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp l
    refine ⟨.literal,.literal,?_⟩
    rw [under,ite_eq_right a.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (b.fresh lt (of_decide_eq_true x)),move_sub s y⟩,decide_eq_true a.2⟩

def seedFields : Fields := {a := .node,b := .node,d := .node}

theorem move_seed (b : Renames m.node t v) (h : seed t r = true) :
    r.d < t.size ∧ seed v (seedFields.move m r) = true := by
  simp only [seed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have lt : r.a < t.size := h.1.2.elim value_lt formula_lt
  refine ⟨value_lt h.1.1,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨b.val h.1.1,Bool.or_eq_true_iff.mpr (h.1.2.imp b.val b.prop)⟩,decide_eq_true ?_⟩⟩
  refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  rcases h.2.2.2.2 with ⟨e,f⟩|⟨e,f⟩
  · exact .inl ⟨congrArg m.node.atIndex e,b.fresh lt f⟩
  exact .inr ⟨b.atHead e,congrArg m.node.atIndex f⟩

theorem move_plug (b : Renames m.node t v) (s : Memorized t m u w)
    (h : plugStep t u r = some p) :
    p.arg < t.size ∧ ∃ a : Fields, plugStep v w (a.move m r) = some (p.rename m.node) := by
  unfold plugStep at h
  split at h
  next tag =>
    split at h
    next ok =>
      cases h
      obtain ⟨lt,e⟩ := move_seed b ok
      refine ⟨lt,seedFields,?_⟩
      rw [plugStep,ite_eq_left (show (seedFields.move m r).op = 20 from tag),ite_eq_left e]
      rfl
    contradiction
  next neq =>
    split at h
    next tag =>
      split at h
      · contradiction
      next q lookup =>
        dsimp only at h
        split at h
        next ok =>
          cases h
          have lt := Saved.valid s lookup
          obtain ⟨d,e,y⟩ := move_lift (p := ⟨r.a,r.b,q.v,q.arg⟩) b s lt ok
          let f := liftFields d e
          refine ⟨lt,f,?_⟩
          rw [plugStep,ite_eq_right (show (f.move m r).op ≠ 20 from neq),
            ite_eq_left (show (f.move m r).op = 21 ∧ (f.move m r).f = 0 from tag)]
          have found : w[(f.move m r).c]? = some (q.rename m.node) := Saved.get s lookup
          rw [found]
          dsimp only
          exact ite_eq_left y
        contradiction
    contradiction

end OathKernel
