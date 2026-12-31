import OathKernel.Plan

/- A position assigned to a history is retained on extension. Reaching
   a single history uses only finitely many replies. No choice of a
   strategy for all histories is involved. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

structure Assignment (r : Game) (x : Tree) where
  val : Tree → Option Tree
  base : val .nil = some x
  wins : ∀ h y, val h = some y → Win r y
  legal : ∀ a h z, val (.fork a h) = some z → ∃ y, val h = some y ∧ r y a z

section
variable {r : Game} {h x y z : Tree} {u t s : Assignment r x}

def Assignment.initial (e : Win r x) : Assignment r x where
  val h := if h = .nil then some x else none
  base := rfl
  wins := by
    intro h y q
    cases h
    · obtain rfl := Option.some.inj (show some x = some y from q)
      exact e
    contradiction
  legal := by intro a h z q; contradiction

def Retains (u t : Assignment r x) :=
  ∀ h y, u.val h = some y → t.val h = some y

theorem Retains.self (u : Assignment r x) : Retains u u := fun _ _ => id

theorem Retains.trans : Retains u t → Retains t s → Retains u s :=
  fun a b i j e => b i j (a i j e)

theorem Assignment.next (e : u.val h = some y) (a : Tree) :
    ∃ t z, Retains u t ∧ t.val (.fork a h) = some z ∧ r y a z := by
  cases f : u.val (.fork a h) with
  | some z =>
    obtain ⟨y',b,g⟩ := u.legal a h z f
    obtain rfl := Option.some.inj (e.symm.trans b)
    exact ⟨u,z,.self _,f,g⟩
  | none =>
    obtain ⟨z,g,w⟩ := win_step.mp (u.wins h y e) a
    let v := fun i => if i = .fork a h then some z else u.val i
    have keep (i j) (b : u.val i = some j) : v i = some j := by
      have ne : i ≠ .fork a h := by intro q; rw [q,f] at b; contradiction
      exact (ite_eq_right ne).trans b
    have wins (i j) (b : v i = some j) : Win r j := by
      by_cases q : i = .fork a h
      · obtain rfl := Option.some.inj ((ite_eq_left q).symm.trans b)
        exact w
      exact u.wins _ _ ((ite_eq_right q).symm.trans b)
    have legal (b i j) (p : v (.fork b i) = some j) : ∃ k, v i = some k ∧ r k b j := by
      by_cases q : Tree.fork b i = .fork a h
      · obtain rfl := Option.some.inj ((ite_eq_left q).symm.trans p)
        obtain ⟨rfl,rfl⟩ := Tree.fork.inj q
        exact ⟨y,keep _ _ e,g⟩
      obtain ⟨k,d,l⟩ := u.legal _ _ _ ((ite_eq_right q).symm.trans p)
      exact ⟨k,keep _ _ d,l⟩
    exact ⟨⟨v,keep _ _ u.base,wins,legal⟩,z,keep,ite_eq_left rfl,g⟩

theorem Assignment.reach (u : Assignment r x) (h : Tree) :
    ∃ v y, Retains u v ∧ v.val h = some y := by
  induction h with
  | nil => exact ⟨u,x,.self _,u.base⟩
  | fork a h _ ih =>
    obtain ⟨v,y,b,f⟩ := ih
    obtain ⟨t,z,g,k,_⟩ := Assignment.next f a
    exact ⟨t,z,b.trans g,k⟩

end

def assignments (p : Predicate) (x : Tree) : Worlds (Assignment (boardAt p) x) p where
  le := Retains
  refl := Retains.self
  trans := Retains.trans
  value u := packPred (fun e => u.val e.left = some e.right) p
  extendsAt _ _ := .rfl

variable {W : Type} {p : Predicate} {K : Worlds W p} {v w : W} {c h x y z : Tree}

theorem assignments_plan (u : Assignment (boardAt p) x) : LocalPlan (assignments p x) x u := by
  intro h a t _
  obtain ⟨s,y,k,d⟩ := t.reach h
  obtain ⟨q,z,l,b,g⟩ := Assignment.next d a
  refine ⟨q,k.trans l,y,z,g,Often.of_persistent _ ?_,?_,?_⟩
  · intro j e i f
    exact f _ _ (e _ _ b)
  · rintro rfl
    exact Option.some.inj (d.symm.trans s.base)
  intro i
  apply Often.of_persistent
  intro j e
  by_cases eq : i = y
  · exact .inr eq
  left
  refine Often.of_persistent _ ?_
  intro m f n r a
  exact eq (Option.some.inj (a.symm.trans (r _ _ (f _ _ (e _ _ (l _ _ d))))))

theorem Known.agrees (a : Known K true (recordAt h z) w)
    (b : ∀ b, Often K w (fun t => Often K t (Known K false (recordAt h b)) ∨ b = y)) :
    z = y := by
  obtain ⟨v,t,l|eq⟩ := (b z).now
  · obtain ⟨u,k,d⟩ := l.now
    exact False.elim (d _ (K.refl u) (a _ (K.trans t k)))
  exact eq

theorem LocalPlan.later (a : LocalPlan K x w) (b : K.le w v) : LocalPlan K x v :=
  fun _ _ => (a _ _).later b

theorem LocalPlan.wins (a : LocalPlan K x w) : Win (boardAt p) x := by
  let P := fun y => ∃ v h, LocalPlan K x v ∧
    ((h = .nil ∧ y = x) ∨ Known K true (recordAt h y) v)
  apply win_by (P := P) _ ⟨w,.nil,a,.inl ⟨rfl,rfl⟩⟩
  rintro y ⟨s,h,q,b⟩ i
  obtain ⟨t,e,j,z,g,l,f,k⟩ := (q h i).now
  have eq : y = j := by
    rcases b with ⟨r,d⟩|r
    · exact d.trans (f r).symm
    exact (r.later e).agrees k
  obtain ⟨u,d,m⟩ := l.now
  exact ⟨z,eq.symm ▸ (show boardAt p j i z from g),u,_,q.later (K.trans e d),.inr m⟩

theorem Template.play (e : Template c) (p : Predicate) (x : Tree) :
    signedWin true p true c x ↔ Win (boardAt p) x := by
  rw [forcing_exact]
  constructor
  · rintro ⟨_,K,w,h⟩
    exact ((e.2 K x w).mp h.dense).wins
  intro h
  obtain ⟨v,_,b⟩ := ((e.2 ..).mpr (assignments_plan (Assignment.initial h))).now
  exact ⟨_,assignments p x,v,b⟩

end OathKernel
