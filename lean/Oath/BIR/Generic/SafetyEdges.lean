import Oath.BIR.Generic.SafetyDomain

/- A branch can only use a comparison whose result is still the branch
   operand. Both successors are checked, including apparently impossible
   ones. No edge is deleted on the strength of interval arithmetic. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

variable {i j : Interval} {s : State} {a : Abstract} {r : Constraint}

def Interval.exclude (i j : Interval) : Interval :=
  if j.lo = j.hi ∧ i.lo < i.hi then
    if i.lo = j.lo then ⟨i.lo+1,i.hi⟩
    else if i.hi = j.lo then ⟨i.lo,i.hi-1⟩
    else i
  else i

theorem Interval.exclude_sound (x : i.Mem u) (y : j.Mem v) (ne : u ≠ v) :
    (i.exclude j).Mem u := by
  unfold exclude
  split
  · next h =>
    have eq := Nat.le_antisymm y.1 (Nat.le_trans y.2 (Nat.le_of_eq h.1.symm))
    split
    · next e =>
      exact ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne x.1
        (fun same => ne (same.symm.trans (e.trans eq)))),x.2⟩
    · split
      · next e =>
        exact ⟨x.1,Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne x.2
          (fun same => ne (same.trans (e.trans eq))))⟩
      · exact x
  · exact x

def Abstract.narrow (a : Abstract) (x y : Loc) (i j : Interval)
    (ds : List Difference := []) : Abstract :=
  {a with get := fun z => if z = x then some i else if z = y then some j else a.get z,
          differences := ds ++ a.differences}

theorem Satisfies.narrow (sat : Satisfies a s mem) (left : Live mem s x i) (right : Live mem s y j)
    (ds : List Difference := []) (ok : ∀ d ∈ ds, d.Holds mem s := by simp) :
    Satisfies (a.narrow x y i j ds) s mem := by
  refine ⟨?_,?_,sat.copies,sat.test,sat.storage⟩
  · intro l b h
    simp only [Abstract.narrow] at h
    split at h
    · next e => subst l; cases h; exact left
    · split at h
      · next e => subst l; cases h; exact right
      · exact sat.live _ _ h
  · intro d mem
    exact (List.mem_append.mp mem).elim (ok d) (sat.relations d)

-- In i < n, the same n must still be bounded by the current extent.
def Abstract.edgeFacts (a : Abstract) (x y : Loc) (k : Nat) : List Difference :=
  ⟨x,y,k⟩ :: a.differences.filterMap fun d =>
    if d.lower = y ∧ (a.objects d.upper).isSome then some ⟨x,d.upper,k⟩ else none

theorem Satisfies.edgeFacts (sat : Satisfies a s mem) (lt : raw mem s x + k ≤ raw mem s y) :
    ∀ d ∈ a.edgeFacts x y k, d.Holds mem s := by
  intro d h
  rcases List.mem_cons.mp h with rfl|h
  · exact lt
  obtain ⟨old,member,eq⟩ := List.mem_filterMap.mp h
  split at eq
  · next valid =>
    cases eq
    rw [← valid.1] at lt
    exact Nat.le_trans lt (Nat.le_trans (Nat.le_add_right ..) (sat.relations _ member))
  · contradiction

def refine (a : Abstract) (r : Constraint) : Abstract :=
  match a.get r.x,a.get r.y with
  | some i,some j =>
    match r.rel with
    | .equal =>
      let meet : Interval := ⟨max i.lo j.lo,min i.hi j.hi⟩
      if meet.lo ≤ meet.hi then a.narrow r.x r.y meet meet else a
    | .unequal => a.narrow r.x r.y (i.exclude j) (j.exclude i)
    | .order k =>
      if i.lo + k ≤ j.hi then
        a.narrow r.x r.y ⟨i.lo,min i.hi (j.hi-k)⟩ ⟨max j.lo (i.lo+k),j.hi⟩ (a.edgeFacts r.x r.y k)
      else a
  | _,_ => a

theorem refine_sound (sat : Satisfies a s mem) (holds : r.Holds mem s) : Satisfies (refine a r) s mem := by
  unfold refine
  split
  · next i j xi yj =>
    have x := sat.live _ _ xi
    have y := sat.live _ _ yj
    unfold Constraint.Holds at holds
    cases rel : r.rel with
    | equal =>
      rw [rel] at holds
      change raw mem s r.x = raw mem s r.y at holds
      have mem : Interval.Mem ⟨max i.lo j.lo,min i.hi j.hi⟩ (raw mem s r.x) :=
        ⟨Nat.max_le.mpr ⟨x.2.1,holds.symm ▸ y.2.1⟩,Nat.le_min.mpr ⟨x.2.2,holds.symm ▸ y.2.2⟩⟩
      dsimp only
      split
      · exact sat.narrow ⟨x.1,mem⟩ ⟨y.1,holds ▸ mem⟩
      · exact sat
    | unequal =>
      rw [rel] at holds
      change raw mem s r.x ≠ raw mem s r.y at holds
      exact sat.narrow ⟨x.1,Interval.exclude_sound x.2 y.2 holds⟩
        ⟨y.1,Interval.exclude_sound y.2 x.2 (Ne.symm holds)⟩
    | order k =>
      rw [rel] at holds
      change raw mem s r.x + k ≤ raw mem s r.y at holds
      dsimp only
      split
      · refine sat.narrow (i := ⟨i.lo,min i.hi (j.hi-k)⟩) (j := ⟨max j.lo (i.lo+k),j.hi⟩)
          ⟨x.1,x.2.1,Nat.le_min.mpr ⟨x.2.2,
          Nat.le_sub_of_add_le (Nat.le_trans holds y.2.2)⟩⟩
          ⟨y.1,Nat.max_le.mpr ⟨y.2.1,Nat.le_trans (Nat.add_le_add_right x.2.1 k) holds⟩,y.2.2⟩
          _ (sat.edgeFacts holds)
      · exact sat
  · exact sat

def edge (a : Abstract) (c : Nat) (yes : Bool) : Abstract :=
  match a.last with
  | none => a
  | some t => if t.dst = c then refine a (if yes then t.yes else t.no) else a

def cover_edge (a : Abstract) (c : Nat) (yes : Bool) (head : Head) : Bool :=
  covers_state (edge a c yes) head

theorem cover_edge_sound (sat : Satisfies a s mem) (taken : word s c = some yes.toNat)
    (ok : cover_edge a c yes h) : Satisfies h.start s mem := by
  apply covers_state_sound _ ok
  unfold edge
  split
  · exact sat
  · next t e =>
    split
    · next same =>
      subst c
      apply refine_sound sat
      cases yes
      · exact (sat.test _ e).2 taken
      · exact (sat.test _ e).1 taken
    · exact sat

end Oath.BIR.Generic.Safety
