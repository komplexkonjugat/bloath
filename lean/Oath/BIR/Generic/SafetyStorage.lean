import Oath.BIR.Generic.SafetyTransfer

/- A word observation and an extent observation can be equal without
   being interchangeable operands. Preserve the inequality in both
   directions, but never turn a length read into a scalar slot alias. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

variable {s : State} {m : Memory} {a : Abstract} {x y : Loc} {w : Write} {b : Object}

def Abstract.link (a : Abstract) (x y : Loc) : Abstract :=
  {a with differences := ⟨x,y,0⟩ :: ⟨y,x,0⟩ :: a.differences}

theorem Satisfies.link (sat : Satisfies a s m) (eq : raw m s x = raw m s y) :
    Satisfies (a.link x y) s m := by
  refine ⟨sat.live,?_,sat.copies,sat.test,sat.storage⟩
  intro d h
  rcases List.mem_cons.mp h with rfl|h
  · exact Nat.le_of_eq eq
  rcases List.mem_cons.mp h with rfl|h
  · exact Nat.le_of_eq eq.symm
  exact sat.relations d h

def Abstract.detach (a : Abstract) (x : Loc) : Abstract :=
  {a with source := fun y => if y = x then y else a.source y}

theorem Satisfies.detach (sat : Satisfies a s m) (x : Loc) : Satisfies (a.detach x) s m := by
  refine ⟨sat.live,sat.relations,?_,sat.test,sat.storage⟩
  intro y
  simp only [Abstract.detach]
  split
  · rfl
  · exact sat.copies y

def readLength (a : Abstract) (d slot : Nat) (z : Interval) :=
  let w : Write := {dst := .reg d,origin := some (.slot slot,0)}
  ((w.update a z).detach (.reg d)).link (.reg d) (.slot slot)

theorem length_sound (sat : Satisfies a s m) (get : a.objects (.slot slot) = some b)
    (sub : b.length.within z) (d : Nat) :
    Satisfies (readLength a d slot z) (write s d (raw m s (.slot slot))) m := by
  let w : Write := {dst := .reg d,origin := some (.slot slot,0)}
  have eq : w.Exact m s (raw m s (.slot slot)) := by intro x k h; cases h; rfl
  have live := Interval.weaken (sat.storage _ _ get).2 sub
  apply ((Write.sound sat eq live).detach (.reg d)).link
  simp [raw,Write.apply,Write.set,Stack.write,Frame.write,w,amount]

theorem Write.object_sound (sat : Satisfies a s m) (eq : w.Exact m s (amount m v))
    (typed : Typed m w.dst b.kind v) (range : b.length.Mem (amount m v)) :
    Satisfies (w.install a none (some b)) (w.set s v) m := by
  refine install_sound sat eq (fun _ bad => nomatch bad) ?_
  intro c h
  cases h
  rw [Stored,raw_dst]
  exact ⟨⟨v,by simp [set,Stack.write,Frame.write],typed⟩,range⟩

def replace (a : Abstract) (dst : Loc) (b : Object) :=
  Write.install {dst} a none (some b)

theorem replace_sound (sat : Satisfies a s m) (typed : Typed m x b.kind v)
    (range : b.length.Mem (amount m v)) :
    Satisfies (replace a x b) (s.write x v) m :=
  Write.object_sound (w := {dst := x}) sat (fun _ _ bad => nomatch bad) typed range

def moveWrite (dst src : Loc) (take : Bool) : Write :=
  ⟨dst,if take then some src else none,some (src,0)⟩

def moveObject (a : Abstract) (dst src : Loc) (take : Bool) (b : Object) :=
  let next := (moveWrite dst src take).install a none (some b)
  if take then next else next.link dst src

theorem move_sound (sat : Satisfies a s m) (get : a.objects x = some b)
    (ok : b.kind.movable) (sub : b.length.within z) (y : Loc) (take : Bool) :
    ∃ v, s.frame.get x = some v ∧
      Satisfies (moveObject a y x take {b with length := z})
        (s.write y v (if take then some x else none)) m := by
  obtain ⟨⟨v,read,typed⟩,range⟩ := sat.storage _ _ get
  have value : raw m s x = amount m v := by rw [raw,read]; rfl
  have eq : (moveWrite y x take).Exact m s (amount m v) := by
    intro u k h; cases h; exact value.symm
  rw [value] at range
  have next := Write.object_sound (b := {b with length := z}) sat eq
    (typed.move ok) (Interval.weaken range sub)
  refine ⟨v,read,?_⟩
  cases take
  · apply next.link
    by_cases same : x = y
    · rw [same]
    · simp [raw,Write.set,moveWrite,Stack.write,Frame.write,same,read]
  · exact next

-- A field read has a concrete result but no length or ownership fact.
def forget (a : Abstract) (x : Loc) := Write.install {dst := x} a none none

theorem forget_sound (sat : Satisfies a s m) (x : Loc) (v : Datum) :
    Satisfies (forget a x) (s.write x v) m :=
  Write.install_sound (w := {dst := x}) (v := v) sat
    (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

theorem release_sound (sat : Satisfies a s m) (slot : Nat) :
    Satisfies (forget a (.slot slot)) (release s slot) m := by
  let w : Write := {dst := .slot slot}
  have frame {x} (h : x ≠ Loc.slot slot) : (release s slot).frame.get x = s.frame.get x := by
    simp [release,h]
  refine ⟨?_,?_,fun _ => rfl,(fun _ bad => nomatch bad),?_⟩
  · intro x i h
    by_cases eq : x = .slot slot
    · simp [forget,Write.install,eq] at h
    · simp only [Live,raw,frame eq]
      exact sat.live _ _ (by simpa [forget,Write.install,eq] using h)
  · intro r h
    obtain ⟨d,hd,keep⟩ := List.mem_flatMap.mp h
    change r ∈ (if w.frame d.lower ∧ w.frame d.upper then [d] else []) at keep
    split at keep
    · next f =>
      obtain rfl := List.mem_singleton.mp keep
      simp only [Difference.Holds,raw,frame f.1.1,frame f.2.1]
      exact sat.relations _ hd
    · contradiction
  · intro x c h
    by_cases eq : x = .slot slot
    · simp [forget,Write.install,eq] at h
    · simp only [Stored,raw,frame eq]
      exact sat.storage _ _ (by simpa [forget,Write.install,eq] using h)

-- A successful element store changes no length. It ends comparison and
-- copy provenance, and only the typed contents of the owner may change.
def Abstract.stored (a : Abstract) : Abstract := {a with source := id,last := none}

theorem Satisfies.overwrite (sat : Satisfies a s m) (get : a.objects x = some b)
    (typed : Typed m x b.kind v) (size : amount m v = raw m s x) :
    Satisfies a.stored (s.write x v) m := by
  have same (y : Loc) : raw m (s.write x v) y = raw m s y := by
    by_cases eq : y = x
    · subst y; exact (Write.raw_dst {dst := x} s v m).trans size
    · exact Write.raw_frame (w := {dst := x}) ⟨eq,by nofun⟩
  refine ⟨?_,?_,fun _ => rfl,(fun _ bad => nomatch bad),?_⟩
  · intro y i hit
    have old := sat.live _ _ hit
    by_cases eq : y = x
    · subst y
      obtain ⟨⟨u,read,valid⟩,_⟩ := sat.storage _ _ get
      rw [old.1] at read
      cases read
      generalize b.kind = k at valid
      cases valid
    · rw [Live,same,(assign_frame s x y v eq).1]; exact old
  · intro d h
    rw [Difference.Holds,same,same]
    exact sat.relations d h
  · intro y c hit
    have old := sat.storage _ _ hit
    rw [Stored,same]
    by_cases eq : y = x
    · subst y
      cases Option.some.inj (get.symm.trans hit)
      exact ⟨⟨v,by simp [Stack.write,Frame.write],typed⟩,old.2⟩
    · rw [(assign_frame s x y v eq).1]; exact old

theorem heap_cells (grant : m.region t slot k = some r) (ix : i < r.size)
    (small : v < 2^r.width) (live : m.region u q h = some b')
    (cells : ∀ j, j < b'.size → m.heap (b'.base+j) < 2^b'.width) :
    ∀ j, j < b'.size → (m.write r i v).heap (b'.base+j) < 2^b'.width := by
  intro j hj
  by_cases eq : b'.base+j = r.base+i
  · have left : r.owns (r.base+i) := ⟨Nat.le_add_right ..,Nat.add_lt_add_left ix _⟩
    have right : b'.owns (b'.base+j) := ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩
    have same := (Memory.exclusive grant live left (eq ▸ right)).2.2.2
    rw [eq,← same]
    change storeByte m.heap (r.base+i) v (r.base+i) < _
    rw [load_store_same]; exact small
  · change storeByte m.heap (r.base+i) v (b'.base+j) < _
    rw [load_store_other _ _ _ _ eq]; exact cells j hj

theorem Satisfies.heap (sat : Satisfies a s m) (grant : m.region t slot k = some r)
    (ix : i < r.size) (small : v < 2^r.width) :
    Satisfies a.stored (advance s) (m.write r i v) := by
  have same (x : Loc) : raw (m.write r i v) (advance s) x = raw m s x := by
    unfold raw
    change ((s.frame.get x).map _).getD 0 = _
    cases s.frame.get x with
    | none => rfl
    | some val => cases val <;> rfl
  refine ⟨?_,?_,fun _ => rfl,(fun _ bad => nomatch bad),?_⟩
  · intro x i h; rw [Live,same]; exact sat.live _ _ h
  · intro d h; rw [Difference.Holds,same,same]; exact sat.relations _ h
  · intro x obj h
    obtain ⟨⟨u,read,typed⟩,range⟩ := sat.storage _ _ h
    rw [Stored,same]
    refine ⟨⟨u,read,?_⟩,range⟩
    generalize obj.kind = c at typed ⊢
    cases typed with
    | owned n cells => exact .owned n cells
    | slice n e cells => exact .slice n e cells
    | buffer n cells => exact .buffer n cells
    | sequenceLoan live e cells => exact .sequenceLoan live e (heap_cells grant ix small live cells)
    | bufferLoan live cells => exact .bufferLoan live (heap_cells grant ix small live cells)

end Oath.BIR.Generic.Safety
