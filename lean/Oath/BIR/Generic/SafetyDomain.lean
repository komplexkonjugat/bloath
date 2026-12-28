import Oath.BIR.Generic.Scalar

/- A head forgets temporary equalities. Within a block we also remember
   the source of a copy and the meaning of the last comparison. These
   facts come only from the instruction stream, never from a plan. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq

def Interval.Mem (i : Interval) (v : Nat) := i.lo ≤ v ∧ v ≤ i.hi
def Interval.within (i j : Interval) : Bool := decide (j.lo ≤ i.lo ∧ i.hi ≤ j.hi)

theorem Interval.weaken {i j : Interval} (h : i.Mem v) (sub : i.within j) : j.Mem v := by
  obtain ⟨l,u⟩ := of_decide_eq_true sub
  exact ⟨Nat.le_trans l h.1,Nat.le_trans h.2 u⟩

def full (t : Integer) : Interval := ⟨0,t.modulus-1⟩
theorem full_mem (h : v < t.modulus) : (full t).Mem v :=
  ⟨Nat.zero_le _,Nat.le_sub_one_of_lt h⟩

-- A scalar shape is either unknown (no premise) or a known word.
-- No property of an unknown datum can discharge an operand check.
abbrev Cell := Option Interval
def raw (s : State) (x : Loc) := ((s.frame.get x).bind Datum.asWord).getD 0

def Live (s : State) (x : Loc) (i : Interval) :=
  s.frame.get x = some (.word (raw s x)) ∧ i.Mem (raw s x)

theorem Live.read (h : Live s (.reg r) i) : word s r = some (raw s (.reg r)) := by
  rw [word,h.1]; rfl

structure Difference where
  lower : Loc
  upper : Loc
  gap : Nat
  deriving DecidableEq

def Difference.Holds (d : Difference) (s : State) :=
  raw s d.lower + d.gap ≤ raw s d.upper

inductive Relation where
  | equal | unequal | order (gap : Nat)

structure Constraint where
  x : Loc
  y : Loc
  rel : Relation

def Constraint.Holds (r : Constraint) (s : State) : Prop :=
  match r.rel with
  | .equal => raw s r.x = raw s r.y
  | .unequal => raw s r.x ≠ raw s r.y
  | .order k => raw s r.x + k ≤ raw s r.y

structure Comparison where
  dst : Nat
  yes : Constraint
  no : Constraint

def Comparison.Valid (c : Comparison) (s : State) :=
  (word s c.dst = some 1 → c.yes.Holds s) ∧ (word s c.dst = some 0 → c.no.Holds s)

structure Abstract where
  get : Loc → Cell
  differences : List Difference := []
  source : Loc → Loc := id
  last : Option Comparison := none

structure Satisfies (a : Abstract) (s : State) : Prop where
  live : ∀ x i, a.get x = some i → Live s x i
  relations : ∀ d ∈ a.differences, d.Holds s
  copies : ∀ x, raw s (a.source x) = raw s x
  test : ∀ c, a.last = some c → c.Valid s

structure Head where
  values : List (Loc × Interval)
  differences : List Difference := []

def Head.start (h : Head) : Abstract := ⟨fun x => h.values.lookup x,h.differences,id,none⟩

def Abstract.establishes (a : Abstract) (d : Difference) : Bool :=
  a.differences.any fun r =>
    decide (r.lower = d.lower ∧ r.upper = d.upper ∧ d.gap ≤ r.gap)

theorem Satisfies.established (sat : Satisfies a s) (h : a.establishes d) : d.Holds s := by
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp h
  obtain ⟨l,u,k⟩ := of_decide_eq_true ok
  unfold Difference.Holds
  rw [← l,← u]
  exact Nat.le_trans (Nat.add_le_add_left k _) (sat.relations r mem)

def covers_state (a : Abstract) (h : Head) : Bool :=
  (h.values.all fun (x,i) => (a.get x).any (·.within i)) &&
  h.differences.all a.establishes

theorem covers_state_sound (sat : Satisfies a s) (ok : covers_state a h) :
    Satisfies h.start s := by
  obtain ⟨vs,ds⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,fun d mem => sat.established (List.all_eq_true.mp ds d mem),fun _ => rfl,
    fun _ bad => nomatch bad⟩
  intro x i hit
  have mem : (x,i) ∈ h.values := by
    change h.values.lookup x = some i at hit
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]; exact List.mem_append_right l (.head _)
  have q : (a.get x).any (·.within i) := List.all_eq_true.mp vs _ mem
  cases read : a.get x with
  | none => rw [read] at q; contradiction
  | some j =>
    rw [read] at q
    have v := sat.live _ _ read
    exact ⟨v.1,Interval.weaken v.2 q⟩

-- The optional source and increment are justified by a concrete
-- non-wrapping equality. A consumed source is absent after the write.
structure Write where
  dst : Loc
  kill : Option Loc := none
  origin : Option (Loc × Nat) := none

def Write.frame (w : Write) (x : Loc) := x ≠ w.dst ∧ some x ≠ w.kill
instance (w : Write) (x : Loc) : Decidable (w.frame x) := by unfold Write.frame; infer_instance

def Write.apply (w : Write) (s : State) (v : Nat) := s.write w.dst (.word v) w.kill
def Write.Exact (w : Write) (s : State) (v : Nat) :=
  ∀ x k, w.origin = some (x,k) → v = raw s x + k

variable {w : Write} {s : State} {d r : Difference} {z : Interval}

theorem Write.framed (h : w.frame x) :
    (w.apply s v).frame.get x = s.frame.get x := by
  simp only [apply,Stack.write,Frame.write,ite_eq_right h.1,ite_eq_right h.2]

theorem Write.raw_frame (h : w.frame x) : raw (w.apply s v) x = raw s x := by
  rw [raw,Write.framed h]; rfl

theorem Write.raw_dst (w : Write) (s : State) (v : Nat) : raw (w.apply s v) w.dst = v := by
  simp [raw,apply,Stack.write,Frame.write,Datum.asWord]

def Write.transport (w : Write) (d : Difference) : List Difference :=
  let keep := if w.frame d.lower ∧ w.frame d.upper then [d] else []
  match w.origin with
  | none => keep
  | some (x,k) =>
    let up := if d.upper = x ∧ w.frame d.lower then [⟨d.lower,w.dst,d.gap⟩] else []
    let low := if d.lower = x ∧ w.frame d.upper ∧ k ≤ d.gap then [⟨w.dst,d.upper,d.gap-k⟩] else []
    keep ++ up ++ low

theorem Write.transport_sound (eq : w.Exact s v) (old : d.Holds s)
    (mem : r ∈ w.transport d) : r.Holds (w.apply s v) := by
  have keep (m : r ∈ (if w.frame d.lower ∧ w.frame d.upper then [d] else [])) :
      r.Holds (w.apply s v) := by
    split at m
    · next f =>
      obtain rfl := List.mem_singleton.mp m
      unfold Difference.Holds
      rw [raw_frame f.1,raw_frame f.2]
      exact old
    · contradiction
  unfold transport at mem
  cases hit : w.origin with
  | none => rw [hit] at mem; exact keep mem
  | some o =>
    obtain ⟨x,k⟩ := o
    rw [hit] at mem
    have value := eq x k hit
    simp only [List.mem_append] at mem
    rcases mem with (m|m)|m
    · exact keep m
    · split at m
      · next h =>
        obtain rfl := List.mem_singleton.mp m
        simp only [Difference.Holds,raw_frame h.2,raw_dst,value,← h.1]
        exact Nat.le_trans old (Nat.le_add_right ..)
      · contradiction
    · split at m
      · next h =>
        obtain rfl := List.mem_singleton.mp m
        simp only [Difference.Holds,raw_frame h.2.1,raw_dst,value,← h.1,
          Nat.add_assoc,Nat.add_sub_of_le h.2.2]
        exact old
      · contradiction

-- Mirror the producer's comparison_location: only a direct read of a
-- slot can stand for that slot. A take or any slot write ends the search.
-- Other equalities can still transport differences independently.
def Write.resetsCopies (w : Write) := w.kill.isSome || (w.dst matches .slot _)

def Write.alias (w : Write) (a : Abstract) (y : Loc) : Loc :=
  if w.resetsCopies then y
  else if y = w.dst then
    match w.origin with
    | some (.slot i,0) => if w.frame (.slot i) then .slot i else y
    | _ => y
  else
    let src := a.source y
    if w.frame y ∧ w.frame src then src else y

theorem Write.alias_sound (sat : Satisfies a s) (eq : w.Exact s v) (y : Loc) :
    raw (w.apply s v) (w.alias a y) = raw (w.apply s v) y := by
  unfold alias
  split
  · rfl
  split
  · next e =>
    subst y
    split
    · next i h =>
      split
      · next f => rw [raw_frame f,raw_dst,eq (.slot i) 0 h,Nat.add_zero]
      · rfl
    · rfl
  · dsimp only
    split
    · next h => rw [raw_frame h.1,raw_frame h.2,sat.copies]
    · rfl

def Write.update (w : Write) (a : Abstract) (z : Interval) : Abstract :=
  { get := fun y => if y = w.dst then some z else if some y = w.kill then none else a.get y
    differences := a.differences.flatMap w.transport
    source := w.alias a }

theorem Write.sound (sat : Satisfies a s) (eq : w.Exact s v) (out : z.Mem v) :
    Satisfies (w.update a z) (w.apply s v) := by
  refine ⟨?_,?_,w.alias_sound sat eq,fun _ bad => nomatch bad⟩
  · intro x i h
    simp only [update] at h
    split at h
    · next e =>
      subst x; cases h
      rw [Live,raw_dst]
      exact ⟨by simp [apply,Stack.write,Frame.write],out⟩
    · next ne =>
      split at h
      · contradiction
      · next nk =>
        have f : w.frame x := ⟨ne,nk⟩
        rw [Live,raw_frame f,framed f]
        exact sat.live _ _ h
  · intro r mem
    obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp mem
    exact Write.transport_sound eq (sat.relations d hd) m

end Oath.BIR.Generic.Safety
