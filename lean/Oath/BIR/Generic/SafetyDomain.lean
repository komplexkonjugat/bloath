import Oath.BIR.Generic.Loans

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

-- A difference denotes words or live lengths. The default is immaterial:
-- a guard must independently establish availability at both endpoints.
def amount (mem : Memory) : Datum → Nat
  | .word v => v
  | .owned _ n _ | .buffer _ n _ => n
  | .slice _ xs => xs.length
  | .loan t => ((mem.loans.rights.live t).map Region.size).getD 0
  | _ => 0

def raw (mem : Memory) (s : State) (x : Loc) :=
  ((s.frame.get x).map (amount mem)).getD 0

inductive Container where
  | seq (shape : Shape)
  | buf (width : Nat) (shared : Bool)
  deriving DecidableEq

def Container.width : Container → Nat
  | .seq t => t.width
  | .buf w _ => w

def Container.extent : Container → Option Nat
  | .seq ⟨_,.owned n⟩ => some n
  | .seq ⟨_,.slice e⟩ | .seq ⟨_,.loan e⟩ => e
  | .buf .. => none

def Container.movable : Container → Bool
  | .seq ⟨_,.loan _⟩ | .buf _ true => false
  | _ => true

def Container.writable : Container → Bool
  | .seq ⟨_,.slice _⟩ => false
  | _ => true

def Container.loan (w : Nat) : LoanKind → Option Nat → Container
  | .sequence,e => .seq ⟨w,.loan e⟩
  | .buffer,_ => .buf w true

def Words (w n : Nat) (a : Nat → Datum) :=
  ∀ i, i < n → ∃ v, a i = .word v ∧ v < 2^w

-- A ticket is bound to the exact slot and the current rights. A field
-- reference is deliberately absent: it cannot supply an owner or a loan.
inductive Typed (m : Memory) : Loc → Container → Datum → Prop where
  | owned (size : n < 2^64) (cells : ∀ i, i < n → a i < 2^w) :
      Typed m x (.seq ⟨w,.owned n⟩) (.owned w n a)
  | slice (size : xs.length < 2^64) (extent : e = none ∨ e = some xs.length)
      (cells : ∀ i, i < xs.length → sliceWord xs i < 2^w) :
      Typed m x (.seq ⟨w,.slice e⟩) (.slice w xs)
  | buffer (size : n < 2^64) (cells : Words w n a) :
      Typed m x (.buf w false) (.buffer (.word w) n a)
  | sequenceLoan (live : m.region t slot .sequence = some r)
      (extent : e = none ∨ e = some r.size)
      (cells : ∀ i, i < r.size → m.heap (r.base+i) < 2^r.width) :
      Typed m (.slot slot) (.seq ⟨r.width,.loan e⟩) (.loan t)
  | bufferLoan (live : m.region t slot .buffer = some r)
      (cells : ∀ i, i < r.size → m.heap (r.base+i) < 2^r.width) :
      Typed m (.slot slot) (.buf r.width true) (.loan t)

theorem Typed.move (ty : Typed m x k v) (ok : k.movable) : Typed m y k v := by
  cases ty with
  | owned n cells => exact .owned n cells
  | slice n e cells => exact .slice n e cells
  | buffer n cells => exact .buffer n cells
  | sequenceLoan | bufferLoan => contradiction

structure Object where
  kind : Container
  length : Interval
  deriving DecidableEq

def Stored (m : Memory) (s : State) (x : Loc) (b : Object) :=
  (∃ v, s.frame.get x = some v ∧ Typed m x b.kind v) ∧ b.length.Mem (raw m s x)

def Live (mem : Memory) (s : State) (x : Loc) (i : Interval) :=
  s.frame.get x = some (.word (raw mem s x)) ∧ i.Mem (raw mem s x)

theorem Live.read (h : Live mem s (.reg r) i) : word s r = some (raw mem s (.reg r)) := by
  rw [word,h.1]; rfl

structure Difference where
  lower : Loc
  upper : Loc
  gap : Nat
  deriving DecidableEq

def Difference.Holds (d : Difference) (mem : Memory) (s : State) :=
  raw mem s d.lower + d.gap ≤ raw mem s d.upper

inductive Relation where
  | equal | unequal | order (gap : Nat)

structure Constraint where
  x : Loc
  y : Loc
  rel : Relation

def Constraint.Holds (r : Constraint) (mem : Memory) (s : State) : Prop :=
  match r.rel with
  | .equal => raw mem s r.x = raw mem s r.y
  | .unequal => raw mem s r.x ≠ raw mem s r.y
  | .order k => raw mem s r.x + k ≤ raw mem s r.y

structure Comparison where
  dst : Nat
  yes : Constraint
  no : Constraint

def Comparison.Valid (c : Comparison) (mem : Memory) (s : State) :=
  (word s c.dst = some 1 → c.yes.Holds mem s) ∧ (word s c.dst = some 0 → c.no.Holds mem s)

structure Abstract where
  get : Loc → Cell
  differences : List Difference := []
  source : Loc → Loc := id
  last : Option Comparison := none
  objects : Loc → Option Object := fun _ => none

structure Satisfies (a : Abstract) (s : State) (mem : Memory) : Prop where
  live : ∀ x i, a.get x = some i → Live mem s x i
  relations : ∀ d ∈ a.differences, d.Holds mem s
  copies : ∀ x, raw mem s (a.source x) = raw mem s x
  test : ∀ c, a.last = some c → c.Valid mem s
  storage : ∀ x b, a.objects x = some b → Stored mem s x b

structure Head where
  values : List (Loc × Interval)
  differences : List Difference := []
  objects : List (Loc × Object) := []

def Head.start (h : Head) : Abstract :=
  ⟨fun x => h.values.lookup x,h.differences,id,none,fun x => h.objects.lookup x⟩

def Abstract.establishes (a : Abstract) (d : Difference) : Bool :=
  a.differences.any fun r =>
    decide (r.lower = d.lower ∧ r.upper = d.upper ∧ d.gap ≤ r.gap)

theorem Satisfies.established (sat : Satisfies a s mem) (h : a.establishes d) : d.Holds mem s := by
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp h
  obtain ⟨l,u,k⟩ := of_decide_eq_true ok
  unfold Difference.Holds
  rw [← l,← u]
  exact Nat.le_trans (Nat.add_le_add_left k _) (sat.relations r mem)

-- A head can narrow either endpoint of a length using a still-live
-- inequality and the corresponding word interval on this incoming edge.
def Abstract.coversObject (a : Abstract) (x : Loc) (b : Object) : Bool :=
  (a.objects x).any fun c =>
    decide (c.kind = b.kind) &&
    (decide (b.length.lo ≤ c.length.lo) || a.differences.any fun d =>
      decide (d.upper = x) && (a.get d.lower).any fun j => decide (b.length.lo ≤ j.lo)) &&
    (decide (c.length.hi ≤ b.length.hi) || a.differences.any fun d =>
      decide (d.lower = x) && (a.get d.upper).any fun j => decide (j.hi ≤ b.length.hi))

theorem Satisfies.coversObject (sat : Satisfies a s m) (ok : a.coversObject x b) :
    Stored m s x b := by
  obtain ⟨c,hit,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨pair,hi⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨same,lo⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨typed,l,u⟩ := sat.storage x c hit
  refine ⟨by rw [← of_decide_eq_true same]; exact typed,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp lo with h|h
    · exact Nat.le_trans (of_decide_eq_true h) l
    obtain ⟨d,mem,rel⟩ := List.any_eq_true.mp h
    obtain ⟨eq,r⟩ := Bool.and_eq_true_iff.mp rel
    obtain ⟨j,get,le⟩ := (Option.any_eq_true ..).mp r
    rw [← of_decide_eq_true eq]
    exact Nat.le_trans (of_decide_eq_true le) (Nat.le_trans (sat.live _ _ get).2.1
      (Nat.le_trans (Nat.le_add_right ..) (sat.relations d mem)))
  · rcases Bool.or_eq_true_iff.mp hi with h|h
    · exact Nat.le_trans u (of_decide_eq_true h)
    obtain ⟨d,mem,rel⟩ := List.any_eq_true.mp h
    obtain ⟨eq,r⟩ := Bool.and_eq_true_iff.mp rel
    obtain ⟨j,get,le⟩ := (Option.any_eq_true ..).mp r
    rw [← of_decide_eq_true eq]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (sat.relations d mem)
      (Nat.le_trans (sat.live _ _ get).2.2 (of_decide_eq_true le)))

def covers_state (a : Abstract) (h : Head) : Bool :=
  (h.values.all fun (x,i) => (a.get x).any (·.within i)) &&
  (h.objects.all fun (x,b) => a.coversObject x b) &&
  h.differences.all a.establishes

theorem covers_state_sound (sat : Satisfies a s mem) (ok : covers_state a h) :
    Satisfies h.start s mem := by
  obtain ⟨pair,ds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vs,os⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨?_,fun d mem => sat.established (List.all_eq_true.mp ds d mem),fun _ => rfl,
    (fun _ bad => nomatch bad),?_⟩
  case refine_2 =>
    intro x b hit
    change h.objects.lookup x = some b at hit
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    have member : (x,b) ∈ h.objects := by rw [eq]; exact List.mem_append_right l (.head _)
    exact sat.coversObject (List.all_eq_true.mp os _ member)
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

def Write.set (w : Write) (s : State) (v : Datum) := s.write w.dst v w.kill
def Write.apply (w : Write) (s : State) (v : Nat) := w.set s (.word v)
def Write.Exact (w : Write) (mem : Memory) (s : State) (v : Nat) :=
  ∀ x k, w.origin = some (x,k) → v = raw mem s x + k

variable {w : Write} {s : State} {d r : Difference} {z : Interval}

theorem Write.framed (h : w.frame x) :
    (w.set s v).frame.get x = s.frame.get x := by
  simp only [set,Stack.write,Frame.write,ite_eq_right h.1,ite_eq_right h.2]

theorem Write.raw_frame (h : w.frame x) : raw mem (w.set s v) x = raw mem s x := by
  rw [raw,Write.framed h]; rfl

theorem Write.raw_dst (w : Write) (s : State) (v : Datum) (mem : Memory) : raw mem (w.set s v) w.dst = amount mem v := by
  simp [raw,set,Stack.write,Frame.write]

def Write.transport (w : Write) (d : Difference) : List Difference :=
  let keep := if w.frame d.lower ∧ w.frame d.upper then [d] else []
  match w.origin with
  | none => keep
  | some (x,k) =>
    let up := if d.upper = x ∧ w.frame d.lower then [⟨d.lower,w.dst,d.gap⟩] else []
    let low := if d.lower = x ∧ w.frame d.upper ∧ k ≤ d.gap then [⟨w.dst,d.upper,d.gap-k⟩] else []
    keep ++ up ++ low

theorem Write.transport_sound (eq : w.Exact mem s (amount mem v)) (old : d.Holds mem s)
    (member : r ∈ w.transport d) : r.Holds mem (w.set s v) := by
  have keep (m : r ∈ (if w.frame d.lower ∧ w.frame d.upper then [d] else [])) :
      r.Holds mem (w.set s v) := by
    split at m
    · next f =>
      obtain rfl := List.mem_singleton.mp m
      unfold Difference.Holds
      rw [raw_frame f.1,raw_frame f.2]
      exact old
    · contradiction
  unfold transport at member
  cases hit : w.origin with
  | none => rw [hit] at member; exact keep member
  | some o =>
    obtain ⟨x,k⟩ := o
    rw [hit] at member
    have value := eq x k hit
    simp only [List.mem_append] at member
    rcases member with (m|m)|m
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

theorem Write.alias_sound (sat : Satisfies a s mem) (eq : w.Exact mem s (amount mem v)) (y : Loc) :
    raw mem (w.set s v) (w.alias a y) = raw mem (w.set s v) y := by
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

def Write.install (w : Write) (a : Abstract) (word : Cell) (obj : Option Object) : Abstract :=
  { get := fun y => if y = w.dst then word else if some y = w.kill then none else a.get y
    objects := fun y => if y = w.dst then obj else if some y = w.kill then none else a.objects y
    differences := a.differences.flatMap w.transport
    source := w.alias a }

def Write.update (w : Write) (a : Abstract) (z : Interval) := w.install a (some z) none

theorem Write.install_sound (sat : Satisfies a s mem) (eq : w.Exact mem s (amount mem v))
    (word : ∀ i, cell = some i → Live mem (w.set s v) w.dst i)
    (obj : ∀ b, object = some b → Stored mem (w.set s v) w.dst b) :
    Satisfies (w.install a cell object) (w.set s v) mem := by
  refine ⟨?_,?_,w.alias_sound sat eq,(fun _ bad => nomatch bad),?_⟩
  · intro x i h
    simp only [install] at h
    split at h
    · next e => subst x; exact word i h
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
  · intro x b h
    simp only [install] at h
    split at h
    · next e => subst x; exact obj b h
    · next ne =>
      split at h
      · contradiction
      · next nk =>
        have f : w.frame x := ⟨ne,nk⟩
        rw [Stored,raw_frame f,framed f]
        exact sat.storage _ _ h

theorem Write.sound (sat : Satisfies a s mem) (eq : w.Exact mem s v) (out : z.Mem v) :
    Satisfies (w.update a z) (w.apply s v) mem := by
  refine install_sound (v := .word v) sat eq ?_ (fun _ bad => nomatch bad)
  intro i h
  cases h
  rw [Live,raw_dst]
  exact ⟨by simp [set,Stack.write,Frame.write,amount],out⟩

end Oath.BIR.Generic.Safety
