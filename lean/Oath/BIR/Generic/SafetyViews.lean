import Oath.BIR.Generic.SafetyStorage

/- Resolve the original memory operand at each access. The store
   continuation is supplied by the machine view, including for a ticket.
   The proof tracks both its successor frame and its successor memory. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

variable {s : State} {m : Memory} {a : Abstract} {shape : Shape} {slot : Nat} {i : Interval}

def Post (s : State) (a : Abstract) (r : State × Memory) :=
  point r.1 = nextSite (point s) ∧ r.1.saved = s.saved ∧ Satisfies a r.1 r.2

theorem loan_size (ticket : s.frame.get x = some (.loan t)) (live : m.region t slot k = some r) :
    raw m s x = r.size := by
  have hit := (Memory.region_iff.mp live).2.1
  simp [raw,ticket,amount,hit]

def Writable (a : Abstract) (s : State) (shape : Shape) (v : View) :=
  (Container.seq shape).writable = true →
    ∃ put, v.store = some put ∧
      ∀ j n, j < v.size → n < 2^shape.width → Post s a.stored (put j n)

theorem Satisfies.sequence (sat : Satisfies a s m)
    (get : a.objects (.slot slot) = some ⟨.seq shape,i⟩) :
    ∃ v, view s m slot (some shape) = some v ∧ v.size = raw m s (.slot slot) ∧
      (∀ j, j < v.size → v.read j < 2^shape.width) ∧ Writable a s shape v := by
  obtain ⟨⟨u,read,valid⟩,_⟩ := sat.storage _ _ get
  change Typed m (.slot slot) (.seq shape) u at valid
  cases valid with
  | @owned n f w _ size cells =>
    refine ⟨_,owned_view read size m,by rw [raw,read]; rfl,cells,fun _ => ⟨_,rfl,?_⟩⟩
    intro j v _ small
    refine ⟨rfl,rfl,sat.overwrite get (.owned size ?_) (by rw [raw,read]; rfl)⟩
    intro k hk
    by_cases hit : k = j
    · rw [hit,load_store_same]; exact small
    · rw [load_store_other _ _ _ _ hit]; exact cells k hk
  | slice size extent cells =>
    exact ⟨_,slice_view read extent size m,by rw [raw,read]; rfl,cells,fun bad => nomatch bad⟩
  | sequenceLoan live extent cells =>
    refine ⟨_,loan_view read live extent,(loan_size read live).symm,cells,
      fun _ => ⟨_,rfl,?_⟩⟩
    intro j n hit small
    exact ⟨rfl,rfl,sat.heap live hit small⟩

theorem Words.put (cells : Words w n f) (small : v < 2^w) (i : Nat) :
    Words w n (putWord f i v) := by
  intro j hj
  by_cases same : j = i
  · exact ⟨v,ite_eq_left same,small⟩
  · rw [putWord,ite_eq_right same]; exact cells j hj

theorem Satisfies.buffer (sat : Satisfies a s m)
    (get : a.objects (.slot slot) = some ⟨.buf w shared,i⟩) :
    ∃ v, bufferView s m slot (.word w) shared = some v ∧ v.size = raw m s (.slot slot) ∧
      Words w v.size v.read ∧
      ∀ j n, j < v.size → n < 2^w → Post s a.stored (v.put j n) := by
  obtain ⟨⟨u,read,valid⟩,_⟩ := sat.storage _ _ get
  change Typed m (.slot slot) (.buf w shared) u at valid
  cases valid with
  | buffer size cells =>
    refine ⟨_,buffer_live read size m,by rw [raw,read]; rfl,cells,?_⟩
    intro j n _ small
    exact ⟨rfl,rfl,sat.overwrite get (.buffer size (cells.put small j)) (by rw [raw,read]; rfl)⟩
  | bufferLoan live cells =>
    refine ⟨_,loan_buffer read live,(loan_size read live).symm,fun j h => ⟨_,rfl,cells j h⟩,?_⟩
    intro j n hit small
    exact ⟨rfl,rfl,sat.heap live hit small⟩

def Abstract.object (a : Abstract) (slot : Nat) (k : Container) : Cell := do
  let b ← a.objects (.slot slot)
  if b.kind = k then some b.length else none

theorem object_hit (get : a.object slot k = some i) :
    a.objects (.slot slot) = some ⟨k,i⟩ := by
  obtain ⟨⟨t,z⟩,read,ok⟩ := Option.bind_eq_some_iff.mp get
  split at ok
  · next eq => cases ok; rw [← eq]; exact read
  · contradiction

def Abstract.inside (a : Abstract) (slot ix : Nat) (length index : Interval) :=
  decide (index.hi < length.lo) || a.establishes ⟨.reg ix,.slot slot,1⟩

theorem Satisfies.inside (sat : Satisfies a s m) (get : a.objects (.slot slot) = some b)
    (ix : a.get (.reg r) = some i) (ok : a.inside slot r b.length i) :
    raw m s (.reg r) < raw m s (.slot slot) := by
  rcases Bool.or_eq_true_iff.mp ok with range|gap
  · exact Nat.lt_of_le_of_lt (sat.live _ _ ix).2.2 (Nat.lt_of_lt_of_le
      (of_decide_eq_true range) (sat.storage _ _ get).2.1)
  · exact sat.established (d := ⟨.reg r,.slot slot,1⟩) gap

theorem operand_hit (get : a.operand t r = some i) : a.get (.reg r) = some i := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp get
  split at ok
  · cases ok; exact read
  · contradiction

theorem load_result (sat : Satisfies a s m) (small : v < 2^w)
    (sub : (full ⟨w,false⟩).within z) (d : Nat) :
    Post s (Write.update {dst := .reg d} a z) (write s d v,m) :=
  ⟨rfl,rfl,Write.sound (w := {dst := .reg d}) sat
    (fun _ _ bad => nomatch bad) (Interval.weaken (full_mem (t := ⟨w,false⟩) small) sub)⟩

end Oath.BIR.Generic.Safety
