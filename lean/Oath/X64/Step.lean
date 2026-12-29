import Oath.X64.Exec
import Oath.X64.Stream
import Oath.Ground.Total

namespace Oath.X64
set_option backward.match.sparseCases false

namespace ByteMap

theorem split_exec {m : ByteMap} {xs ys : Octets} (h : m.Executable pc (xs ++ ys)) :
    m.Executable pc xs ∧ m.Executable (pc+xs.length) ys := by
  induction xs generalizing pc with
  | nil => exact ⟨True.intro,h⟩
  | cons x xs ih =>
    obtain ⟨hd,tail⟩ := h
    obtain ⟨first,last⟩ := ih tail
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ⟨⟨hd,first⟩,last⟩

theorem window_prefix {m : ByteMap} (h : m.Executable pc xs) (le : xs.length ≤ n) :
    ∃ ys, m.window pc n = xs ++ ys := by
  induction xs generalizing pc n with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      obtain ⟨⟨c,hit,bound,exec,ro,rfl⟩,tail⟩ := h
      obtain ⟨ys,more⟩ := ih tail (Nat.le_of_succ_le_succ le)
      have byte : m.fetchByte pc = some c.byte := by
        refine Option.bind_eq_some_iff.mpr ⟨c,hit,?_⟩
        rw [exec,ro,decide_eq_true bound]
        rfl
      exact ⟨ys,by rw [window,byte]; exact congrArg (List.cons c.byte) more⟩

theorem fetch_iff {m : ByteMap} {i : Inst} :
    m.fetch pc = some i ↔ m.Executable pc (encode i) := by
  refine ⟨fetch_exec,fun h => ?_⟩
  obtain ⟨ys,eq⟩ := window_prefix h i.size.2
  rw [fetch,eq]
  exact decode_append (decode_encode i) ys

theorem store_exec {m : ByteMap} (h : m.store a n v = some out)
    (code : m.Executable pc xs) : out.Executable pc xs := by
  induction xs generalizing pc with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨⟨c,hit,bound,exec,ro,rfl⟩,tail⟩ := code
    exact ⟨⟨c,store_code h hit exec,bound,exec,ro,rfl⟩,ih tail⟩

end ByteMap

/-- Every checked stream line is exactly the instruction fetched at its
    address, provided the bytes are installed as immutable code. -/
theorem Stream.Partition.fetch {m : ByteMap} (part : Partition pc xs ls)
    (code : m.Executable pc xs) (mem : l ∈ ls) : m.fetch l.pc = some l.inst := by
  induction part with
  | nil => contradiction
  | cons _ _ _ ih =>
    obtain ⟨first,tail⟩ := ByteMap.split_exec code
    rcases List.mem_cons.mp mem with rfl | later
    · exact ByteMap.fetch_iff.mpr first
    · exact ih tail later

def State.step (s : State) : Effect State :=
  match s.mem.fetch s.pc with
  | none => .error .fetch
  | some i => s.exec i

-- A fault has no successful successor. In particular a failed write
-- cannot expose a state with updated flags or a changed stack pointer.
def Step (s t : State) : Prop :=
  ∃ i, s.mem.Executable s.pc (encode i) ∧ s.exec i = .ok t

theorem step_iff {s t : State} : s.step = .ok t ↔ Step s t := by
  constructor
  · intro h
    unfold State.step at h
    split at h
    · contradiction
    · next i fetch => exact ⟨i,ByteMap.fetch_exec fetch,h⟩
  · rintro ⟨i,code,run⟩
    rw [State.step,ByteMap.fetch_iff.mpr code]
    exact run

theorem deterministic (a : Step s t) (b : Step s u) : t = u :=
  Except.ok.inj ((step_iff.mpr a).symm.trans (step_iff.mpr b))

theorem fault_stops {s : State} (h : s.step = .error bad) : ¬ Step s t := by
  intro edge
  rw [step_iff.mpr edge] at h
  contradiction

theorem step_sound {s t : State} (h : s.step = .ok t) :
    Ground.must Step s (fun u => u = t) :=
  ⟨⟨_,step_iff.mp h⟩,fun _ edge => deterministic edge (step_iff.mp h)⟩

def State.run (s : State) : Nat → Effect State
  | 0 => .ok s
  | n+1 =>
    match s.step with
    | .error e => .error e
    | .ok t => t.run n

theorem run_sound {s t : State} (h : s.run n = .ok t) : Ground.Path Step s n t := by
  induction n generalizing s with
  | zero => cases h; exact .nil
  | succ n ih =>
    rw [State.run] at h
    split at h
    · contradiction
    · next u step =>
      have edge : Ground.Path Step s 1 u := .more .nil (step_iff.mp step)
      rw [Nat.add_comm n 1]
      exact Ground.join edge (ih h)

end Oath.X64
