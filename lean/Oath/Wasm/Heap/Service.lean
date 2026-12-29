import Oath.Wasm.Linear.Sound
import Oath.BIR.Generic.Buffers
import Oath.BIR.Generic.Strings

/- The open entry imports exactly three functions, each taking
   (old pointer, old capacity in bytes, requested bytes) as unsigned
   i64 words. The adapter owns the memory access, the policy chooses
   addresses. A zero decision raises a resource exception before any
   change. Missing services and invalid grants do not enable a step.

   Only one allocation can be live in this fragment. Reallocation is
   always moving: copy the surviving prefix, then retire the old grant.
   The caller cannot retain an alias, even across a move or a drop. -/
namespace Oath.Wasm.Structural.Heap
open Linear
set_option backward.match.sparseCases false

def literals := 65536
def heapStart := 131072
def heapStop := 262144
def heapBytes := heapStop - heapStart
def pages := 5

def imports : List Import :=
  let host := [104,101,97,112] -- heap
  [⟨host,[97,108,108,111,99],.func 0⟩, -- alloc
   ⟨host,[114,101,97,108,108,111,99],.func 0⟩, -- realloc
   ⟨host,[102,114,101,101],.func 0⟩] -- free

structure Request where
  op : Nat
  old : Nat
  cap : Nat
  want : Nat
  deriving DecidableEq

def alloc (n : Nat) : Request := ⟨0,0,0,n⟩
def grow (p cap n : Nat) : Request := ⟨1,p,cap,n⟩
def free (p cap : Nat) : Request := ⟨2,p,cap,0⟩

def Region (p n : Nat) := heapStart ≤ p ∧ p < heapStop ∧ p+n ≤ heapStop
instance (p n : Nat) : Decidable (Region p n) := by unfold Region; infer_instance

def Request.valid (q : Request) :=
  q.want < 2^64 ∧
    ((q.op = 0 ∧ q.old = 0 ∧ q.cap = 0) ∨
      ((q.op = 1 ∨ (q.op = 2 ∧ q.want = 0)) ∧ Region q.old q.cap))
instance (q : Request) : Decidable q.valid := by unfold Request.valid; infer_instance

def Request.grant (q : Request) (p : Nat) :=
  if q.op = 2 then p = 1 else
    Region p q.want ∧ p ≠ q.old ∧ (p+q.want ≤ q.old ∨ q.old+q.cap ≤ p)
instance (q : Request) (p : Nat) : Decidable (q.grant p) := by
  unfold Request.grant; split <;> infer_instance

abbrev Service := Request → Option Nat

-- A zero reply is allowed on allocation and growth only. The import
-- adapter throws on that path; it never returns a null pointer to Wasm.
def Allowed (q : Request) (p : Nat) := (p = 0 ∧ q.op ≠ 2) ∨ q.grant p
instance (q : Request) (p : Nat) : Decidable (Allowed q p) := by unfold Allowed; infer_instance

def Contract (host : Service) :=
  ∀ q : Request, q.valid → ∃ p, host q = some p ∧ Allowed q p

def checked (host : Service) (q : Request) :=
  (host q).filter fun p => decide (q.valid ∧ Allowed q p)

-- A concrete consumer can always choose this policy. Either bank holds
-- one page. Other policies may support larger or less regular grants.
def candidate (q : Request) :=
  if q.op = 2 then 1 else if q.old = heapStart then heapStart+pageSize else heapStart

def banks : Service := fun q =>
  some (if q.grant (candidate q) then candidate q else 0)

theorem banks_contract : Contract banks := by
  intro q _
  refine ⟨_,rfl,?_⟩
  split
  · exact .inr (by assumption)
  · next denied =>
    exact .inl ⟨rfl,fun eq => denied (by rw [Request.grant,candidate,ite_eq_left eq,ite_eq_left eq])⟩

variable {p n : Nat} {q : Request} {m u : Memory} {host : Service}

theorem Region.ptr (h : Region p n) : p < 2^32 := Nat.lt_trans h.2.1 (by decide)
theorem Region.size (h : Region p n) : n ≤ heapStop := Nat.le_trans (Nat.le_add_left ..) h.2.2
theorem Region.count (h : Region p n) : n < 2^32 := Nat.lt_of_le_of_lt h.size (by decide)

theorem Region.disjoint (h : Region p n) {i : Nat} (hit : p ≤ i ∧ i < p+n) :
    16 ≤ i ∧ literals ≤ i ∧ heapStart ≤ i ∧ i < heapStop := by
  have lo := Nat.le_trans h.1 hit.1
  exact ⟨Nat.le_trans (by decide) lo,Nat.le_trans (by decide) lo,lo,Nat.lt_of_lt_of_le hit.2 h.2.2⟩

theorem reallocated {a cap : Nat} (ok : checked host (grow a cap n) = some p) (nz : p ≠ 0) :
    Region p n ∧ p ≠ a ∧ (p+n ≤ a ∨ a+cap ≤ p) := by
  obtain ⟨_,h⟩ := Option.filter_eq_some_iff.mp ok
  exact (of_decide_eq_true h).2.resolve_left (fun bad => nz bad.1)

theorem missing (h : host q = none) : checked host q = none := by rw [checked,h]; rfl

def relocate (q : Request) (p : Nat) (m : Memory) : Option Memory :=
  if q.op = 1 then m.copy p q.old (min q.cap q.want) else some m

def Changed (q : Request) (p : Nat) (m u : Memory) :=
  if q.op = 1 then Copy m u p q.old (min q.cap q.want) else u = m

theorem relocate_ok (ok : q.valid) (grant : q.grant p) (size : heapStop ≤ m.size) :
    ∃ u, relocate q p m = some u ∧ Changed q p m u ∧ Patch m u heapStart heapBytes := by
  unfold relocate Changed
  by_cases op : q.op = 1
  · simp only [ite_eq_left op]
    have old := (ok.2.resolve_left (fun h => by have eq := h.1; rw [op] at eq; contradiction)).2
    rw [Request.grant,ite_eq_right (by rw [op]; decide)] at grant
    have dst := Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right q.cap q.want) p) grant.1.2.2
    obtain ⟨u,copy⟩ := can_copy (Nat.le_trans dst size)
      (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) (Nat.le_trans old.2.2 size))
    exact ⟨_,copy,copied copy,(copied copy).toPatch.extend grant.1.1 dst⟩
  · simp only [ite_eq_right op]; exact ⟨_,rfl,rfl,.refl ..⟩

def Request.args (q : Request) : Stack := [raw q.want,raw q.cap,raw q.old]

-- The adapter has no access to the caller's locals or continuation.
-- In particular, it cannot choose the value returned by the program.
def resume (host : Service) (s : State) : Option State := do
  guard (s.typed && decide (s.store.module.imports = imports ∧
    s.store.module.types.head? = some (signatureOf 3)))
  let .run f [] := s.control | none
  let .call op::tail := f.code | none
  let [n,cap,old] := f.stack | none
  guard (types f.stack == [.i64,.i64,.i64])
  let q : Request := ⟨op,old.bits,cap.bits,n.bits⟩
  let p ← checked host q
  if p = 0 then return s.abort .memory
  let mem ← relocate q p (← s.store.memory)
  let t := {s with
    store := {s.store with memory := some mem}
    control := .run {f with code := tail,stack := [raw p]} []}
  guard t.typed
  return t

def next (host : Service) (s : State) : Option State :=
  match issue s with
  | some (.tick t) => some t
  | none => resume host s
  | _ => none

def Step (host : Service) (s t : State) := next host s = some t

def run (host : Service) : Nat → State → Option State
  | 0,s => if s.stopped then some s else none
  | k+1,s => if s.stopped then some s else (next host s).bind (run host k)

theorem run_path {k : Nat} {s t : State} (h : run host k s = some t) :
    t.stopped ∧ ∃ n, Ground.Path (Step host) s n t := by
  induction k generalizing s with
  | zero => rw [run] at h; split at h <;> cases h; exact ⟨by assumption,0,.nil⟩
  | succ k ih =>
    rw [run] at h
    split at h
    · cases h; exact ⟨by assumption,0,.nil⟩
    · obtain ⟨u,e,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨stop,n,path⟩ := ih r
      exact ⟨stop,1+n,Ground.join (.more .nil e) path⟩

end Oath.Wasm.Structural.Heap
