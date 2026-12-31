import OathKernel.GraphCheck.Frame

/- The reverse pass needs one bit per frame. A repeated import marks the
   same earlier vertex. It never unions the local grant registers. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

def target (x : Vertex) (k : Nat) : Option Nat :=
  if hit x.used k then
    match x.source k with
    | 0 => none
    | j+1 => some j
  else none

def parents (n : Net) (i : Nat) : List Nat :=
  match n[i]? with
  | none => []
  | some x => (List.range x.req.grants.size).filterMap (target x)

def Hop (n : Net) (i j : Nat) :=
  ∃ x k g, n[i]? = some x ∧ x.req.grants[k]? = some g ∧ hit x.used k = true ∧ x.source k = j+1

inductive Needed (n : Net) (root : Nat) : Nat → Prop where
  | here : Needed n root root
  | via {i j : Nat} : Needed n root i → Hop n i j → Needed n root j

variable {n : Net} {r : Registry} {i j k root : Nat} {x : Vertex}

theorem target_iff :
    target x k = some j ↔ hit x.used k = true ∧ x.source k = j+1 := by
  unfold target
  split
  next h =>
    rw [and_iff_right h]
    cases x.source k with
    | zero => exact ⟨fun e => by contradiction,fun e => by contradiction⟩
    | succ i => exact ⟨fun e => congrArg Nat.succ (Option.some.inj e),
        fun e => congrArg some (Nat.succ.inj e)⟩
  next h => exact ⟨fun e => by contradiction,fun e => (h e.1).elim⟩

theorem parent_iff : j ∈ parents n i ↔ Hop n i j := by
  unfold parents Hop
  cases h : n[i]? with
  | none => simp
  | some x =>
    simp only [List.mem_filterMap,List.mem_range,target_iff,Option.some.injEq]
    constructor
    · rintro ⟨k,lt,p⟩
      exact ⟨x,k,_,rfl,Array.getElem?_eq_getElem lt,p⟩
    rintro ⟨v,k,g,rfl,e,p⟩
    exact ⟨k,(Array.getElem?_eq_some_iff.mp e).1,p⟩

theorem Hop.bounds (ok : r.OK) (h : Hop r.net i j) : j < i ∧ i < r.net.size := by
  obtain ⟨x,k,g,e,l,_,q⟩ := h
  exact ⟨((ok.2 i x e).earlier _ _ _ l q).1,(Array.getElem?_eq_some_iff.mp e).1⟩

abbrev Marks := Array Bool
def Live (m : Marks) (i : Nat) := m[i]? = some true

def light (m : Marks) (i : Nat) := if h : i < m.size then m.set i true h else m

def visit (n : Net) (i : Nat) (m : Marks) :=
  if m[i]? = some true then (parents n i).foldl light m else m

def sweep (n : Net) : Nat → Marks → Marks
  | 0,m => m
  | i+1,m => sweep n i (visit n i m)

def demand (n : Net) (root : Nat) :=
  sweep n n.size (light (Array.replicate n.size false) root)

variable {m : Marks} {xs : List Nat}

theorem light_size (m : Marks) (i : Nat) : (light m i).size = m.size := by
  unfold light
  split
  · exact Array.size_set _
  rfl

theorem light_live (lt : i < m.size) : Live (light m i) j ↔ Live m j ∨ j = i := by
  rw [light,dite_eq_left lt,Live,Array.getElem?_set]
  by_cases eq : i = j
  · subst j; exact iff_of_true (by rw [ite_eq_left rfl]) (.inr rfl)
  rw [ite_eq_right eq,or_iff_left (Ne.symm eq)]
  rfl

theorem lights (h : ∀ i ∈ xs, i < m.size) :
    (xs.foldl light m).size = m.size ∧
      ∀ j, Live (xs.foldl light m) j ↔ Live m j ∨ j ∈ xs := by
  induction xs generalizing m with
  | nil => exact ⟨rfl,fun _ => (or_iff_left (by simp)).symm⟩
  | cons i xs ih =>
    have l := h _ List.mem_cons_self
    have s := light_size m i
    have tail := ih (m := light m i) (fun j e => s.symm ▸ h j (List.mem_cons_of_mem _ e))
    refine ⟨tail.1.trans s,fun j => ?_⟩
    rw [List.foldl_cons,tail.2,light_live l,List.mem_cons,or_assoc]

theorem visit_live (ok : r.OK) (size : m.size = r.net.size) (i : Nat) :
    (visit r.net i m).size = r.net.size ∧ ∀ j,
      Live (visit r.net i m) j ↔ Live m j ∨ Live m i ∧ Hop r.net i j := by
  unfold visit
  split
  next lit =>
    have more := lights (xs := parents r.net i) (m := m) (fun j h => by
      obtain ⟨a,b⟩ := (parent_iff.mp h).bounds ok
      rw [size]; exact Nat.lt_trans a b)
    refine ⟨more.1.trans size,fun j => ?_⟩
    rw [more.2,parent_iff,and_iff_right (show Live m i from lit)]
  next dark =>
    exact ⟨size,fun _ => (or_iff_left fun h => dark h.1).symm⟩

structure Frontier (n : Net) (root k : Nat) (m : Marks) : Prop where
  size : m.size = n.size
  reached : ∀ i, Live m i → Needed n root i
  start : Live m root
  done : ∀ i j, k ≤ i → Live m i → Hop n i j → Live m j

theorem Frontier.advance (ok : r.OK) (h : Frontier r.net root (k+1) m) :
    Frontier r.net root k (visit r.net k m) := by
  obtain ⟨sz,add⟩ := visit_live ok h.size k
  refine ⟨sz,?_,(add _).mpr (.inl h.start),?_⟩
  · intro j p
    rcases (add j).mp p with old|⟨need,edge⟩
    · exact h.reached _ old
    exact .via (h.reached _ need) edge
  intro i j le live link
  apply (add j).mpr
  have seen : Live m i := by
    rcases (add _).mp live with old|⟨_,edge⟩
    · exact old
    exact (Nat.not_lt_of_le le (edge.bounds ok).1).elim
  rcases Nat.lt_or_eq_of_le le with less|rfl
  · exact .inl (h.done _ _ less seen link)
  exact .inr ⟨seen,link⟩

theorem sweep_frontier (ok : r.OK) (h : Frontier r.net root k m) :
    Frontier r.net root 0 (sweep r.net k m) := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih => exact ih (h.advance ok)

theorem final_frontier (ok : r.OK) (lt : root < r.net.size) :
    Frontier r.net root 0 (demand r.net root) := by
  apply sweep_frontier ok
  have sz : (Array.replicate r.net.size false).size = r.net.size := Array.size_replicate ..
  have on (j : Nat) := light_live (m := Array.replicate r.net.size false)
    (i := root) (j := j) (by rwa [sz])
  refine ⟨(light_size ..).trans sz,?_,(on root).mpr (.inr rfl),?_⟩
  · intro j lit
    rcases (on j).mp lit with bad|rfl
    · rw [Live,Array.getElem?_replicate] at bad
      split at bad <;> contradiction
    exact .here
  intro i j le _ edge
  exact (Nat.not_lt_of_le le (edge.bounds ok).2).elim

theorem demand_exact (ok : r.OK) (lt : root < r.net.size) :
    Live (demand r.net root) i ↔ Needed r.net root i := by
  have h := final_frontier ok lt
  refine ⟨h.reached i,?_⟩
  intro p
  induction p with
  | here => exact h.start
  | via _ edge ih => exact h.done _ _ (Nat.zero_le _) ih edge

end OathKernel.GraphCheck
