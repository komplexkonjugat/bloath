import OathKernel.GraphCheck.Demand

namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 950000

structure Leaf where
  frame : Nat
  slot : Nat
  subject : Nat
  statementRef : Nat
  deriving DecidableEq

def leaf (i k : Nat) (x : Vertex) (g : Grant) : Leaf :=
  ⟨i,k,x.identity g,x.form g⟩

def external (i : Nat) (x : Vertex) (k : Nat) :=
  if hit x.used k ∧ x.source k = 0 then x.req.grants[k]?.map (leaf i k x) else none

def emitted (n : Net) (m : Marks) (i : Nat) : List Leaf :=
  if m[i]? = some true then
    match n[i]? with
    | none => []
    | some x => (List.range x.req.grants.size).filterMap (external i x)
  else []

def collect (n : Net) (m : Marks) : Nat → List Leaf
  | 0 => []
  | i+1 => emitted n m i ++ collect n m i

def support (n : Net) (root : Nat) := collect n (demand n root) n.size

def Exposed (n : Net) (root : Nat) (a : Leaf) :=
  ∃ x g, Needed n root a.frame ∧ n[a.frame]? = some x ∧
    x.req.grants[a.slot]? = some g ∧ hit x.used a.slot = true ∧ x.source a.slot = 0 ∧
    x.identity g = a.subject ∧ x.form g = a.statementRef

variable {n : Net} {r : Registry} {i j k root : Nat} {m : Marks} {x : Vertex} {a : Leaf}

theorem external_iff : external i x k = some a ↔
    ∃ g, x.req.grants[k]? = some g ∧ hit x.used k = true ∧ x.source k = 0 ∧ a = leaf i k x g := by
  unfold external
  split
  next h =>
    constructor
    · intro p
      obtain ⟨g,e,rfl⟩ := Option.map_eq_some_iff.mp p
      exact ⟨g,e,h.1,h.2,rfl⟩
    rintro ⟨g,e,_,_,rfl⟩
    rw [e]; rfl
  next h =>
    exact ⟨fun p => by contradiction,fun ⟨_,_,u,v,_⟩ => (h ⟨u,v⟩).elim⟩

theorem external_distinct (i : Nat) (x : Vertex) (k : Nat) :
    ((List.range k).filterMap (external i x)).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ,List.filterMap_append]
    apply List.nodup_append.mpr
    refine ⟨ih,?_,?_⟩
    · cases e : external i x k <;> simp only [List.filterMap_cons,e,List.filterMap_nil]
      · exact List.nodup_nil
      exact List.nodup_cons.mpr ⟨fun e => by contradiction,List.nodup_nil⟩
    intro a p b q same
    obtain ⟨j,l,u⟩ := List.mem_filterMap.mp p
    obtain ⟨t,z,v⟩ := List.mem_filterMap.mp q
    cases List.mem_singleton.mp z
    obtain ⟨_,_,_,_,rfl⟩ := external_iff.mp u
    obtain ⟨_,_,_,_,rfl⟩ := external_iff.mp v
    exact Nat.ne_of_lt (List.mem_range.mp l) (congrArg Leaf.slot same)

theorem emitted_distinct (n : Net) (m : Marks) (i : Nat) :
    (emitted n m i).Nodup := by
  unfold emitted
  split
  · split
    · exact List.nodup_nil
    exact external_distinct ..
  exact List.nodup_nil

theorem emitted_iff : a ∈ emitted n m i ↔
    Live m i ∧ ∃ x g, n[i]? = some x ∧ x.req.grants[a.slot]? = some g ∧
      hit x.used a.slot = true ∧ x.source a.slot = 0 ∧ a = leaf i a.slot x g := by
  unfold emitted
  split
  next lit =>
    rw [and_iff_right (show Live m i from lit)]
    cases e : n[i]? with
    | none => simp
    | some x =>
      simp only [List.mem_filterMap,List.mem_range,external_iff,Option.some.injEq]
      constructor
      · rintro ⟨k,_,g,l,h,s,rfl⟩
        exact ⟨x,g,rfl,l,h,s,rfl⟩
      rintro ⟨y,g,rfl,l,h,s,t⟩
      exact ⟨a.slot,(Array.getElem?_eq_some_iff.mp l).1,g,l,h,s,t⟩
  next dark =>
    exact ⟨fun e => by contradiction,fun h => (dark h.1).elim⟩

theorem emitted_frame (p : a ∈ emitted n m i) : a.frame = i := by
  obtain ⟨_,_,_,_,_,_,_,e⟩ := emitted_iff.mp p
  exact congrArg Leaf.frame e

theorem collect_iff : a ∈ collect n m k ↔ a.frame < k ∧ a ∈ emitted n m a.frame := by
  induction k with
  | zero =>
    exact ⟨fun e => by contradiction,fun h => False.elim (Nat.not_lt_zero _ h.1)⟩
  | succ k ih =>
    rw [collect,List.mem_append,ih]
    constructor
    · rintro (e|⟨lt,u⟩)
      · rw [emitted_frame e]
        exact ⟨Nat.lt_succ_self _,e⟩
      exact ⟨Nat.lt_succ_of_lt lt,u⟩
    rintro ⟨l,u⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt|eq
    · exact .inr ⟨lt,u⟩
    exact .inl (eq ▸ u)

theorem collect_distinct (n : Net) (m : Marks) (k : Nat) : (collect n m k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    apply List.nodup_append.mpr
    refine ⟨emitted_distinct ..,ih,?_⟩
    rintro a p b q rfl
    exact Nat.ne_of_lt (collect_iff.mp q).1 (emitted_frame p)

theorem support_exact (ok : r.OK) (lt : root < r.net.size) :
    a ∈ support r.net root ↔ Exposed r.net root a := by
  rw [support,collect_iff,emitted_iff,demand_exact ok lt]
  constructor
  · rintro ⟨_,use,x,g,p,l,h,s,e⟩
    exact ⟨x,g,use,p,l,h,s,congrArg Leaf.subject e.symm,congrArg Leaf.statementRef e.symm⟩
  rintro ⟨x,g,use,p,l,h,s,u,t⟩
  refine ⟨(Array.getElem?_eq_some_iff.mp p).1,use,x,g,p,l,h,s,?_⟩
  rw [leaf,u,t]

-- This description of a path inspects the actual local proof rows.
def Follows (x : Vertex) (k : Nat) :=
  ∃ t rows answer, readNodes x.req.nodes x.proof = some (t,rows ++ [answer]) ∧
    answer.op = 31 ∧ OathKernel.follows (rows.foldl traceStep #[]) answer.a k

inductive Route (n : Net) (root : Nat) : Nat → Prop where
  | here : Route n root root
  | via {i j k : Nat} {x : Vertex} {g : Grant} :
      Route n root i → n[i]? = some x → x.req.grants[k]? = some g →
      Follows x k → x.source k = j+1 → Route n root j

theorem Local.follows (h : Local x) : hit x.used k = true ↔ Follows x k := by
  obtain ⟨t,_,last,rows,read,rfl,op,exactMask⟩ := h.checked.exactPaths
  refine ⟨fun p => ⟨t,rows,last,read,op,(exactMask k).mp p⟩,?_⟩
  rintro ⟨v,other,answer,e,_,p⟩
  rw [read,Option.some.injEq,Prod.mk.injEq] at e
  have pair := List.append_inj e.2 (by
    have eq := congrArg List.length e.2
    simp only [List.length_append,List.length_singleton] at eq
    exact Nat.succ.inj eq)
  obtain ⟨rfl,z⟩ := pair
  cases List.cons.inj z |>.1
  exact (exactMask k).mpr p

theorem route_iff (ok : r.OK) : Needed r.net root i ↔ Route r.net root i := by
  constructor
  · intro p
    induction p with
    | here => exact .here
    | via _ hop ih =>
      obtain ⟨x,k,g,e,l,h,s⟩ := hop
      exact .via ih e l ((ok.2 _ _ e).good.follows.mp h) s
  intro p
  induction p with
  | here => exact .here
  | via _ e l h s ih => exact .via ih ⟨_,_,_,e,l,(ok.2 _ _ e).good.follows.mpr h,s⟩

theorem support_paths (ok : r.OK) (lt : root < r.net.size) :
    (support r.net root).Nodup ∧ ∀ a, a ∈ support r.net root ↔
      ∃ x g, Route r.net root a.frame ∧ r.net[a.frame]? = some x ∧
        x.req.grants[a.slot]? = some g ∧ Follows x a.slot ∧ x.source a.slot = 0 ∧
        x.identity g = a.subject ∧ x.form g = a.statementRef := by
  refine ⟨collect_distinct ..,fun a => ?_⟩
  rw [support_exact ok lt,Exposed,route_iff ok]
  constructor
  · rintro ⟨x,g,t,e,l,h,s,q⟩
    exact ⟨x,g,t,e,l,(ok.2 _ _ e).good.follows.mp h,s,q⟩
  rintro ⟨x,g,t,e,l,h,s,q⟩
  exact ⟨x,g,t,e,l,(ok.2 _ _ e).good.follows.mpr h,s,q⟩

end OathKernel.GraphCheck
