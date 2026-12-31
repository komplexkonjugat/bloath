import OathKernel.GraphCheck.Frame

/- A module is an ordered group of declarations. An import sees precisely
   the left-to-right DFS postorder of its own dependencies followed by the
   current module. Each earlier vertex in a shared subtree appears once. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

def moduleCap := 32
def edgeCap := 128
def depthCap := 16
def frameCap := 4096
def rowCap := 262144
def workCap := 16000000

structure Part where
  deps : List Nat
  frames : List Frame

-- Only an earlier module's identity and the slot within that module matter.
-- In particular, the current module's own position is absent from its key.
inductive Port where
  | external
  | internal (slot : Nat)
  | dependency (owner slot : Nat)
  deriving DecidableEq

def locate : List Nat → Nat → Nat → Port
  | [],_,j => .internal j
  | w::ws,i,j => if j < w then .dependency i j else locate ws (i+1) (j-w)

def relative (widths : List Nat) : Nat → Port
  | 0 => .external
  | j+1 => locate widths 0 j

theorem locate_local (widths : List Nat) (i j : Nat) :
    locate widths i (widths.sum + j) = .internal j := by
  induction widths generalizing i with
  | nil => rw [List.sum_nil,Nat.zero_add,locate]
  | cons w ws ih =>
    rw [List.sum_cons,Nat.add_assoc,locate,ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right ..)),
      Nat.add_sub_cancel_left,ih]

theorem locate_dependency (pre post : List Nat) (i j w : Nat) (lt : j < w) :
    locate (pre ++ w::post) i (pre.sum + j) = .dependency (i + pre.length) j := by
  induction pre generalizing i with
  | nil => rw [List.nil_append,List.sum_nil,Nat.zero_add,locate,ite_eq_left lt]; rfl
  | cons a xs ih =>
    rw [List.cons_append,List.sum_cons,Nat.add_assoc,locate,
      ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right ..)),Nat.add_sub_cancel_left,ih,
      Nat.succ_add,List.length_cons]; rfl

abbrev Key := List Nat × List (List Row × List Port)

-- The registry stores keys newest first. Prior module ordinals are unique
-- within this graph, including for imports from transitive dependencies.
def Part.key (p : Part) (prior : List Key) : Key :=
  let widths := prior.reverse.map fun k => k.2.length
  (p.deps,p.frames.map fun f => (f.publicRows,f.sources.toList.map (relative widths)))

def remember (ks : List Key) (p : Part) := p.key ks :: ks

structure Scope where
  order : List Nat := []
  depth : Nat := 1
  deriving DecidableEq

abbrev Scopes := Array Scope

def distinct : List Nat → Bool
  | [] => true
  | j::js => !has js j && distinct js

def includeFirst (xs : List Nat) (i : Nat) := if has xs i then xs else xs ++ [i]
def merge (s t : Scope) : Scope :=
  ⟨t.order.foldl includeFirst s.order,max s.depth (t.depth+1)⟩

def walk (prev : Scopes) : List Nat → Scope → Option Scope
  | [],s => some s
  | j::js,s =>
    match prev[j]? with
    | none => none
    | some t => if t.depth < depthCap then walk prev js (merge s t) else none

def newScope (prev : Scopes) (deps : List Nat) : Option Scope :=
  if deps.length < moduleCap ∧ distinct deps = true then
    (walk prev deps {}).map fun s => {s with order := s.order ++ [prev.size]}
  else none

inductive Traversal (prev : Scopes) : List Nat → Scope → Scope → Prop where
  | nil {s} : Traversal prev [] s s
  | cons {j js s t u} :
      prev[j]? = some t → t.depth < depthCap →
      Traversal prev js (merge s t) u → Traversal prev (j::js) s u

structure Postorder (prev : Scopes) (deps : List Nat) (s : Scope) : Prop where
  edges : deps.Nodup
  prior : ∀ j ∈ deps, j < prev.size
  order : ∃ t, Traversal prev deps {} t ∧ s = {t with order := t.order ++ [prev.size]}

def GoodOrder (n : Nat) (xs : List Nat) := xs.Nodup ∧ ∀ j ∈ xs, j < n
def InBounds (n : Nat) (s : Scope) := s.depth ≤ depthCap ∧ GoodOrder n s.order
def Earlier (p : Scopes) := ∀ (i : Nat) s, p[i]? = some s → InBounds (i+1) s

variable {p : Scopes} {deps js xs : List Nat} {s t u : Scope} {n i : Nat}

theorem distinct_iff : distinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact iff_of_true rfl List.nodup_nil
  | cons i xs ih =>
    rw [distinct,Bool.and_eq_true,ih,List.nodup_cons,Bool.not_eq_true',← Bool.not_eq_true,has_iff]

theorem include_good (ok : GoodOrder n xs) (lt : i < n) :
    GoodOrder n (includeFirst xs i) := by
  unfold includeFirst
  split
  · exact ok
  next absent =>
    have fresh := fun h => absent (has_iff.mpr h)
    refine ⟨List.nodup_append.mpr ⟨ok.1,List.nodup_cons.mpr
      ⟨fun h => by contradiction,List.nodup_nil⟩,?_⟩,?_⟩
    · intro a h b v e
      cases List.mem_singleton.mp v
      exact fresh (e ▸ h)
    intro j h
    rcases List.mem_append.mp h with old|only
    · exact ok.2 j old
    exact (List.mem_singleton.mp only).symm ▸ lt

theorem merge_good (ok : GoodOrder n xs) (small : ∀ j ∈ js, j < n) :
    GoodOrder n (js.foldl includeFirst xs) := by
  induction js generalizing xs with
  | nil => exact ok
  | cons i js ih =>
    exact ih (include_good ok (small i List.mem_cons_self))
      (fun j e => small j (List.mem_cons_of_mem _ e))

theorem walk_ok (h : Earlier p) (ok : InBounds p.size s) (e : walk p deps s = some u) :
    InBounds p.size u ∧ (∀ j ∈ deps, j < p.size) ∧ Traversal p deps s u := by
  induction deps generalizing s with
  | nil =>
    cases e
    exact ⟨ok,fun _ e => by contradiction,.nil⟩
  | cons j js ih =>
    rw [walk] at e
    split at e
    · contradiction
    next t found =>
      split at e
      next l =>
        have lt := (Array.getElem?_eq_some_iff.mp found).1
        have room : InBounds p.size (merge s t) :=
          ⟨Nat.max_le.mpr ⟨ok.1,l⟩,merge_good ok.2
            (fun k a => Nat.lt_of_lt_of_le ((h _ _ found).2.2 k a) lt)⟩
        obtain ⟨b,prev,vis⟩ := ih room e
        refine ⟨b,?_,.cons found l vis⟩
        intro k a
        rcases List.mem_cons.mp a with rfl|a
        · exact lt
        exact prev k a
      contradiction

theorem scope_ok (h : Earlier p) (e : newScope p deps = some s) :
    Postorder p deps s ∧ InBounds (p.size+1) s ∧ Earlier (p.push s) := by
  unfold newScope at e
  split at e
  next limits =>
    obtain ⟨t,u,rfl⟩ := Option.map_eq_some_iff.mp e
    have first : InBounds p.size {} :=
      ⟨by decide,List.nodup_nil,fun _ h => by contradiction⟩
    obtain ⟨b,prev,vis⟩ := walk_ok h first u
    let s := {t with order := t.order ++ [p.size]}
    have fresh : InBounds (p.size+1) s := by
      refine ⟨b.1,List.nodup_append.mpr ⟨b.2.1,List.nodup_cons.mpr
        ⟨fun h => by contradiction,List.nodup_nil⟩,?_⟩,?_⟩
      · intro a ha z hz eq
        exact Nat.ne_of_lt (b.2.2 _ ha) (eq.trans (List.mem_singleton.mp hz))
      intro k a
      rcases List.mem_append.mp a with old|new
      · exact Nat.lt_succ_of_lt (b.2.2 k old)
      rw [List.mem_singleton.mp new]; exact Nat.lt_succ_self _
    refine ⟨⟨distinct_iff.mp limits.2,prev,t,vis,rfl⟩,fresh,?_⟩
    intro j w a
    have lt := (Array.getElem?_eq_some_iff.mp a).1
    rw [Array.size_push] at lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · rw [Array.getElem?_push_lt l,← Array.getElem?_eq_getElem l] at a
      exact h _ _ a
    rw [Array.getElem?_push_size,Option.some.injEq] at a
    cases a
    exact fresh
  contradiction

end OathKernel.GraphCheck
