import OathKernel.GraphCheck.Dictionary

namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 950000

structure Frame where
  publicRows : List Row
  names : Names
  sources : Array Nat
  deriving DecidableEq

structure Vertex where
  owner : Nat
  scope : List Nat
  frame : Frame
  proof : List Row
  req : Request
  used : Nat

abbrev Net := Array Vertex

def Vertex.out (x : Vertex) := ref x.frame.names x.req.observation
def Vertex.input (x : Vertex) := ref x.frame.names x.req.domain
def Vertex.subject (x : Vertex) := ref x.frame.names x.req.subject
def Vertex.source (x : Vertex) (k : Nat) := ref x.frame.sources k
def Vertex.form (x : Vertex) (g : Grant) := ref x.frame.names g.statement
def Vertex.identity (x : Vertex) (g : Grant) := ref x.frame.names g.identity

def bounded (rs : List Row) := rs.all fun r => decide
  (r.op < 256 ∧ r.a < 65536 ∧ r.b < 65536 ∧ r.c < 65536 ∧ r.d < 65536 ∧
    r.e < 65536 ∧ r.f < 65536)

def localFrame (owner : Nat) (scope : List Nat) (f : Frame) (qs : List Row) : Option Vertex :=
  if f.publicRows.length + qs.length ≤ cap ∧ bounded f.publicRows ∧ bounded qs then
    match load f.publicRows with
    | none => none
    | some s =>
      if f.sources.size = s.grants.size then
        (verify s qs).map fun z => ⟨owner,scope,f,qs,s,z⟩
      else none
  else none

structure Local (x : Vertex) : Prop where
  small : Small x.frame.publicRows
  payload : Small x.proof
  limit : x.frame.publicRows.length + x.proof.length ≤ cap
  loaded : load x.frame.publicRows = some x.req
  complete : x.frame.sources.size = x.req.grants.size
  replay : verify x.req x.proof = some x.used

variable {x y : Vertex} {i j k : Nat} {n : Net} {f : Frame} {qs : List Row}
  {scope : List Nat} {g : Grant} {d t : Table} {η : Relations} {b : Den}

theorem bounded_iff : bounded qs = true ↔ Small qs := by
  simp only [bounded,List.all_eq_true,decide_eq_true_eq,Small,Row.small]

theorem localFrame_ok (e : localFrame i scope f qs = some x) :
    Local x ∧ x.owner = i ∧ x.scope = scope ∧ x.frame = f ∧ x.proof = qs := by
  unfold localFrame at e
  split at e
  next limits =>
    split at e
    · contradiction
    next s r =>
      split at e
      next size =>
        obtain ⟨z,h,rfl⟩ := Option.map_eq_some_iff.mp e
        exact ⟨⟨bounded_iff.mp limits.2.1,bounded_iff.mp limits.2.2,limits.1,r,size,h⟩,
          rfl,rfl,rfl,rfl⟩
      contradiction
  contradiction

theorem Local.checked (h : Local x) : Checked x.req x.proof x.used :=
  verify_sound (load_total h.loaded).1 (load_total h.loaded).2 h.replay

theorem Local.v2 (h : Local x) :
    run cap (statement x.frame.publicRows) (certificate x.frame.publicRows x.proof) = some x.used :=
  exact_check.mpr ⟨_,_,_,h.small,h.payload,rfl,rfl,h.limit,h.limit,h.loaded,h.replay⟩

theorem Local.source_loaded (h : Local x) (use : hit x.used k = true) :
    ∃ a r, x.req.grants[k]? = some a ∧ x.frame.sources[k]? = some r ∧ x.source k = r := by
  have lt := h.checked.authorized k use
  have l : k < x.frame.sources.size := h.complete.symm ▸ lt
  exact ⟨_,_,Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem l,
    by rw [Vertex.source,ref,Array.getElem?_eq_getElem l]; rfl⟩

def supplies (x : Vertex) (g : Grant) (y : Vertex) :=
  y.owner ∈ x.scope ∧ hd y.req.nodes y.req.domain = .top ∧
  y.subject = x.identity g ∧ y.out = x.form g

def has (xs : List Nat) (i : Nat) := xs.any fun j => decide (i = j)

theorem has_iff {xs : List Nat} : has xs i = true ↔ i ∈ xs := by
  simp only [has,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,m,e⟩ => e.symm ▸ m,fun m => ⟨i,m,rfl⟩⟩

def binding (n : Net) (x : Vertex) (slot : Nat) : Bool :=
  match x.req.grants[slot]? with
  | none => false
  | some a =>
    match x.source slot with
    | 0 => true
    | j+1 =>
      match n[j]? with
      | none => false
      | some v => decide (has x.scope v.owner ∧ hd v.req.nodes v.req.domain = .top ∧
          v.subject = x.identity a ∧ v.out = x.form a)

def wired (n : Net) (x : Vertex) :=
  (List.range x.req.grants.size).all (binding n x)

def Wires (n : Net) (i : Nat) (x : Vertex) :=
  ∀ k g j, x.req.grants[k]? = some g → x.source k = j+1 →
    j < i ∧ ∃ y, n[j]? = some y ∧ supplies x g y

theorem wired_ok (h : wired n x = true) : Wires n n.size x := by
  intro k a j loaded route
  have lt := (Array.getElem?_eq_some_iff.mp loaded).1
  have e := List.all_eq_true.mp h k (List.mem_range.mpr lt)
  simp only [binding,loaded,route] at e
  cases u : n[j]? with
  | none => rw [u] at e; contradiction
  | some v =>
    rw [u] at e
    have link := of_decide_eq_true e
    exact ⟨(Array.getElem?_eq_some_iff.mp u).1,_,rfl,has_iff.mp link.1,link.2⟩

theorem previous {A : Type} {a b : A} {xs : Array A} (p : xs[i]? = some a) :
    (xs.push b)[i]? = some a := by
  have lt := (Array.getElem?_eq_some_iff.mp p).1
  rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt,p]

theorem Wires.push (p : Wires n i x) (v : Vertex) : Wires (n.push v) i x := by
  intro k a j loaded route
  obtain ⟨earlier,w,h,u⟩ := p _ _ _ loaded route
  exact ⟨earlier,w,previous h,u⟩

structure Certified (d : Table) (n : Net) (i : Nat) (x : Vertex) : Prop where
  good : Local x
  embed : Embeds x.frame.names x.req.nodes d
  earlier : Wires n i x

structure Registry where
  dict : Table := #[]
  net : Net := #[]

def Registry.OK (r : Registry) :=
  Dictionary r.dict ∧ ∀ (i : Nat) x, r.net[i]? = some x → Certified r.dict r.net i x

def register (r : Registry) (owner : Nat) (scope : List Nat) (f : Frame) (qs : List Row) :
    Option Registry := do
  let x ← localFrame owner scope f qs
  let d ← extend f.names x.req.nodes r.dict
  if wired r.net x then some ⟨d,r.net.push x⟩ else none

theorem Registry.initial : Registry.OK {} :=
  ⟨empty_dictionary,fun i x h => by change (#[] : Net)[i]? = some x at h; simp at h⟩

variable {r s : Registry}

theorem register_step (ok : r.OK) (e : register r i scope f qs = some s) :
    s.OK ∧ Prefix r.dict s.dict ∧ ∃ x, s.net = r.net.push x ∧ x.frame = f ∧
      x.owner = i ∧ x.scope = scope ∧ x.proof = qs ∧ s.dict.size ≤ r.dict.size + x.req.nodes.size := by
  unfold register at e
  obtain ⟨v,a,b⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨d,z,w⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨cert,owner,ord,rfl,rfl⟩ := localFrame_ok a
  obtain ⟨good,more,emb,room⟩ := extend_checked ok.1 z
  split at w
  next wire =>
    cases w
    refine ⟨⟨good,?_⟩,more,v,rfl,rfl,owner,ord,rfl,room⟩
    intro j y pos
    change (r.net.push v)[j]? = some y at pos
    have l := (Array.getElem?_eq_some_iff.mp pos).1
    rw [Array.size_push] at l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with less|rfl
    · rw [Array.getElem?_push_lt less,← Array.getElem?_eq_getElem less] at pos
      have prev := ok.2 j y pos
      exact ⟨prev.good,prev.embed.later more,prev.earlier.push _⟩
    rw [Array.getElem?_push_size,Option.some.injEq] at pos
    subst y
    exact ⟨cert,emb,(wired_ok wire).push _⟩
  contradiction

end OathKernel.GraphCheck
