import Oath.Relocation
import Oath.Segments

/- A graph contains syntax and edges only. Each module numbers the slots
   of its own dependency closure first. The consumer fixes the whole graph;
   the last module must reach every module in the exact supplied order. -/
namespace Oath
open BIR.Wire (itemAt)
set_option backward.match.sparseCases false

structure Segment where
  deps : List Nat
  spec : Module
  proofs : List Terms
  deriving Repr, DecidableEq, Inhabited

abbrev Graph := List Segment

namespace Graph

def maxModules := 32
def maxEdges := 128
def maxImportDepth := 16
def maxDeclarations := 4096
def maxNodes := 262144
def maxFuel := 16000000
def allowance (gas : Nat) := min gas 2000000

structure Scope where
  imports : List Nat
  depth : Nat
  deriving Inhabited

def fromDep (prior : List Scope) (d : Nat) : List Nat :=
  match itemAt prior d with
  | none => []
  | some s => s.imports ++ [d]

/-- First occurrence, left to right. Permuting two direct imports can
    change the order even when their transitive closures are identical. -/
def next (prior : List Scope) (deps : List Nat) : Scope :=
  ⟨(deps.flatMap (fromDep prior)).eraseDups,
   1 + deps.foldl (fun h d => max h ((itemAt prior d).getD default).depth) 0⟩

def add (prior : List Scope) (p : Segment) := prior ++ [next prior p.deps]

def history (g : Graph) := g.foldl add []

def topology (g : Graph) : Bool :=
  !g.isEmpty && g.length ≤ maxModules && (g.map (·.deps.length)).sum ≤ maxEdges &&
  g.zipIdx.all (fun (p,i) => decide p.deps.Nodup && p.deps.all (· < i)) &&
  let scopes := history g
  scopes.all (·.depth ≤ maxImportDepth) &&
    scopes.getLast?.any (fun s => s.imports == List.range (g.length-1))

def nodes (p : Segment) :=
  (p.spec.map fun d => d.statement.length + (d.definition.getD []).length).sum +
    (p.proofs.map List.length).sum

-- Check the serialized live frontier before expanding any table. Blood's
-- fixed signature takes 180 arena nodes. Lean uses immutable terms for
-- synthesis and conversion, so its scratch space has a different cost.
private def live : Nat → Module → List Terms → Option Nat
  | n, [], [] => some n
  | n, d :: ds, ps => do
    let m := n + d.statement.length
    match d.definition, ps with
    | some t, _ =>
      guard (m + t.length ≤ 65536)
      live (m + t.length) ds ps
    | none, t :: ts =>
      guard (m + t.length ≤ 65536)
      live m ds ts
    | none, [] => none
  | _, [], _ => none

def admissible (g : Graph) : Bool :=
  topology g && (g.map (·.spec.length)).sum ≤ maxDeclarations &&
  g.all (fun p => bounded p.spec p.proofs) && (g.map nodes).sum ≤ maxNodes &&
  decide (g.map (fun p => (p.deps,p.spec))).Nodup &&
  (g.foldlM (fun n p => live n p.spec p.proofs) 180).isSome

def start (g : Graph) (i : Nat) := ((g.take i).map (·.spec.length)).sum

def addresses (g : Graph) (i : Nat) :=
  List.range' (start g i) (((itemAt g i).map (·.spec.length)).getD 0)

structure Block where
  part : Segment
  base : Nat
  slots : Array Nat
  deriving DecidableEq

def layout (g : Graph) : List Block :=
  let scopes := history g
  g.mapIdx fun i p =>
    ⟨p,start g i,(((itemAt scopes i).getD default).imports.flatMap (addresses g)).toArray⟩

-- Expose the indices without the classical proof of List.getElem?_mapIdx.
theorem indexed (f : Nat → α → β) (xs : List α) :
    xs.mapIdx f = xs.zipIdx.map (fun p => f p.2 p.1) := by
  have go (acc : Array β) : List.mapIdx.go f xs acc =
      acc.toList ++ (xs.zipIdx acc.size).map (fun p => f p.2 p.1) := by
    induction xs generalizing acc with
    | nil => simp [List.mapIdx.go]
    | cons x xs ih => simp only [List.mapIdx.go,ih,Array.toList_push,Array.size_push,
        List.zipIdx_cons,List.map_cons,List.append_assoc,List.singleton_append]
  exact go #[]

namespace Block

/-- Before the local suffix, only imported addresses are reachable.
    A self or forward index in the suffix maps beyond the current prefix. -/
def slot (b : Block) (i : Nat) := b.slots[i]?.getD (b.base + (i - b.slots.size))

def statements (b : Block) := b.part.spec.map (Declaration.reloc b.slot)
def proofs (b : Block) := b.part.proofs.map (List.map (Node.reloc b.slot))

def ready (b : Block) (n : Nat) := b.base == n && b.slots.toList.all (· < n)

theorem suffix (b : Block) (k : Nat) : b.slot (b.slots.size+k) = b.base+k := by
  simp [slot]

theorem bounds {b : Block} (h : b.ready n = true) (k i : Nat) :
    b.slot i < n+k ↔ i < b.slots.size+k := by
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp h
  have base := Nat.eq_of_beq_eq_true eq
  by_cases lt : i < b.slots.size
  · have below : b.slots[i] < n :=
      of_decide_eq_true (List.all_eq_true.mp ok _ (List.getElem_mem (l := b.slots.toList) lt))
    rw [slot,Array.getElem?_eq_getElem lt,Option.getD_some]
    exact iff_of_true (Nat.lt_add_right k below) (Nat.lt_add_right k lt)
  · have e := b.suffix (i-b.slots.size)
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at e
    rw [e,base,Nat.add_lt_add_iff_left]
    rw [← Nat.add_lt_add_iff_left (k := b.slots.size),Nat.add_sub_of_le (Nat.le_of_not_lt lt)]

end Block

def statements (g : Graph) := (layout g).flatMap Block.statements
def proofs (g : Graph) := (layout g).flatMap Block.proofs

end Graph

namespace Segments
open Graph

/-- Relocate a locally derived segment after any checked prefix that
    contains its dependencies with exactly the specified binding images. -/
theorem chainRelocated {b : Block} (a : Derives [] m ps E)
    (d : Derives D b.part.spec b.part.proofs F) (e : Embedding b.slot D E)
    (src : D.length = b.slots.size) (dst : E.length = b.base) :
    ∃ G, Derives [] (m ++ b.statements) (ps ++ b.proofs) G ∧ Valid G ∧ Embedding b.slot F G := by
  obtain ⟨G,t,w⟩ := d.relocate e (by intro k; rw [src,dst,b.suffix])
  exact ⟨G,append a t,t.valid (a.valid .start),w⟩

/-- A successful segment returns its actual remaining allowance. Shared
    dependencies are checked once; a proof cannot spill into a neighbor. -/
def remainingGraph {E : Env} (v : Valid E) : List Block → Nat → Option Nat
  | [], gas => some gas
  | b :: bs, gas =>
    if b.ready E.length then
      match (checkDecls E v b.statements b.proofs).run (allowance gas) with
      | none => none
      | some (⟨_,d⟩,left) =>
        if left ≤ allowance gas then remainingGraph (d.valid v) bs (gas - allowance gas + left)
        else none
    else none

/-- Compose an actual module run (possibly split further by `chain`) with
    the rest of the graph, at the exact environment and remaining fuel. -/
theorem chainGraph {E : Env} {v : Valid E} {b : Block} {bs : List Block}
    (ready : b.ready E.length = true)
    (h : remaining v b.statements b.proofs (allowance gas) = some left)
    (le : left ≤ allowance gas)
    (tail : remainingGraph (validAfter h) bs (gas - allowance gas + left) = some k) :
    remainingGraph v (b :: bs) gas = some k := by
  obtain ⟨⟨⟨F,d⟩,l⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  replace tail : ∀ w : Valid (extend E b.statements b.proofs),
      remainingGraph w bs (gas - allowance gas + l) = some k := fun _ => tail
  rw [result d] at tail
  simp only [remainingGraph,ready,↓reduceIte,ok,le]
  exact tail (d.valid v)

/-- Reuse an existing segmented kernel reduction when its entire cost
    fits the smaller module allowance. Each boundary must match both
    streams after relocation, down to the last proof node. -/
abbrev ThroughBlocks (bs : List Block) (n gas : Nat) :=
  remaining .start ((bs.take n).flatMap Block.statements)
    ((bs.take n).flatMap Block.proofs) 2000000 = some gas

theorem afterBlock {bs : List Block} {i gas left k : Nat}
    (h : ThroughBlocks bs i gas) (g : ThroughBlocks bs (i+1) left)
    (lt : i < bs.length) (ok : bs[i].ready ((bs.take i).flatMap Block.statements).length = true)
    (cap : gas ≤ 2000000) (le : left ≤ gas)
    (tail : remainingGraph (validAfter g) (bs.drop (i+1)) left = some k) :
    remainingGraph (validAfter h) (bs.drop i) gas = some k := by
  replace tail : ∀ w : Valid (extend [] ((bs.take (i+1)).flatMap Block.statements)
      ((bs.take (i+1)).flatMap Block.proofs)), remainingGraph w (bs.drop (i+1)) left = some k :=
    fun _ => tail
  unfold ThroughBlocks at g
  simp only [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_singleton] at g
  have step := (resume h).mp g (validAfter h)
  have prev := derivesAfter h
  have ext : extend [] ((bs.take (i+1)).flatMap Block.statements)
      ((bs.take (i+1)).flatMap Block.proofs) =
      extend (extend [] ((bs.take i).flatMap Block.statements) ((bs.take i).flatMap Block.proofs))
        bs[i].statements bs[i].proofs := by
    simp only [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_singleton]
    exact result (append prev (derivesAfter step))
  rw [ext] at tail
  have gasEq : allowance gas = gas := Nat.min_eq_left cap
  rw [List.drop_eq_getElem_cons lt]
  refine chainGraph (left := left) ?_ (by rwa [gasEq]) (by rwa [gasEq]) ?_
  · simpa only [prev.counts.1,List.length_nil,Nat.zero_add] using ok
  · rw [show gas - allowance gas + left = left by rw [gasEq,Nat.sub_self,Nat.zero_add]]
    exact tail (validAfter step)

theorem graphResult {E : Env} {v : Valid E} {bs : List Block}
    (h : remainingGraph v bs gas = some k) :
    k ≤ gas ∧ (∀ b ∈ bs, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
      ∃ F, Derives E (bs.flatMap Block.statements) (bs.flatMap Block.proofs) F := by
  induction bs generalizing E gas with
  | nil =>
    have eq : gas = k := Option.some.inj h
    exact ⟨Nat.le_of_eq eq.symm,by simp,E,.done⟩
  | cons b bs ih =>
    rw [remainingGraph] at h
    split at h
    · rename_i ready
      split at h
      · contradiction
      rename_i F d l _
      split at h
      · rename_i within
        obtain ⟨le,scope,G,t⟩ := ih h
        have first := LocalTables.reflect (Block.bounds ready) d.tables
        have cap : allowance gas ≤ gas := Nat.min_le_left _ _
        have bound := Nat.le_trans le (Nat.add_le_add_left within _)
        rw [Nat.sub_add_cancel cap] at bound
        exact ⟨bound,List.forall_mem_cons.mpr ⟨first,scope⟩,G,append d t⟩
      · contradiction
    · contradiction

end Segments

theorem Derives.prefixOf (h : Derives E m ps F) : Prefix E F := by
  induction h with
  | done => exact fun _ _ e => e
  | defn _ _ _ _ _ ih | thm _ _ _ _ _ ih =>
    intro i b get
    apply ih
    rw [Index.left (index_bound get),get]

private theorem Prefix.last (h : Prefix (E ++ [b]) F) : itemAt F E.length = some b :=
  h (Index.last E b)

theorem Derives.binding {i : Nat} (h : Derives E m ps F) (get : itemAt m i = some d) :
    ∃ b, itemAt F (E.length+i) = some b ∧ b.transparent = d.definition.isSome ∧
      table (E.length+i) d.statement = some b.ty ∧
      ∀ body, d.definition = some body → table (E.length+i) body = some b.body := by
  induction h generalizing i with
  | done => contradiction
  | defn k a t _ next ih | thm k a t _ next ih =>
    cases i with
    | zero =>
      cases get
      refine ⟨_,next.prefixOf.last,?_⟩
      simp [k,a,t]
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih (i := i) get

theorem Derives.transparency {i : Nat} (h : Derives E m ps F) (get : itemAt m i = some d) :
    ∃ b, itemAt F (E.length+i) = some b ∧ b.transparent = d.definition.isSome := by
  obtain ⟨b,e,flag,_⟩ := h.binding get
  exact ⟨b,e,flag⟩

def checkGraph (fuel : Nat) (g : Graph) : Bool :=
  fuel ≤ Graph.maxFuel && Graph.admissible g &&
  (Segments.remainingGraph .start (Graph.layout g) fuel).isSome

def GraphDerivable (g : Graph) :=
  Graph.admissible g = true ∧
  (∀ b ∈ Graph.layout g, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
  ∃ E, Valid E ∧ Derives [] (Graph.statements g) (Graph.proofs g) E

theorem checkGraph_sound (fuel : Nat) (g : Graph) (h : checkGraph fuel g = true) :
    GraphDerivable g := by
  obtain ⟨bounds,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,scope,E,t⟩ := Segments.graphResult run
  exact ⟨(Bool.and_eq_true_iff.mp bounds).2,scope,E,t.valid .start,t⟩

theorem checkGraph_zero (g : Graph) : checkGraph 0 g = false := by
  cases g with
  | nil => rfl
  | cons p g =>
    cases p with
    | mk deps m ps =>
      cases m with
      | nil => simp [checkGraph,Graph.admissible,bounded]
      | cons =>
        refine Bool.and_eq_false_iff.mpr (.inr ?_)
        simp only [Graph.layout,Graph.indexed,List.zipIdx_cons,List.map_cons,Segments.remainingGraph]
        split <;> rfl

namespace ReplayCheck
open Graph

-- Admission precedes any kernel work. When an individual proof stream
-- or live frontier is malformed, identify its first invalid boundary.
private def invalid (g : Graph) (fuel : Nat) : Diagnostic := Id.run do
  let gas := allowance fuel
  let bad : Diagnostic := {stop := ⟨.malformed,"graph",gas⟩,allowance := gas}
  if !topology g then return bad
  let mut n := 180
  for (p,i) in g.zipIdx do
    let part := {bad with segment := some i}
    let mut ps := p.proofs
    for (d,j) in p.spec.zipIdx do
      let k := if d.definition.isSome then 0 else 1
      let some next := Graph.live n [d] (ps.take k) |
        return {part with
          index := some j,slot := some (start g i + j),name := d.name
          stop := ⟨.malformed,if ps.length < k then "missing-proof" else "live-nodes",gas⟩}
      n := next
      ps := ps.drop k
    if !ps.isEmpty then return {part with stop := ⟨.malformed,"surplus-proof",gas⟩}
    if !bounded p.spec p.proofs then return part
  return bad

private def blocks (E : Env) (v : Valid E) :
    Nat → (bs : List Block) → Nat → Except Diagnostic (Receipt
      ((∀ b ∈ bs, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
       ∃ F, Derives E (bs.flatMap Block.statements) (bs.flatMap Block.proofs) F))
  | _, [], gas => .ok ⟨gas,by simp,E,.done⟩
  | i, b :: bs, gas => do
    let cap := allowance gas
    let bad : Diagnostic := {stop := ⟨.malformed,"layout",cap⟩,allowance := cap,segment := some i}
    if ready : b.ready E.length then
      let (⟨F,d⟩,left) ← declarations i cap E v 0 b.statements b.proofs cap
      if left > cap then throw bad
      let tail ← blocks F (d.valid v) (i+1) bs (gas - cap + left)
      return ⟨tail.remaining,by
        obtain ⟨scope,G,t⟩ := tail.sound
        have first := LocalTables.reflect (Block.bounds ready) d.tables
        exact ⟨List.forall_mem_cons.mpr ⟨first,scope⟩,G,Segments.append d t⟩⟩
    else throw bad

/-- Success supplies the full relocated derivation, including the scope
    of each original table. No diagnostic is consumed as evidence. -/
def runGraph (fuel : Nat) (g : Graph) : Except Diagnostic (Receipt (GraphDerivable g)) := do
  if fuel > Graph.maxFuel then
    throw {stop := ⟨.malformed,"budget",fuel⟩,allowance := fuel}
  if h : Graph.admissible g then
    let result ← blocks [] .start 0 (Graph.layout g) fuel
    return ⟨result.remaining,by
      obtain ⟨scope,F,d⟩ := result.sound
      exact ⟨h,scope,F,d.valid .start,d⟩⟩
  else throw (invalid g fuel)

end ReplayCheck
end Oath
