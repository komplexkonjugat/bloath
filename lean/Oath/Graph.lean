import Oath.Relocation

/- Surface `.proof` module-graph syntax and relocation semantics (NOT a kernel).
   All checking is performed by `OathKernel` (`OathKernel.Dependent.replay`). -/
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
def live : Nat → Module → List Terms → Option Nat
  | n, [], [] => some n
  | n, d :: ds, ps =>
    let m := n + d.statement.length
    match d.definition with
    | some t =>
      if m + t.length ≤ 65536 then live (m + t.length) ds ps else none
    | none =>
      match ps with
      | t :: ts =>
        if m + t.length ≤ 65536 then live m ds ts else none
      | [] => none
  | _, [], _ :: _ => none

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

def GraphDerivable (g : Graph) :=
  Graph.admissible g = true ∧
  (∀ b ∈ Graph.layout g, LocalTables b.slots.size b.part.spec b.part.proofs) ∧
  ∃ E, Valid E ∧ Derives [] (Graph.statements g) (Graph.proofs g) E

end Oath
