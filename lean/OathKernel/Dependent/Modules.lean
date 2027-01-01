import OathKernel.Dependent.Typing
import OathKernel.GraphCheck.Scope

/- Derivability of the original local tables. Resolve each global through
   the ordered import closure, then use the shared table reader to exclude
   every forward reference, including those in unused nodes. -/
namespace OathKernel.Dependent
open Oath (Graph Segment Module Terms Node)

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

abbrev Slots := Array Nat

def relocate (slots : Slots) (stop : Nat) : Node → Node
  | .glob i => .glob (slots[i]?.getD stop)
  | n => n

def localTable (slots : Slots) (stop : Nat) (t : Terms) :=
  Oath.table stop (t.map (relocate slots stop))

inductive Derives (slots : Slots) : Oath.Env → Module → List Terms → Oath.Env → Prop where
  | done : Derives slots E [] [] E
  | defn : d.definition = some rhs → localTable slots E.length d.statement = some A →
      localTable slots E.length rhs = some t → Checks E t A →
      Derives slots (E ++ [⟨A,t,true⟩]) ds ps F → Derives slots E (d::ds) ps F
  | thm : d.definition = none → localTable slots E.length d.statement = some A →
      localTable slots E.length proof = some t → Checks E t A →
      Derives slots (E ++ [⟨A,t,false⟩]) ds ps F → Derives slots E (d::ds) (proof::ps) F

theorem Derives.valid (d : Derives slots E ds ps F) (v : PrefixOK E) : PrefixOK F := by
  induction d with
  | done => exact v
  | defn _ _ _ c _ ih | thm _ _ _ c _ ih => exact ih (.extend v c)

structure Layout where
  scopes : GraphCheck.Scopes := #[]
  ranges : Array (List Nat) := #[]

def Layout.next (s : Layout) (p : Segment) (base : Nat) : Option (Slots × Layout) := do
  let scope ← GraphCheck.newScope s.scopes p.deps
  let ranges := s.ranges.push (List.range' base p.spec.length)
  let slots := (scope.order.flatMap fun i => ranges[i]?.getD []).toArray
  return (slots,⟨s.scopes.push scope,ranges⟩)

def Layout.complete (s : Layout) :=
  (s.scopes[s.scopes.size-1]?).any fun a => a.order == List.range s.scopes.size

inductive Linked : Layout → Oath.Env → Graph → Oath.Env → Prop where
  | done : s.complete = true → Linked s E [] E
  | part : s.next p E.length = some (slots,u) → Derives slots E p.spec p.proofs F →
      Linked u F ps G → Linked s E (p::ps) G

def label (name : String) : Bool :=
  let initial := fun n : Nat => n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)
  let bs := name.toUTF8.data
  bs.size ≤ 64 && bs[0]?.any (fun b => initial b.toNat) &&
    bs.toList.all (fun b => initial b.toNat || (48 ≤ b.toNat && b.toNat ≤ 57))

def live : Nat → Module → List Terms → Option Nat
  | n, [], [] => some n
  | n, d::ds, ps =>
    let m := n + d.statement.length
    match d.definition with
    | some t =>
      if m+t.length ≤ 65536 then live (m+t.length) ds ps else none
    | none =>
      match ps with
      | t::ts =>
        if m+t.length ≤ 65536 then live m ds ts else none
      | [] => none
  | _,[],_::_ => none

def bounded (g : Graph) : Bool :=
  !g.isEmpty && g.length ≤ Graph.maxModules && (g.map (·.deps.length)).sum ≤ Graph.maxEdges &&
  (g.map (·.spec.length)).sum ≤ Graph.maxDeclarations && (g.map Graph.nodes).sum ≤ Graph.maxNodes &&
  g.all (fun p => !p.spec.isEmpty && p.spec.length ≤ 512 && Graph.nodes p ≤ 32768 &&
    p.spec.all (fun d => label d.name) &&
    (p.spec.map (fun d => d.name.toUTF8.data.toList.map UInt8.toNat)).eraseDups.length == p.spec.length) &&
  (g.map (fun p => (p.deps,p.spec))).eraseDups.length == g.length &&
  (g.foldlM (fun n p => live n p.spec p.proofs) 180).isSome

def GraphDerivable (g : Graph) := bounded g = true ∧ ∃ F, Linked {} [] g F

end OathKernel.Dependent
