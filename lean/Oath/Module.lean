import Oath.Infer

/- Surface `.proof` language declaration tables and typing semantics (NOT a kernel).
   All checking is performed by `OathKernel` (`OathKernel.Dependent.replay`). -/
namespace Oath

inductive Node where
  | var (index : Nat)
  | univ (level : Nat)
  | pi (domain body : Nat)
  | lam (domain body : Nat)
  | app (callee argument : Nat)
  | con (op : Prim)
  | glob (slot : Nat)
  deriving Repr, DecidableEq

abbrev Terms := List Node

structure Declaration where
  name : String
  statement : Terms
  definition : Option Terms := none
  deriving Repr, DecidableEq

abbrev Module := List Declaration

def expand (slots : Nat) (a : Array Term) : Node → Option Term
  | .var i => if i < maxDepth then some (.var i) else none
  | .univ i => if i < 32 then some (.univ i) else none
  | .glob i => if i < slots then some (.glob i) else none
  | .con c => some (.con c)
  | .app i j => Term.app <$> a[i]? <*> a[j]?
  | .pi i j => Term.pi <$> a[i]? <*> a[j]?
  | .lam i j => Term.lam <$> a[i]? <*> a[j]?

def table (slots : Nat) (nodes : Terms) : Option Term := do
  guard (nodes.length ≤ 8192)
  let a ← nodes.foldlM (fun acc n => acc.push <$> expand slots acc n) #[]
  a.back?

/- Wire identifiers are ASCII, with a byte limit. Keep the two ranges
   explicit so this rule is independent of library character classes. -/
private def initial (c : UInt8) : Bool :=
  c.toNat == '_'.toNat || ('a'.toNat ≤ c.toNat && c.toNat ≤ 'z'.toNat) ||
    ('A'.toNat ≤ c.toNat && c.toNat ≤ 'Z'.toNat)

def validLabel (s : String) : Bool :=
  s.utf8ByteSize ≤ 64 && match s.toUTF8.data.toList with
    | [] => false
    | c :: cs => initial c && cs.all (fun x =>
        initial x || ('0'.toNat ≤ x.toNat && x.toNat ≤ '9'.toNat))

def bounded (m : Module) (proofs : List Terms) : Bool :=
  !m.isEmpty && m.length ≤ 512 && proofs.length ≤ m.length &&
  m.all (fun d => validLabel d.name) && decide (m.map Declaration.name).Nodup &&
  (m.map fun d => d.statement.length + (d.definition.getD []).length).sum +
    (proofs.map List.length).sum ≤ 32768

/-- Declaration rules consume exactly the theorem witnesses in order.
    Names play no role in resolving a reference. There is no rule for a
    missing body, a forward reference, or a leftover proof. -/
inductive Derives : Env → Module → List Terms → Env → Prop where
  | done : Derives E [] [] E
  | defn : d.definition = some body → table E.length d.statement = some A →
      table E.length body = some t → Checks E t A →
      Derives (E ++ [⟨A,t,true⟩]) ds ps F → Derives E (d :: ds) ps F
  | thm : d.definition = none → table E.length d.statement = some A →
      table E.length proof = some t → Checks E t A →
      Derives (E ++ [⟨A,t,false⟩]) ds ps F → Derives E (d :: ds) (proof :: ps) F

def ModuleDerivable (m : Module) (proofs : List Terms) :=
  bounded m proofs = true ∧ ∃ E, Derives [] m proofs E

theorem Derives.valid (h : Derives E m ps F) (v : Valid E) : Valid F := by
  induction h with
  | done => exact v
  | defn _ _ _ c _ ih | thm _ _ _ c _ ih => exact ih (.extend v c)

/-- The two streams end together. A transparent definition adds a slot
    without consuming a proof; an opaque theorem adds one of each. -/
theorem Derives.counts (h : Derives E m ps F) :
    F.length = E.length + m.length ∧ ps.length = (m.filter (·.definition.isNone)).length := by
  induction h with
  | done => simp
  | defn k _ _ _ _ ih | thm k _ _ _ _ ih =>
    simp [k, ih.1, ih.2, Nat.add_comm, Nat.add_left_comm]

namespace ReplayCheck

/-- Indices are zero-based. `slot` includes preceding modules. Fuel is
    local to the current module; `before` records the balance on entry
    to the failing declaration. A rejected frame has no trusted location. -/
structure Diagnostic where
  stop : Stop
  allowance : Nat
  segment : Option Nat := none
  index : Option Nat := none
  slot : Option Nat := none
  name : String := ""
  before : Nat := allowance

def Diagnostic.render (d : Diagnostic) : String :=
  let number := fun (n : Option Nat) => (n.map toString).getD "-"
  let reason := match d.stop.reason with
    | .fuel => "fuel_exhausted"
    | .depth => "depth_limit"
    | .mismatch => "type_mismatch"
    | .malformed => "malformed"
  s!"category={reason} stage={d.stop.stage} module={number d.segment} " ++
  s!"declaration={number d.index} name={if validLabel d.name then d.name else "-"} slot={number d.slot} " ++
  s!"consumed={d.allowance-d.stop.remaining} remaining={d.stop.remaining} " ++
  s!"declaration_start={d.before} declaration_consumed={d.before-d.stop.remaining}"

def frameError (fuel : Nat) (msg : String) : String :=
  let d : Diagnostic := {stop := ⟨.malformed,"frame",fuel⟩,allowance := fuel}
  s!"{d.render}: {msg}"

structure Receipt (P : Prop) where
  remaining : Nat
  sound : P

end ReplayCheck
end Oath
