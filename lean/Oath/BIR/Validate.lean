import Oath.BIR.Release
import Oath.BIR.Generic.CallDomain

/- Every coordinate is resolved against the same, consumer-checked image.
   No input can supply a replacement instruction, a frame or a byte span. -/
namespace Oath.BIR.Validate
open Generic

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

-- A report used for a mathematical or contract claim has plain value
-- parameters. Counted frame metadata must agree with the initial slots.
def plainEntry (m : V31.Module) : Bool :=
  m.abi != .report || m.frames.all fun frame =>
    let f := frame.fn
    let slots := f.params.map (·.slot)
    (f.counted.regs ++ f.counted.slots).all (· == (false,false)) &&
      f.counted.blocks.head?.any fun b =>
        b.runs.flatMap (fun (n,v) => List.replicate n v) ==
          (List.range f.slots.length).map (fun i => if slots.contains i then 1 else 0)

structure Reader where
  image : V31.Module
  coversExport : Bool

set_option backward.match.sparseCases false in
def enabled : V31.EntryAbi → Check → Bool
  | .report, .arithmetic _ ⟨64,true⟩ op .. => [.add,.sub,.mul,.rem].contains op
  | .report, .load _ _ _ ⟨8,.owned _⟩ | .report, .store _ _ _ ⟨8,.owned _⟩ => true
  | .library, .arithmetic _ ⟨32,false⟩ .add .. | .library, .load _ _ _ ⟨32,.slice _⟩ => true
  | _, _ => false

set_option backward.match.sparseCases false in
def request (m : V31.Module) (k : Site) : Option Batch.Request := do
  guard (k.definition = m.entry)
  let some i := fetch m.image.code k | none
  let .guard check .checked := i.action | none
  guard (enabled m.abi check)
  return ⟨k,i.frame,check,i.origin,i.fields⟩

structure Proposal where
  rows : List Batch.Request
  bytes : List Nat
  coversExport : Bool

-- The immutable interpretation includes the parameter layout and helper
-- signatures. Reconstruct these on the actual candidate, too.
def viewInterface (src dst : List Nat) :=
  (Immutable.decode src).any fun p => (Immutable.decode dst).any fun q =>
    decide (q.main = p.main ∧ q.leaves = p.leaves)

set_option backward.match.sparseCases false in
def proposal (r : Reader) (src : List Nat) (sites : List Site)
    (candidate : Option (List Nat)) : Except String (Option Proposal) := do
  if sites.isEmpty then
    unless candidate.isNone do throw "candidate without edits"
    return none
  let some rows := sites.mapM (request r.image) | throw "unsupported edit"
  let dst := candidate.getD (rows.foldl (fun bs row =>
    row.fields.foldl (fun b f => b.set f.first row.check.tags.2) bs) src)
  unless Batch.validate rows src dst do throw "candidate BIR"
  unless r.image.abi != .library || viewInterface src dst do throw "candidate Library interface"
  return some ⟨rows,dst,r.coversExport⟩

structure Link where
  platform : String
  symbol : String
  original : List Nat
  candidate : List Nat

def viewLink (src dst before after : List Nat) :=
  (Immutable.decode src).any fun p => (Immutable.decode dst).any fun q =>
    (Immutable.decode before).any fun a => (Immutable.decode after).any fun b =>
      decide (p.key = a.key ∧ q.key = b.key ∧ b.main = a.main ∧ b.leaves = a.leaves)

-- Relocate the entire transaction and check both release links.
def bound (hash : Opt.Release.Measure) (l : Link) (p : Proposal) (src : List Nat) :
    Option Opt.Release.Receipt := do
  let arch ← [Opt.Release.Platform.web,.linux].find? (fun t => decide (t.name = octets l.platform))
  let m ← V31.decodeModule src
  let roster ← Opt.Release.inventory m [(m.entry,octets l.symbol)]
  guard (m.abi != .library || viewLink src p.bytes l.original l.candidate)
  Opt.Release.replay hash roster m.target arch p.rows src p.bytes l.original l.candidate

theorem bound_checked {hash : Opt.Release.Measure} (h : bound hash l p src = some pin) :
    ∃ arch m roster, arch.name = octets l.platform ∧ Generic.V31.decodeModule src = some m ∧
      Opt.Release.inventory m [(m.entry,octets l.symbol)] = some roster ∧
      Opt.Release.check hash pin roster m.target arch p.rows src p.bytes l.original l.candidate ∧
      (m.abi = .library → viewLink src p.bytes l.original l.candidate = true) := by
  obtain ⟨arch,target,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,wire,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨roster,selected,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,views,pass⟩ := Option.bind_eq_some_iff.mp rest
  have hit := List.find?_some target
  refine ⟨arch,m,roster,of_decide_eq_true hit,wire,selected,decide_eq_true pass,?_⟩
  intro lib
  simp [guard,lib] at views
  exact views

def coversExport (c : Reference.Request) (m : V31.Module) (budget : Nat) :=
  m.frames.length == 1 && c.input.width >= 8 && c.input != .i64 &&
    (Recursion.Side.select m c.implementation budget).any fun a =>
      Recursion.Prefix.accepts c.interval c.input a.prefixOf

end Oath.BIR.Validate
