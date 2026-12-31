import Oath.X64.LLVM.Calls.Engine

namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (Wide)
open Oath.Ground (Path)
open Oath.X64.LLVM.Target (Image)
open Arch (World)
set_option backward.match.sparseCases false

structure Certificate where
  source : BIR.Generic.V31.Module
  image : Image
  abi : ABI

def Certificate.start (c : Certificate) (name : Octets) (ρ : Inputs) (mode : BIR.Mode) :=
  (entry c.source.entry name c.abi).start (args ρ c.abi.inputs) mode

def sourceAnswer (c : Certificate) (f : Frame) (l : Log) :=
  eval c.source l (c.source.image.code.length * (f.trace.length+1))
    (.run (beginAt c.source.entry c.abi f.trace.reverse))

def Log.predicate (l : Log) (r : Record) (high : Bool) (bit : Nat) :=
  {l with rows := ⟨.compare (order high),r.format,r.left,r.right,.lit bit⟩ :: l.rows}

-- A scalar min/max folds the comparison and both control paths. Check
-- both results in the original operand order. The false arm includes
-- unordered inputs, both signed zeros, and signaling NaNs in source two.
def arms (c : Certificate) (f : Frame) (out : Answer) (r : Record) :=
  match r.op with
  | .extreme high 0 => decide (out = Answer.value r.result ∧
      sourceAnswer c f (f.bank.log.predicate r high 1) = some (Answer.value r.left) ∧
      sourceAnswer c f (f.bank.log.predicate r high 0) = some (Answer.value r.right))
  | _ => false

def agrees (c : Certificate) (f : Frame) (out : Answer) :=
  let l := f.bank.log
  decide (sourceAnswer c f l = some out) || l.rows.any (arms c f out) || match out with
  | .value x => decide (x.top ≤ 1 ∧
      sourceAnswer c f (l.assumeBit x true) = some (.value (.lit 1)) ∧
      sourceAnswer c f (l.assumeBit x false) = some (.value (.lit 0)))
  | _ => false

-- Search is finite. The wrapper may be revisited on recovery; reserve
-- another traversal per bit of a machine word for recursive descent.
-- These numbers bound validation only and never cap a concrete trace.
def budget (c : Certificate) :=
  2*c.image.elf.boundaries.length + 64*c.source.image.code.length

def walk (c : Certificate) : Nat → Frame → Bool
  | 0,_ => false
  | k+1,f => (advanceAll c.image c.abi f).any fun us => us.all fun
    | .run g => walk c k g
    | .stop ans => agrees c f ans

def seed (c : Certificate) (stale : Bool) : Frame :=
  {bank := {
    file := Target.initial c.abi c.image.elf.entry.value stale,
    fresh := c.abi.inputs.foldl (fun k p => max k (p.slot+1)) 0}}

def check (bir : BIR.Generic.V31.Bytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :
    Option Certificate := do
  let m ← BIR.Generic.V31.decodeModule bir
  let a ← LLVM.select m name
  let e ← image elf name
  let c : Certificate := ⟨m,e,a⟩
  Option.guard (fun _ => sidecar.all (fun h => decide (h = hint e)) &&
    walk c (budget c) (seed c false) && walk c (budget c) (seed c true)) c

def validate (bir : BIR.Generic.V31.Bytes) (elf : Bytes) (name : Octets) (sidecar : Option Hint := none) :=
  (check bir elf name sidecar).isSome

variable {c : Certificate} {ρ : Inputs} {f : Frame} {l : Log} {name : Octets}

def Reflects (c : Certificate) (ρ : Inputs) (out : Outcome) := ∀ name mode,
  ∃ n j, Path (Wide c.source.image.code) (c.start name ρ mode) n j ∧
    Sees c.source.image.code mode j out

theorem reflects (v : l.Valid ρ) (hit : sourceAnswer c f l = some ans) :
    Reflects c ρ (ans.eval ρ) := by
  intro name mode
  rw [Certificate.start,begins _ _ _ _ _ f.trace.reverse]
  exact eval_ok v hit ⟨.empty,rfl⟩

theorem Log.predicate_ok {r : Record} (v : l.Valid ρ)
    (eq : r.format.binary (order high) (r.left.eval ρ) (r.right.eval ρ) = bit) :
    (l.predicate r high bit).Valid ρ := by
  refine ⟨v.1,fun u mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl|old
  · exact eq
  · exact v.2 _ old

theorem arms_ok (v : f.bank.log.Valid ρ) (hit : f.bank.log.rows.any (arms c f ans)) :
    Reflects c ρ (ans.eval ρ) := by
  obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp hit
  have val := v.2 _ mem
  unfold arms at ok
  split at ok <;> try contradiction
  rename_i high op
  obtain ⟨rfl,yes,no⟩ := of_decide_eq_true ok
  unfold Record.valid at val
  rw [op,Operation.means,← extreme] at val
  change Reflects c ρ (.normal (r.result.eval ρ))
  rw [← val]
  have bit : r.format.binary (order high) (r.left.eval ρ) (r.right.eval ρ) = 1 ∨
      r.format.binary (order high) (r.left.eval ρ) (r.right.eval ρ) = 0 := by
    simp only [BIR.Generic.FP.binary,ite_eq_left (show 21 ≤ order high by cases high <;> decide)]
    cases r.format.predicate (order high) (r.left.eval ρ) (r.right.eval ρ) <;> decide
  rcases bit with one|zero
  · rw [ite_eq_left one]; exact reflects (Log.predicate_ok v one) yes
  · rw [zero,ite_eq_right Nat.zero_ne_one]; exact reflects (Log.predicate_ok v zero) no

theorem agrees_ok (v : f.bank.log.Valid ρ) (hit : agrees c f ans) :
    Reflects c ρ (ans.eval ρ) := by
  rcases Bool.or_eq_true_iff.mp hit with direct|split
  · rcases Bool.or_eq_true_iff.mp direct with eq|alt
    · exact reflects v (of_decide_eq_true eq)
    · exact arms_ok v alt
  cases ans with
  | fault => contradiction
  | value x =>
    obtain ⟨bound,yes,no⟩ := of_decide_eq_true split
    change Reflects c ρ (.normal (x.eval ρ))
    by_cases h : x.eval ρ = 1
    · rw [h]; exact reflects (Log.assumed v (decide_eq_true h)) yes
    · have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (Nat.lt_of_le_of_ne (Nat.le_trans (x.bounded ρ) bound) h))
      rw [zero]; exact reflects (Log.assumed v (decide_eq_false h)) no

structure Checked (bir : BIR.Generic.V31.Bytes) (elf : Bytes) (name : Octets) (c : Certificate) : Prop where
  decoded : BIR.Generic.V31.decodeModule bir = some c.source
  signature : LLVM.select c.source name = some c.abi
  file : image elf name = some c.image
  covered : ∀ stale, walk c (budget c) (seed c stale)

theorem checked (ok : check bir elf name sidecar = some c) :
    Checked bir elf name c ∧ ∀ u, sidecar = some u → regenerate elf name = some u := by
  simp only [check,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true] at ok
  obtain ⟨m,decode,a,sg,e,file,rfl,⟨⟨extra,clean⟩,stale⟩⟩ := ok
  refine ⟨⟨decode,sg,file,fun flag => ?_⟩,?_⟩
  · cases flag
    · exact clean
    · exact stale
  · rintro u rfl
    have eq : u = hint e := of_decide_eq_true extra
    rw [regenerate,file,eq]; rfl

theorem no_authority (ok : check bir elf name sidecar = some c) : check bir elf name = some c := by
  have v := (checked ok).1
  simp only [check,bind,Option.bind,v.decoded,v.signature,v.file,v.covered]
  rfl

end Oath.X64.LLVM.Calls
