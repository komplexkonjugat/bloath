import Oath.Wasm.LLVM.Siblings
import Oath.Ground.Gate
import Oath.Ground.Composition

/- The consumer chooses the ordered release links, the complete edit
   sets, the baseline and the trap ABI. A sidecar may identify bodies;
   correspondence is always recomputed on the actual module. -/
namespace Oath.Wasm.LLVM
open BIR.Generic
open Ground.GroundGate (Pair)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure UnitSpec where
  target : Target
  release : Pair

def UnitSpec.Bound (u : UnitSpec) (old new : Bytes) :=
  let r := u.release
  let t := u.target
  ∃ (m n : V31.Module) (a : ABI),
    V31.decodeModule r.original = some m ∧ V31.decodeModule r.candidate = some n ∧
    ABI.bind m t.symbol = some a ∧ ABI.bind n t.symbol = some a ∧
    Batch.Exact m.image r.requests r.original r.candidate ∧
    n.image = Batch.candidate m.image r.requests ∧
    (∀ k ∈ Batch.sites r.requests, k.definition = a.id) ∧
    Corresponds old a (specOf t a m) ∧ Corresponds new a (specOf t a m) ∧
    Corresponds new a (specOf t a n)

theorem batch_exact {r : Pair} {m n : V31.Module}
    (pre : V31.decodeModule r.original = some m)
    (post : V31.decodeModule r.candidate = some n)
    (h : Batch.validate r.requests r.original r.candidate) :
    Batch.Exact m.image r.requests r.original r.candidate ∧
    n.image = Batch.candidate m.image r.requests := by
  obtain ⟨p,hp,hq,exact⟩ := Batch.validated h
  rw [V31.decode,pre,Option.map_some] at hp
  rw [V31.decode,post,Option.map_some] at hq
  cases hp
  exact ⟨exact,Option.some.inj hq⟩

theorem unedited {m n : V31.Module} {rs : List Batch.Request}
    (image : n.image = Batch.candidate m.image rs)
    {k : Site} (other : k ∉ Batch.sites rs) :
    fetch n.image.code k = fetch m.image.code k := by
  rw [image,Batch.candidate]
  simp only [fetch_rewrite]
  cases fetch m.image.code k with
  | none => rfl
  | some => rw [Option.map_some,BIR.Generic.select,ite_eq_right other]

-- A promotion cannot certify its own safety. Check the optimized module
-- against the original checked semantics as well as the entire candidate.
def UnitSpec.prove (u : UnitSpec) (old new : Bytes) : Check (u.Bound old new) := do
  let t := u.target
  let r := u.release
  match pre : V31.decodeModule r.original,post : V31.decodeModule r.candidate with
  | some m,some n =>
    match left : ABI.bind m t.symbol with
    | none => none
    | some a =>
      if ok : ABI.bind n t.symbol = some a ∧ Batch.validate r.requests r.original r.candidate ∧
          (Batch.sites r.requests).all (fun k => decide (k.definition = a.id)) then
        let b ← compare t old a m
        let c ← compare t new a m
        let d ← compare t new a n
        return ⟨by
          obtain ⟨exact,image⟩ := batch_exact (r := r) pre post ok.2.1
          exact ⟨m,n,a,pre,post,left,ok.1,exact,image,
            fun _ mem => of_decide_eq_true (List.all_eq_true.mp ok.2.2 _ mem),
            b.down,c.down,d.down⟩⟩
      else none
  | _,_ => none

structure Job where
  baseline : Bytes
  units : List UnitSpec

def Job.targets (j : Job) := j.units.map UnitSpec.target

abbrev Sidecar := List (Target × Definition)

def hints (xs : List Target) (wasm : Bytes) : Option Sidecar := do
  let m ← decode wasm
  xs.mapM fun t => do
    let i ← m.exported t.symbol
    return (t,← m.definition i)

def Job.accept (j : Job) (wasm : Bytes) :=
  !j.units.isEmpty && decide ((j.targets.map Target.symbol).Pairwise (· ≠ ·)) &&
    isolate j.targets j.baseline wasm &&
    j.units.all (fun u => (u.prove j.baseline wasm).isSome)

def Job.check (j : Job) (wasm : Bytes) (h : Sidecar) :=
  decide (hints j.targets wasm = some h) && j.accept wasm

theorem Job.sound {j : Job} {wasm : Bytes} (ok : j.accept wasm) :
    j.units ≠ [] ∧ Isolated j.targets j.baseline wasm ∧
    ∀ u ∈ j.units, u.Bound j.baseline wasm := by
  obtain ⟨p,units⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,stable⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨nonempty,_⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨by intro eq; rw [eq] at nonempty; contradiction,
    isolated stable,fun u mem => checked (x := u.prove j.baseline wasm)
      (List.all_eq_true.mp units u mem)⟩

theorem Job.bound {j : Job} {wasm : Bytes} {h : Sidecar} (ok : j.check wasm h) :
    hints j.targets wasm = some h ∧ Isolated j.targets j.baseline wasm ∧
    ∀ u ∈ j.units, u.Bound j.baseline wasm := by
  obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true same,(sound valid).2⟩

-- Project an arbitrary actual execution, including noncanonical replies,
-- back onto the consumer's *original* release link in either mode.
theorem Job.execution {j : Job} {wasm : Bytes} {h : Sidecar} (ok : j.check wasm h)
    {u : UnitSpec} (selected : u ∈ j.units)
    {m : V31.Module} (src : V31.decodeModule u.release.original = some m)
    {a : ABI} (entry : ABI.bind m u.target.symbol = some a)
    {args : List BIR.Opt.Release.Arg} {s v : Wasm.State} (call : a.invoke wasm args = some s)
    {n : Nat} (steps : Ground.Path Wasm.Step s n v) (done : v.stopped) (mode : BIR.Mode) :
    ∃ fuel y k i, Ground.Path Trace.step ⟨fuel,{},s⟩ n y ∧ y.state = v ∧
      Ground.Path (Wide m.image.code) (a.entry.start args mode) k i ∧
      (specOf u.target a m).matches mode y i := by
  obtain ⟨_,_,_,pre,_,sym,_,_,_,_,_,proof,_⟩ := (bound ok).2.2 u selected
  cases Option.some.inj (src.symm.trans pre)
  cases Option.some.inj (entry.symm.trans sym)
  obtain ⟨valid,start⟩ := ABI.invoked.mp call
  exact proof.agree (mode := mode) valid start steps done

theorem Job.no_hint {j : Job} {wasm : Bytes} {u : UnitSpec}
    (mem : u ∈ j.units) (bad : ¬u.Bound j.baseline wasm) (h : Sidecar) :
    j.check wasm h = false :=
  Bool.eq_false_iff.mpr fun ok => bad ((bound ok).2.2 u mem)

theorem Job.refuse {j : Job} {wasm : Bytes} {u : UnitSpec}
    (mem : u ∈ j.units) (bad : (u.prove j.baseline wasm).isSome = false) (h : Sidecar) :
    j.check wasm h = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2 u mem
  exact Bool.false_ne_true (bad.symm.trans yes)

end Oath.Wasm.LLVM
