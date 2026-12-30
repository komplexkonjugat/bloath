import Oath.X64.LLVM.Source
import Oath.BIR.Generic.ReleaseLink

/- The consumer chooses the linked module and exact export. Its v32
   export field binds the ELF name. No other function's body is compiled
   or used to supply an input, expression or hypothesis. -/
namespace Oath.X64.LLVM
open Oath.BIR.Generic hiding Input Signature
open Oath.BIR.Opt.Release (Arg Export Param Platform exportAt)
open Structural.Numeric (Input Signature)
set_option backward.match.sparseCases false

structure ABI where
  inputs : List Input
  width : Nat
  vector : Bool

def param (p : Input) := (p.slot,Param.word p.width)
def argument (p : Input) := Expr.arg p.slot p.width

-- A one-bit BIR word does not describe the required padding in AL or
-- DIL. Keep booleans internal until the entire byte has an ABI rule.
def ABI.valid (a : ABI) :=
  (if a.vector then [32,64] else [8,16,32,64]).contains a.width &&
    a.inputs.all fun p => [8,16,32,64].contains p.width &&
      match p.channel with | .stack _ => false | _ => true

def resultWidth (m : V31.Module) (fn : V31.Function) : Option Nat := do
  match ← V31.nth m.types fn.result with
    | .number t => some t.bits
    | .float w => do guard (FP.ofWidth w).isSome; pure w
    | _ => none

def result (m : V31.Module) (fn : V31.Function) (sg : Signature) : Option Nat := do
  let width ← resultWidth m fn
  Option.guard (fun w => ABI.valid ⟨sg.params,w,sg.result.isSome⟩) width

theorem valid_result (ok : result m fn sg = some w) :
    ABI.valid ⟨sg.params,w,sg.result.isSome⟩ = true := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,valid⟩ := Option.guard_eq_some_iff.mp ok
  exact valid

def entry (id : Nat) (name : Octets) (a : ABI) : Export :=
  ⟨id,name.map UInt8.toNat,a.inputs.map param⟩

def select (m : V31.Module) (name : Octets) : Option ABI := do
  let frame ← m.frames.find? (·.fn.id == m.entry)
  let sg ← Structural.Numeric.signature m frame.fn
  let width ← result m frame.fn sg
  let a : ABI := ⟨sg.params,width,sg.result.isSome⟩
  let key := name.map UInt8.toNat
  Option.guard (fun _ => decide (m.abi = .library ∧ m.target = Platform.linux.name ∧
    frame.fn.tail.exportName = some key ∧ exportAt m (m.entry,key) = some (entry m.entry name a)) &&
    !m.usesProcess && !m.usesArena && m.consts.isEmpty && m.services.isEmpty && m.runtime.isEmpty) a

theorem selected (h : select m name = some a) :
    m.abi = .library ∧ m.target = Platform.linux.name ∧
    ∃ frame ∈ m.frames, frame.fn.id = m.entry ∧ frame.fn.tail.exportName = some (name.map UInt8.toNat) ∧
      exportAt m (m.entry,name.map UInt8.toNat) = some (entry m.entry name a) ∧
      ∃ sg, Structural.Numeric.signature m frame.fn = some sg ∧ sg.params = a.inputs ∧
        result m frame.fn sg = some a.width ∧ sg.result.isSome = a.vector := by
  simp only [select,bind,Option.bind_eq_some_iff,Option.guard_eq_some_iff,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨f,mem,sg,sigRead,_,out,rfl,⟨⟨⟨⟨⟨⟨abi,target,key,ex⟩,_⟩,_⟩,_⟩,_⟩,_⟩⟩ := h
  have hit := List.find?_some mem
  exact ⟨abi,target,f,List.mem_of_find?_eq_some mem,Nat.eq_of_beq_eq_true hit,
    key,ex,sg,sigRead,rfl,out,rfl⟩

def Source.seed (ps : List Input) : Source.Store :=
  ⟨0,0,fun
    | .reg _ => none
    | .slot i => (ps.map (fun p => (p.slot,argument p))).lookup i⟩

def args (ρ : Inputs) (ps : List Input) := ps.map fun p => Arg.word ((argument p).eval ρ)

theorem admitted (id name a ρ) : (entry id name a).valid .linux (args ρ a.inputs) = true := by
  simp only [entry,Export.valid,args,List.length_map,decide_true,Bool.true_and]
  induction a.inputs with
  | nil => rfl
  | cons p ps ih =>
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos p.width)),ih⟩

theorem seeded (id name a ρ mode) :
    (entry id name a).start (args ρ a.inputs) mode = Source.start id ρ (Source.seed a.inputs) mode := by
  simp only [Export.start,entry,args,Source.start,Source.state,Source.seed]
  congr 4
  funext l
  cases l with
  | reg => rfl
  | slot i =>
    induction a.inputs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,param,List.zip_cons_cons,List.lookup_cons]
      cases i == p.slot
      · exact ih
      · rfl

end Oath.X64.LLVM
