import Oath.X64.LLVM.Calls.Refinement
import Oath.X64.LLVM.Replay

namespace Oath.X64.LLVM.Calls
open Oath.Ground (Path)
open Oath.X64.LLVM.Target (Image)
open Oath.X64.LLVM.Arch (World Installed)
open Loops (Safe)
open Replay (Host Result)
set_option backward.match.sparseCases false

structure Correspondence (bir : BIR.Generic.V31.Bytes) (elf : X64.Bytes) (name : Octets)
    (c : Certificate) : Prop extends Checked bir elf name c where
  canonical : BIR.Generic.V31.decode bir = some c.source.image
  linux : c.source.abi = .library ∧ c.source.target = BIR.Opt.Release.Platform.linux.name
  exportField : ∃ f ∈ c.source.frames, f.fn.id = c.source.entry ∧
    f.fn.tail.exportName = some (name.map UInt8.toNat) ∧
    BIR.Opt.Release.exportAt c.source (c.source.entry,name.map UInt8.toNat) =
      some (entry c.source.entry name c.abi)
  bound : Bound elf name c.image
  valid : c.abi.valid = true
  architectural : ∀ b h, b.image = c.image → Installed b h c.abi →
    Safe b (-4096) b.start.core.mem → Loaded b → Arch.Refines c name b h

theorem sound (ok : check bir elf name sidecar = some c) : Correspondence bir elf name c := by
  have h := (checked ok).1
  obtain ⟨lib,linux,f,mem,id,key,ex,_,_,params,res,vec⟩ := LLVM.selected h.signature
  have valid := valid_result res
  rw [params,vec] at valid
  exact ⟨h,Option.map_eq_some_iff.mpr ⟨_,h.decoded,rfl⟩,⟨lib,linux⟩,⟨f,mem,id,key,ex⟩,
    image_ok h.file,valid,fun _ _ => refinement h⟩

theorem validated (ok : validate bir elf name sidecar = true) :
    ∃ c, check bir elf name = some c ∧ Correspondence bir elf name c := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,no_authority hit,sound hit⟩

-- A replay chooses a particular permitted payload at each production.
-- The refinement above quantifies over all choices independently.
def drive (e : Image) (h : Host) (reply : Nat → Option Nat) : Nat → Nat → Run → Option Run
  | 0,_,s => Option.guard (fun t => t.state.done) s
  | k+1,i,s => do
    if s.state.done then return s
    let event ← fetched e s.state.cpu
    let .ok p := issueCPU s.state.cpu | none
    let z ← p.answer (if Replay.count p = 0 then none else reply i)
    drive e h reply k (i+Replay.count p) (← finish e h s z event.2)

theorem driven {s t : Run} (ok : drive e h reply k i s = some t) :
    ∃ n, Path (Step e h) s n t ∧ t.state.done = true := by
  induction k generalizing i s with
  | zero =>
    obtain ⟨rfl,done⟩ := Option.guard_eq_some_iff.mp ok
    exact ⟨_,.nil,done⟩
  | succ k ih =>
    rw [drive] at ok
    split at ok
    · cases ok; exact ⟨_,.nil,by assumption⟩
    rename_i active
    obtain ⟨⟨op,ev⟩,get,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i p run
    obtain ⟨z,chosen,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,last,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n,path,done⟩ := ih rest
    have step : Step e h s u := ⟨Bool.eq_false_iff.mpr active,op,ev,get,z,
      ⟨p,run,Plan.answer_iff.mpr ⟨_,chosen⟩⟩,last⟩
    exact ⟨_,Ground.join (.more .nil step) path,done⟩

def replay (c : Certificate) (h : Host) (ρ : Inputs) (m : Machine)
    (reply : Nat → Option Nat := fun _ => none) : Option Result := do
  let before ← (h.slots.read m.core.mem).filter fun t =>
    m.core.pc == c.image.elf.entry.value && Replay.registers c.abi ρ m && !t.inTrap
  let t ← drive c.image h reply (budget c) 0 {state := {cpu := m}}
  let cpu := t.state.cpu
  let last ← h.slots.read cpu.core.mem
  let wire ← Replay.get c.image h cpu
  let bits ← Replay.value c.abi cpu
  let obs ← last.observe bits
  Option.guard (fun _ => SysV.returned m cpu && before.jump == last.jump && wire == last.code)
    ⟨cpu,obs⟩

structure Invocation (c : Certificate) (h : Host) (ρ : Inputs) (m : Machine) (r : Result) : Prop where
  pc : m.core.pc = c.image.elf.entry.value
  inputs : Replay.registers c.abi ρ m = true
  steps : ∃ n t, Path (Step c.image h) {state := {cpu := m}} n t ∧
    t.state.done = true ∧ t.state.cpu = r.cpu
  abi : SysV.returned m r.cpu = true
  observed : ∃ before last bits, h.slots.read m.core.mem = some before ∧ before.inTrap = false ∧
    h.slots.read r.cpu.core.mem = some last ∧ last.jump = before.jump ∧
    Replay.get c.image h r.cpu = some last.code ∧ Replay.value c.abi r.cpu = some bits ∧
    last.observe bits = some r.answer

theorem invoked (ok : replay c h ρ m reply = some r) : Invocation c h ρ m r := by
  simp only [replay,bind,Option.bind_eq_some_iff,Option.filter_eq_some_iff,Option.guard_eq_some_iff,
    Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq_true_eq] at ok
  obtain ⟨before,⟨entry,⟨pc,input⟩,idle⟩,t,path,last,tls,wire,getter,bits,reg,_,seen,
    rfl,⟨abi,jump⟩,rfl⟩ := ok
  obtain ⟨n,steps,done⟩ := driven path
  exact ⟨pc,input,⟨n,t,steps,done,rfl⟩,abi,⟨before,_,bits,entry,idle,tls,jump.symm,getter,reg,seen⟩⟩

def invoke (bir : BIR.Generic.V31.Bytes) (elf : X64.Bytes) (name : Octets) (h : Host) (ρ : Inputs)
    (m : Machine) (sidecar : Option Hint := none) (reply : Nat → Option Nat := fun _ => none) :
    Option Result := do
  replay (← check bir elf name sidecar) h ρ m reply

theorem corresponds (ok : invoke bir elf name h ρ m sidecar reply = some r) :
    ∃ c, check bir elf name = some c ∧ Correspondence bir elf name c ∧ Invocation c h ρ m r ∧
      ∀ b : World, b.image = c.image → b.start = m → b.arg = ρ → Installed b h c.abi →
      Safe b (-4096) b.start.core.mem → Loaded b → Reflects c ρ r.answer := by
  obtain ⟨c,hit,call⟩ := Option.bind_eq_some_iff.mp ok
  have v := invoked call
  refine ⟨c,no_authority hit,sound hit,v,?_⟩
  rintro b file rfl rfl init safe load
  obtain ⟨n,t,path,done,cpu⟩ := v.steps
  rw [← file] at path
  obtain ⟨_,ret,agree⟩ := ((sound hit).architectural b h file init safe load).paths n t path done
  obtain ⟨_,_,read,reg,obs⟩ := ret.outcome
  obtain ⟨_,_,_,_,_,tls,_,_,bits,seen⟩ := v.observed
  rw [cpu] at read reg
  cases Option.some.inj (read.symm.trans tls)
  cases Option.some.inj (reg.symm.trans bits)
  rw [Option.some.inj (seen.symm.trans obs)]
  exact agree

end Oath.X64.LLVM.Calls
