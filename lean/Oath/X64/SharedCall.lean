import Oath.X64.SharedRun

/- The same tail entry serves both guarded and trap-free exports.
   Exclusion is a property of a frozen source execution; it never
   removes an argument from the wrapper's domain. A trap-free proof
   for the inside of a domain cannot discharge its outside cases. -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Opt.Release (Domain)
open Oath.BIR.Generic (Visits Policy)
set_option backward.match.sparseCases false
variable {p : Plan} {t : Numeric.Binary} {a : Call} {start : Machine} {r : Result}

def Guarded (p : Plan) (dom : Domain) : Prop :=
  dom.arch = .linux ∧ dom.denies [p.entry] p.program.code p.allow

def TrapFree (p : Plan) (dom : Domain) : Prop :=
  ∀ args, p.entry.valid dom.arch args = true → dom.inside p.entry args = true →
    ∀ s w k o detail, ¬ Visits (Policy.moves (some p.allow) p.program.code)
      (p.entry.start args .frozen) (.stop s (.trap k o detail),w)

theorem denial (obs : Observation p t a start r) (dom : Domain)
    (guarded : Guarded p dom) (valid : p.entry.valid .linux a.args = true)
    (outside : dom.inside p.entry a.args = false) :
    r.answer = .trap 4 ∧ r.out.core.regs.read GP.rax = some 0 ∧
      r.out.core.regs.read GP.rdx = some 5 ∧
      (∀ f, p.floating = some f → SysV.Result.xmm0.read r.out f.width = some 0) ∧
      ∃ tls, a.thread.slots.read r.out.core.mem = some tls ∧ tls.inTrap = false ∧
        tls.code = 5 ∧ tls.observe 0 ≠ some (.normal 0) := by
  obtain ⟨o,reject⟩ := guarded.2 p.entry (.head _) a.args (by rw [guarded.1]; exact valid) outside
  obtain ⟨e,⟨c,w⟩,_,_,_,slotsEq,src,exit⟩ := obs.observed
  have seen := exit.source
  have caught : r.answer = .trap 4 := by
    cases c with
    | run => contradiction
    | stop s v =>
      have eq := (reject .frozen).exits s w v src
      rw [eq] at seen
      exact (Option.some.inj seen).symm
  obtain ⟨zero,tls⟩ := exit.trap caught
  have channel := exit.channel
  rw [caught] at channel
  rw [slotsEq] at tls
  exact ⟨caught,zero,channel,fun f sig => (obs.vector f sig).trans zero,tls⟩

theorem trap_free (obs : Observation p t a start r) (dom : Domain)
    (safe : TrapFree p dom) (valid : p.entry.valid dom.arch a.args = true)
    (inside : dom.inside p.entry a.args = true) :
    ∃ word tls, r.answer = .normal word ∧ r.out.core.regs.read GP.rax = some word ∧
      r.out.core.regs.read GP.rdx = some 0 ∧
      (∀ f, p.floating = some f → SysV.Result.xmm0.read r.out f.width = some word) ∧
      a.thread.slots.read r.out.core.mem = some tls ∧ tls.inTrap = false ∧ tls.code = 0 := by
  obtain ⟨e,⟨c,w⟩,_,_,_,slotsEq,src,exit⟩ := obs.observed
  cases eq : r.answer with
  | normal word =>
    obtain ⟨value,tls,read,idle,code⟩ := exit.value eq
    have channel := exit.channel
    rw [eq] at channel
    rw [slotsEq] at read
    exact ⟨word,tls,rfl,value,channel,fun f sig => (obs.vector f sig).trans value,read,idle,code⟩
  | trap k =>
    have seen := exit.source
    rw [eq] at seen
    cases c with
    | run => contradiction
    | stop s v =>
      cases v with
      | trap => exact False.elim (safe _ valid inside _ _ _ _ _ src)
      | returned x => cases x <;> cases seen
      | _ => contradiction

-- Check the public ABI against the original caller, before the TLS
-- resolver ran. In particular a saved outer jump pointer must survive.
def invoke (p : Plan) (t : Numeric.Binary) (a : Call) : Option Result := do
  guard (p.entry.valid .linux a.args && p.inputs a)
  let start ← boot a.thread a.caller
  let r ← runBody p t a start
  let before ← a.thread.slots.read a.caller.core.mem
  let after ← a.thread.slots.read r.out.core.mem
  guard (SysV.returned a.caller r.out && decide (before.jump = after.jump))
  return r

structure Invocation (p : Plan) (t : Numeric.Binary) (a : Call) (r : Result) : Prop where
  valid : p.entry.valid .linux a.args = true
  inputs : p.inputs a = true
  path : ∃ start, Entered a.thread a.caller start ∧ Ran p t a start r ∧ Observation p t a start r
  returned : SysV.returned a.caller r.out = true
  jump : ∃ before after, a.thread.slots.read a.caller.core.mem = some before ∧
    a.thread.slots.read r.out.core.mem = some after ∧ before.jump = after.jump

theorem invoked (ok : invoke p t a = some r) : Invocation p t a r := by
  simp only [invoke,guard] at ok
  split at ok <;> try contradiction
  next args =>
    obtain ⟨valid,input⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨start,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,run,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,before,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,after,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    next good =>
      cases ok
      obtain ⟨ret,outer⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨valid,input,⟨start,entered entry,ran run,body input (ran run)⟩,
        ret,_,_,before,after,of_decide_eq_true outer⟩

theorem abi (h : Invocation p t a r) :
    (∀ i ∈ Regs.saved, ∃ v, a.caller.core.regs.value i = some v ∧ r.out.core.regs.value i = some v) ∧
    r.out.mxcsr/64 = a.caller.mxcsr/64 ∧ r.out.core.regs.read GP.rdx = some (codeOf r.answer) ∧
    ∃ tls word, a.thread.slots.read r.out.core.mem = some tls ∧
      r.out.core.regs.read GP.rax = some word ∧ tls.observe word = some r.answer ∧
      (∀ f, p.floating = some f → SysV.Result.xmm0.read r.out f.width = some word) := by
  obtain ⟨_,_,_,obs⟩ := h.path
  obtain ⟨_,_,_,_,_,_,_,_,ctrl,_⟩ := SysV.frame_return h.returned
  obtain ⟨_,_,_,_,_,slot,_,exit⟩ := obs.observed
  obtain ⟨_,_,_,_,_,_,report⟩ := exit.frame
  obtain ⟨_,tls,word,_,read,_,_,reg,seen⟩ := Wrapper.report_sound report
  change r.out.core.regs.read GP.rax = some word at reg
  exact ⟨fun _ saved => SysV.callee_saved h.returned saved,ctrl,exit.channel,tls,word,
    by rw [← slot]; exact read,reg,seen,fun f sig => (obs.vector f sig).trans reg⟩

theorem guarded (h : Invocation p t a r) (dom : Domain) (g : Guarded p dom)
    (safe : TrapFree p dom) :
    dom.starts [p.entry] (p.entry.start a.args .frozen) ∧
    ((dom.inside p.entry a.args = true ∧ ∃ x, r.answer = .normal x) ∨
      (dom.inside p.entry a.args = false ∧ r.answer = .trap 4)) := by
  have valid : p.entry.valid dom.arch a.args = true := by rw [g.1]; exact h.valid
  obtain ⟨_,_,_,obs⟩ := h.path
  refine ⟨⟨_,.head _,_,valid,.frozen,rfl⟩,?_⟩
  cases eq : dom.inside p.entry a.args with
  | false => exact .inr ⟨rfl,(denial obs dom g h.valid eq).1⟩
  | true =>
    obtain ⟨v,_,hit,_⟩ := trap_free obs dom safe valid eq
    exact .inl ⟨rfl,v,hit⟩

end Oath.X64.Structural.DSO
