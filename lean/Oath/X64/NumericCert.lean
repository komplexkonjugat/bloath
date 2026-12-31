import Oath.X64.NumericReplies

namespace Oath.X64.Structural.Numeric
open Oath.BIR.Generic
open Oath.Ground (Eventually must)
set_option backward.match.sparseCases false

def start (p : Plan) (h : Host) (bound : Nat) : Cursor :=
  ⟨⟨h.start,p.exportFn.start (h.args.map .word) .frozen,{},bound⟩,false⟩

def verify (base : Nat) (p : Plan) (t : Binary) (h : Host) (bound fuel : Nat)
    (tape : List Picker) : Option Receipt := do
  let ctx ← prepare base p t h
  check ctx bound (start p h bound) tape fuel

-- Reconstruct the entry, layout, code, decoder partition and initial
-- source state. The caller cannot supply an alternative listing.
def certify (base : Nat) (bir : V31.Bytes) (h : Host) (bound fuel : Nat)
    (tape : List Picker := []) : Option Receipt := do
  let p ← read bir
  verify base p (← emit base p) h bound fuel tape

structure Refines (base : Nat) (p : Plan) (t : Binary) (h : Host) (bound : Nat) (r : Receipt) : Prop where
  encoding : ∃ asm, lower p = some asm ∧ Encoding base asm t
  execution : ∃ ctx, Prepared base p t h ctx ∧
    Replay ctx bound (start p h bound) r.result ∧
    (r.single = true → Safe ctx bound (start p h bound) ∧
      Eventually (must Step) (Post ctx (start p h bound)) h.start)

variable {bound fuel : Nat}

theorem refinement (code : emit base p = some t) (ok : verify base p t h bound fuel tape = some r) :
    Refines base p t h bound r := by
  obtain ⟨_,init,run⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨(emitted code).1,_,prepared init,checked run,fun one => universal (covers run one)⟩

theorem certified (ok : certify base bir h bound fuel tape = some r) :
    ∃ src p t, V31.decode bir = some src ∧ src.target = BIR.Opt.Release.Platform.linux.name ∧
      p.program.code = src.code ∧ p.program.entry = src.entry ∧ read bir = some p ∧
      emit base p = some t ∧ Refines base p t h bound r := by
  obtain ⟨p,program,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,code,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,_,decode,target,_,body,entry,_⟩ := linked program
  exact ⟨m.image,p,t,decode,target,body,entry,program,code,refinement code run⟩

-- This statement also applies when different executions expose
-- different payloads or take different branches after a bitcast.
theorem all_replies (ok : ∀ tape, (certify base bir h bound fuel tape).isSome = true) :
    ∃ src p t ctx, V31.decode bir = some src ∧ p.program.code = src.code ∧
      p.program.entry = src.entry ∧ read bir = some p ∧ emit base p = some t ∧
      Prepared base p t h ctx ∧ Safe ctx bound (start p h bound) ∧
      Eventually (must Step) (Post ctx (start p h bound)) h.start := by
  obtain ⟨_,first⟩ := Option.isSome_iff_exists.mp (ok [])
  obtain ⟨p,program,rest⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨t,code,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ctx,init,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨m,_,decode,_,_,body,entry,_⟩ := linked program
  have all : Covered ctx bound (start p h bound) fuel := by
    intro tape
    simpa only [certify,program,bind,Option.bind,code,verify,init] using ok tape
  exact ⟨m.image,p,t,ctx,decode,body,entry,program,code,prepared init,universal all⟩

theorem returned (exit : Exit ctx i r) :
    ∃ sp pc, ctx.image.start.core.regs.read GP.rsp = some sp ∧
      ctx.image.start.core.mem.load sp 8 = some pc ∧ r.out.core.pc = pc ∧
      r.out.core.regs.read GP.rsp = some (sp+8) ∧
      r.out.mxcsr/64 = ctx.image.start.mxcsr/64 ∧
      ctx.image.start.core.regs.preserved r.out.core.regs = true ∧
      r.out.core.regs.read GP.r10 = some (ctx.image.tls.block.base+ctx.image.tls.code) ∧
      r.out.core.regs.read GP.rdx = some (codeOf r.answer) := by
  obtain ⟨sp,pc,reg,_,addr,eq,rsp,_,csr,saved⟩ := SysV.frame_return exit.abi
  exact ⟨sp,pc,reg,addr,eq,rsp,csr,saved,exit.r10,exit.channel⟩

theorem float_result {word : Nat} (exit : Exit ctx i r) (normal : r.answer = .normal word)
    (sig : ctx.signature.result = some f) :
    SysV.Result.xmm0.read r.out f.width = some word ∧
    ∃ tls, ctx.image.tls.read r.out.core.mem = some tls ∧ tls.inTrap = false ∧ tls.code = 0 := by
  rw [exit.float f sig]
  exact exit.toExit.value normal

end Oath.X64.Structural.Numeric
