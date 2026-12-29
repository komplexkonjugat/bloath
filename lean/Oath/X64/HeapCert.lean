import Oath.X64.HeapFlow

namespace Oath.X64.Structural.Heap
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

def check (ctx : Context) (bound : Nat) (c : Cursor) : Nat → Option Result
  | 0 => finish ctx c
  | n+1 => do
    if c.cpu.machine.core.pc = ctx.image.stop then finish ctx c
    else check ctx bound (← advance ctx bound c) n

def clean (m : Machine) : Cpu := {machine := m}

structure Verified (ctx : Context) (provider : Provider) (bound : Nat) (c : Cursor) (r : Result) : Prop where
  safe : Safe ctx bound c
  source : Eventually (must (Source ctx.image.program)) (fun j => observe j = some r.answer) c.source
  target : Eventually (must (ctx.Step provider)) (· = clean r.out) c.cpu
  paths : ∃ n k j, Path (ctx.Step provider) c.cpu n (clean r.out) ∧
    Path (Source ctx.image.program) c.source k j ∧ Exit ctx.image j r

variable {ctx : Context} {provider : Provider} {c d : Cursor} {bound : Nat}

private theorem last (le : c.left ≤ bound) (h : finish ctx c = some r) :
    Verified ctx provider bound c r := by
  obtain ⟨empty,normal,eq,exit⟩ := finished h
  have done : c.cpu = clean r.out := by
    rw [eq,clean,← empty,← normal]
  refine ⟨?_,.done _ exit.source,.done _ done,0,0,c.source,by rw [done]; exact .nil,.nil,exit⟩
  apply invariant (inv := fun x => x = c) rfl
  · rintro _ rfl; exact ⟨le,.inl ⟨r,h⟩⟩
  · rintro _ _ rfl edge
    exact False.elim ((transition edge).running (eq ▸ exit.pc))

private theorem earlier (le : c.left ≤ bound) (edge : Edge ctx bound c d) (safe : Safe ctx bound d) :
    Safe ctx bound c := by
  intro _ _ path
  rcases Ground.first path with ⟨_,rfl⟩ | ⟨_,_,other,rest⟩
  · exact ⟨le,.inr ⟨_,edge⟩⟩
  · cases Option.some.inj (edge.symm.trans other)
    exact safe _ _ rest

theorem checked (runtime : Contract ctx.rt provider) (le : c.left ≤ bound)
    (ok : check ctx bound c fuel = some r) : Verified ctx provider bound c r := by
  induction fuel generalizing c with
  | zero => exact last le ok
  | succ n ih =>
    rw [check] at ok
    split at ok
    · exact last le ok
    · obtain ⟨d,edge,tail⟩ := Option.bind_eq_some_iff.mp ok
      have t := transition edge
      have move := step runtime t.running t.move
      have small : d.left ≤ bound := by
        rcases t.sync with ⟨_,_,lt⟩ | ⟨_,_,_,_,eq⟩
        · exact Nat.le_trans (Nat.le_of_lt lt) le
        · exact Nat.le_of_eq eq
      obtain ⟨safe,ends,target,_,_,j,path,run,exit⟩ := ih small tail
      obtain ⟨u,next⟩ := move.1
      have cpu : ctx.Step provider c.cpu d.cpu := move.2 u next ▸ next
      have machine := Ground.join (.more .nil cpu) path
      refine ⟨earlier le edge safe,?_,.step _ _ move (fun _ eq => eq.symm ▸ target),?_⟩
      all_goals rcases t.sync with ⟨_,eq,_⟩ | ⟨_,_,_,src,_⟩
      · rw [← eq]; exact ends
      · exact .step _ _ (tick (Storage.dispatch_ok src).1) (fun y same => by rw [same]; exact ends)
      · exact ⟨_,_,j,machine,by rw [← eq]; exact run,exit⟩
      · obtain ⟨⟨v,hv⟩,all⟩ := tick (Storage.dispatch_ok src).1
        have first : Source ctx.image.program c.source d.source := all v hv ▸ hv
        exact ⟨_,_,j,machine,Ground.join (.more .nil first) run,exit⟩

def start (p : Plan) (h : Host) (bound : Nat) : Cursor :=
  ⟨clean h.start,p.exportFn.start h.args .frozen,{},bound⟩

def verify (base : Nat) (p : Plan) (t : Text) (h : Host) (bound fuel : Nat) : Option Result := do
  let ctx ← prepare base p t h
  let r ← check ctx bound (start p h bound) fuel
  guard (Storage.immutable r.out.core.mem h.args && readOnly r.out.core.mem h.imports.pool p.pool.bytes)
  return r

-- Each provider is accountable for its own installation. The finite
-- checker computes with the consumer's address policy; its conclusion
-- for a real service is conditional on the explicit boundary contract.
structure Refines (base : Nat) (p : Plan) (t : Text) (h : Host) (bound : Nat) (r : Result) : Prop where
  bytes : Encoding h.imports base p t
  mapped : h.start.core.mem.Executable base t.listing.bytes
  valid : p.exportFn.valid .linux h.args = true
  arguments : Storage.inputs h.start 0 p.exportFn.params h.args = true
  views : Storage.immutable h.start.core.mem h.args = true ∧ Storage.immutable r.out.core.mem h.args = true
  constants : readOnly h.start.core.mem h.imports.pool p.pool.bytes = true ∧
    readOnly r.out.core.mem h.imports.pool p.pool.bytes = true
  execution : ∃ ctx, ctx.image.program = p.program ∧ ctx.image.code = t ∧ ctx.image.start = h.start ∧
    ctx.image.tls = h.tls ∧ ctx.image.base = base ∧ ctx.plan = p ∧ ctx.host = h ∧
    h.start.core.regs.read GP.rsp = some ctx.sp ∧ domain h base p t ctx.sp ctx.image.stop = true ∧
    ctx.rt = runtime h p base t.listing.bytes.length ctx.sp ∧
    ∀ provider, Contract ctx.rt provider → Verified ctx provider bound (start p h bound) r

theorem refinement (code : emit h.imports base p = some t) (ok : verify base p t h bound fuel = some r) :
    Refines base p t h bound r := by
  obtain ⟨ctx,prep,h₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,run,h₁⟩ := Option.bind_eq_some_iff.mp h₁
  simp only [guard] at h₁
  split at h₁
  · next valid =>
    cases h₁
    obtain ⟨views,pool⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨setup,plan,host,sp,dom,ro,rt⟩ := prepared prep
    obtain ⟨program,image,init,tls,addr,_,mapped,args,input,before,_⟩ := Storage.prepared setup
    exact ⟨emitted code,mapped,args,input,⟨before,views⟩,⟨ro,pool⟩,ctx,program,image,init,tls,addr,
      plan,host,sp,dom,rt,fun _ contract => checked (c := start p h bound) contract (Nat.le_refl _) run⟩
  · contradiction

def certify (base : Nat) (bir : BIR.Generic.V31.Bytes) (h : Host) (bound fuel : Nat) : Option Result := do
  let p ← read bir
  verify base p (← emit h.imports base p) h bound fuel

theorem certified (ok : certify base bir h bound fuel = some r) :
    ∃ src p t, BIR.Generic.V31.decode bir = some src ∧
      src.target = BIR.Opt.Release.Platform.linux.name ∧ p.program.code = src.code ∧
      p.program.entry = src.entry ∧ read bir = some p ∧ emit h.imports base p = some t ∧
      Refines base p t h bound r := by
  obtain ⟨p,program,h₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,code,run⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨m,_,decode,target,_,body,entry,_⟩ := linked program
  exact ⟨m.image,p,t,decode,target,body,entry,program,code,refinement code run⟩

end Oath.X64.Structural.Heap
