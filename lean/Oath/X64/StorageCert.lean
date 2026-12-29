import Oath.X64.StorageFlow

namespace Oath.X64.Structural.Storage
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

-- Only the invocation checker has fuel. The bound measures instructions
-- between cuts, so it also covers counted loops in a single BIR row.
def check (ctx : Context) (bound : Nat) (c : Cursor) : Nat → Option Result
  | 0 => finish ctx.image c.frames c.machine c.source
  | fuel+1 => do
    if c.machine.core.pc = ctx.image.stop then finish ctx.image c.frames c.machine c.source
    else check ctx bound (← advance ctx bound c) fuel

structure Verified (ctx : Context) (bound : Nat) (c : Cursor) (r : Result) : Prop where
  safe : Safe ctx bound c
  source : Eventually (must (Source ctx.image.program)) (fun j => observe j = some r.answer) c.source
  target : Eventually (must Machine.Step) (· = r.out) c.machine
  paths : ∃ n k j, Path ctx.image.Step c.machine n r.out ∧
    Path (Source ctx.image.program) c.source k j ∧ Exit ctx.image j r

variable {ctx : Context} {c d : Cursor} {bound : Nat}

private theorem last (le : c.left ≤ bound)
    (h : finish ctx.image c.frames c.machine c.source = some r) : Verified ctx bound c r := by
  obtain ⟨eq,exit⟩ := finished h
  refine ⟨?_,.done _ exit.source,.done _ eq.symm,0,0,c.source,by rw [eq]; exact .nil,.nil,exit⟩
  apply invariant (inv := fun x => x = c) rfl
  · rintro _ rfl; exact ⟨le,.inl ⟨r,h⟩⟩
  · rintro _ _ rfl edge
    obtain ⟨_,live,_⟩ := (transition edge).1.1
    exact False.elim (live (eq ▸ exit.pc))

private theorem earlier (le : c.left ≤ bound) (edge : Edge ctx bound c d) (safe : Safe ctx bound d) :
    Safe ctx bound c := by
  intro _ _ path
  rcases Ground.first path with ⟨_,rfl⟩ | ⟨_,_,other,rest⟩
  · exact ⟨le,.inr ⟨_,edge⟩⟩
  · cases Option.some.inj (edge.symm.trans other)
    exact safe _ _ rest

theorem checked (le : c.left ≤ bound) (ok : check ctx bound c fuel = some r) :
    Verified ctx bound c r := by
  induction fuel generalizing c with
  | zero => exact last le ok
  | succ n ih =>
    rw [check] at ok
    split at ok
    · exact last le ok
    · obtain ⟨d,edge,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨step,move,_,_,cases⟩ := transition edge
      have small : d.left ≤ bound := by
        rcases cases with ⟨_,_,lt⟩ | ⟨_,_,_,_,eq⟩
        · exact Nat.le_trans (Nat.le_of_lt lt) le
        · exact Nat.le_of_eq eq
      obtain ⟨safe,ends,target,_,_,j,path,run,exit⟩ := ih small tail
      obtain ⟨u,next⟩ := step.1
      have targetStep : ctx.image.Step c.machine d.machine := step.2 u next ▸ next
      have machine := Ground.join (.more .nil targetStep) path
      refine ⟨earlier le edge safe,?_,.step _ _ (instruction move) (fun _ eq => eq.symm ▸ target),?_⟩
      all_goals rcases cases with ⟨_,eq,_⟩ | ⟨_,_,_,src,_⟩
      · rw [← eq]; exact ends
      · exact .step _ _ (tick (dispatch_ok src).1) (fun y same => by rw [same]; exact ends)
      · exact ⟨_,_,j,machine,by rw [← eq]; exact run,exit⟩
      · obtain ⟨⟨v,hv⟩,all⟩ := tick (dispatch_ok src).1
        have first : Source ctx.image.program c.source d.source := all v hv ▸ hv
        exact ⟨_,_,j,machine,Ground.join (.more .nil first) run,exit⟩

def start (p : Plan) (h : Host) (bound : Nat) : Cursor :=
  ⟨h.start,p.exportFn.start h.args .frozen,{},bound⟩

def verify (base : Nat) (p : Plan) (t : Text) (h : Host) (bound fuel : Nat) : Option Result := do
  let e ← prepare base p t h
  let r ← check ⟨p,e,h.args⟩ bound (start p h bound) fuel
  guard (immutable r.out.core.mem h.args)
  return r

structure Refines (base : Nat) (p : Plan) (t : Text) (h : Host) (bound : Nat) (r : Result) : Prop where
  bytes : Stream.Partition base t.listing.bytes t.lines
  mapped : h.start.core.mem.Executable base t.listing.bytes
  valid : p.exportFn.valid .linux h.args = true
  arguments : inputs h.start 0 p.exportFn.params h.args = true
  before : immutable h.start.core.mem h.args = true
  after : immutable r.out.core.mem h.args = true
  execution : ∃ e a, e.program = p.program ∧ e.code = t ∧ e.start = h.start ∧ e.tls = h.tls ∧
    e.base = base ∧ openFrame e h.start p.program.entry = some a ∧ isolated e h.args a = true ∧
    Verified ⟨p,e,h.args⟩ bound (start p h bound) r

theorem refinement (code : emit base p = some t) (ok : verify base p t h bound fuel = some r) :
    Refines base p t h bound r := by
  obtain ⟨e,prep,h₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,run,h₁⟩ := Option.bind_eq_some_iff.mp h₁
  simp only [guard] at h₁
  split at h₁
  · next views =>
    cases h₁
    obtain ⟨program,image,init,tls,addr,_,mapped,valid,input,before,a,op,iso⟩ := prepared prep
    exact ⟨(emitted code).2.2.1,mapped,valid,input,before,views,e,a,program,image,init,tls,addr,
      op,iso,checked (c := start p h bound) (Nat.le_refl bound) run⟩
  · contradiction

-- Neither a table nor a listing can be supplied by an evidence producer.
-- Compare the complete mapping, including unreachable code, in prepare.
def certify (base : Nat) (bir : BIR.Generic.V31.Bytes) (h : Host) (bound fuel : Nat) :
    Option Result := do
  let p ← read bir
  verify base p (← emit base p) h bound fuel

theorem certified (ok : certify base bir h bound fuel = some r) :
    ∃ src p t, BIR.Generic.V31.decode bir = some src ∧
      src.target = BIR.Opt.Release.Platform.linux.name ∧ p.program.code = src.code ∧
      p.program.entry = src.entry ∧ read bir = some p ∧ emit base p = some t ∧
      Refines base p t h bound r := by
  obtain ⟨p,program,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,code,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,_,decode,target,_,body,entry,_⟩ := linked program
  exact ⟨m.image,p,t,decode,target,body,entry,program,code,refinement code run⟩

end Oath.X64.Structural.Storage
