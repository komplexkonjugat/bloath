import Oath.X64.Correspondence

/- The observable exit includes the complete stopped BIR configuration,
   the real register file and the memory after RET. Ground.transfer
   handles the main simulation. After a source trap, Ground.block applies
   the same rank to all remaining machine-only returns. -/
namespace Oath.X64.Structural
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

variable {e : Image} {c d : Cursor} {bound : Nat} {m out : Machine} {i : Config} {o : Outcome}

def Image.Post (e : Image) (o : Outcome) (out : Machine) :=
  ∃ i r, Exit e i r ∧ r.out = out ∧ r.answer = o

theorem stopped (rel : e.related bound m i) (stop : m.core.pc = e.stop) :
    ∃ r, Exit e i r ∧ r.out = m := by
  obtain ⟨c,safe,rfl,rfl⟩ := rel
  rcases safe.here.2 with ⟨r,h⟩ | ⟨d,h⟩
  · exact ⟨r,(finished h).2,(finished h).1⟩
  · obtain ⟨_,live,_⟩ := (transition h).1.1
    exact False.elim (live stop)

theorem reflect (rel : e.related bound m i) (run : Path e.Step m n out)
    (stop : out.core.pc = e.stop) :
    ∃ k j r, Path (Source e.program) i k j ∧ Exit e j r ∧ r.out = out := by
  obtain ⟨k,j,path,link,_⟩ := Ground.track (e.link bound) (s := i) rel run
  obtain ⟨r,complete,eq⟩ := stopped link stop
  exact ⟨k,j,r,path,complete,eq⟩

private theorem responds (rel : e.related bound m i) (live : m.core.pc ≠ e.stop) :
    ∃ y, e.Step m y := by
  obtain ⟨c,safe,rfl,_⟩ := rel
  obtain ⟨_,edge⟩ := enabled safe live
  exact (transition edge).1.1

private theorem drain (rel : e.related bound m i) (done : observe i = some o) :
    Eventually (must e.Step) (e.Post o) m := by
  let safe := fun t => e.related bound t i
  have localStep : ∀ t, safe t → e.Post o t ∨
      must e.Step t (fun u => safe u ∧ e.distance bound u < e.distance bound t) := by
    intro t h
    by_cases halt : t.core.pc = e.stop
    · obtain ⟨r,exit,eq⟩ := stopped h halt
      exact .inl ⟨i,r,exit,eq,Option.some.inj (exit.source.symm.trans done)⟩
    refine .inr ⟨responds h halt,?_⟩
    obtain ⟨c,ok,rfl,rfl⟩ := h
    intro u step
    obtain ⟨d,_,next,eq,move⟩ := simulate ok step
    rcases move with ⟨same,drop⟩|bad
    · exact ⟨⟨d,next,eq,same⟩,drop⟩
    · exact False.elim (terminal done bad)
  have progress := (Ground.block safe (e.Post o) (e.distance bound) localStep m rel).1
  clear rel
  induction progress with
  | done _ h => exact .done _ h.2
  | step t p h _ ih => exact .step t p h ih

-- Erase the observation boundary. Every intermediate machine successor,
-- including each call and return, is universally quantified.
private theorem erase (h : Eventually (must e.Step) q m) :
    Eventually (must Machine.Step) q m := by
  induction h with
  | done _ ok => exact .done _ ok
  | step t p step _ ih =>
    obtain ⟨⟨u,live,edge⟩,all⟩ := step
    exact .step t p ⟨⟨u,edge⟩,fun y next => all y ⟨live,next⟩⟩ ih

theorem total (rel : e.related bound m i)
    (source : Eventually (must (Source e.program)) (fun j => observe j = some o) i) :
    Eventually (must Machine.Step) (e.Post o) m := by
  apply erase (e := e)
  refine Ground.transfer (e.link bound) (fun j => observe j = some o) (e.Post o)
    (fun h => terminal h) (fun h => drain h) ?_ rel source
  intro t j h live
  by_cases halt : t.core.pc = e.stop
  · obtain ⟨r,exit,_⟩ := stopped h halt
    exact False.elim (live.elim fun _ edge => terminal exit.source edge)
  · exact .inr (responds h halt)

-- An executable constructor of the invariant, for any finite call.
-- Fuel exhaustion, a missing stack page, an open packet and a failed
-- correspondence check all refuse certification. No fuel enters lower.
def check (e : Image) (bound : Nat) (c : Cursor) : Nat → Option Result
  | 0 => finish e c.frames c.machine c.source
  | n+1 => do
    if c.machine.core.pc = e.stop then finish e c.frames c.machine c.source
    else check e bound (← e.advance bound c) n

private theorem final_safe (le : c.left ≤ bound)
    (h : finish e c.frames c.machine c.source = some r) : e.Safe bound c := by
  apply invariant (inv := fun x => x = c) rfl
  · rintro _ rfl
    exact ⟨le,.inl ⟨r,h⟩⟩
  · rintro _ _ rfl edge
    obtain ⟨_,live,_⟩ := (transition edge).1.1
    obtain ⟨eq,exit⟩ := finished h
    exact False.elim (live (by rw [← eq]; exact exit.pc))

private theorem earlier (le : c.left ≤ bound) (edge : e.Edge bound c d) (safe : e.Safe bound d) :
    e.Safe bound c := by
  intro _ _ path
  rcases Ground.first path with ⟨_,rfl⟩ | ⟨_,_,other,rest⟩
  · exact ⟨le,.inr ⟨_,edge⟩⟩
  · cases Option.some.inj (edge.symm.trans other)
    exact safe _ _ rest

structure Verified (e : Image) (bound : Nat) (c : Cursor) (r : Result) : Prop where
  safe : e.Safe bound c
  terminates : Eventually (must (Source e.program)) (fun j => observe j = some r.answer) c.source
  paths : ∃ n k j, Path e.Step c.machine n r.out ∧ Path (Source e.program) c.source k j ∧
    Exit e j r

private theorem last (le : c.left ≤ bound) (h : finish e c.frames c.machine c.source = some r) :
    Verified e bound c r := by
  obtain ⟨eq,exit⟩ := finished h
  exact ⟨final_safe le h,.done _ exit.source,0,0,c.source,
    by rw [eq]; exact .nil,.nil,exit⟩

theorem checked (le : c.left ≤ bound) (ok : check e bound c fuel = some r) :
    Verified e bound c r := by
  induction fuel generalizing c with
  | zero => exact last le ok
  | succ n ih =>
    rw [check] at ok
    split at ok
    · exact last le ok
    · obtain ⟨d,edge,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨step,_,_,cases⟩ := transition edge
      have small : d.left ≤ bound := by
        rcases cases with ⟨_,_,lt⟩ | ⟨_,_,_,_,eq,_⟩
        · exact Nat.le_trans (Nat.le_of_lt lt) le
        · exact Nat.le_of_eq eq
      obtain ⟨safe,ends,_,_,j,path,run,exit⟩ := ih small tail
      obtain ⟨u,next⟩ := step.1
      have move : e.Step c.machine d.machine := step.2 u next ▸ next
      have machine := Ground.join (.more .nil move) path
      refine ⟨earlier le edge safe,?_,?_⟩
      all_goals
        rcases cases with ⟨_,eq,_⟩ | ⟨_,_,_,src,_⟩
      · rw [← eq]; exact ends
      · exact .step _ _ src (fun y same => by rw [same]; exact ends)
      · exact ⟨_,_,j,machine,by rw [← eq]; exact run,exit⟩
      · obtain ⟨v,hv⟩ := src.1
        have first : Source e.program c.source d.source := src.2 v hv ▸ hv
        exact ⟨_,_,j,machine,Ground.join (.more .nil first) run,exit⟩

-- Check execution against a layout. To bind the layout as well, use
-- refinement with the emitter equation, or certify on linked bytes.
def verify (base : Nat) (p : Program) (text : Text) (host : Host)
    (bound fuel : Nat) : Option Result := do
  let (e,i) ← prepare base p text host
  check e bound ⟨host.start,i,{},bound⟩ fuel

/-- Refinement of an admitted invocation. The host chooses the arguments
    and mapping; the code is a function only of the linked program and base. -/
structure Refines (base : Nat) (p : Program) (text : Text) (h : Host)
    (bound : Nat) (r : Result) : Prop where
  bytes : Stream.Partition base text.listing.bytes text.lines
  mapped : h.start.core.mem.Executable base text.listing.bytes
  entry : ∃ e f, e.program = p ∧ e.code = text ∧ e.start = h.start ∧ e.tls = h.tls ∧
    p.find p.entry = some f ∧ arguments f h.start h.args = true ∧
    e.related bound h.start (initial f h.args) ∧
    Eventually (must Machine.Step) (e.Post r.answer) h.start ∧
    ∃ n k j, Path e.Step h.start n r.out ∧ Path (Source p) (initial f h.args) k j ∧ Exit e j r

theorem refinement (code : emit base p = some text) (ok : verify base p text h bound fuel = some r) :
    Refines base p text h bound r := by
  obtain ⟨⟨e,i⟩,init,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨program,_,image,start,tls,mapped,_,_,f,_,find,rfl,args,_⟩ := prepared init
  have cert := checked (e := e) (c := ⟨h.start,initial f h.args,{},bound⟩)
    (Nat.le_refl bound) run
  have rel : e.related bound h.start (initial f h.args) := ⟨_,cert.safe,rfl,rfl⟩
  refine ⟨(emitted code).2.2.1,mapped,e,f,program,image,start,tls,find,args,rel,
    total rel cert.terminates,?_⟩
  rw [← program]
  exact cert.paths

-- Reconstruct the program, labels and bytes from the linked image.
-- prepare compares the complete executable mapping, even on cold paths.
def certify (base : Nat) (bytes : BIR.Generic.V31.Bytes) (h : Host)
    (bound fuel : Nat) : Option Result := do
  let p ← Program.read bytes
  verify base p (← emit base p) h bound fuel

theorem certified (ok : certify base bytes h bound fuel = some r) :
    ∃ src p t, BIR.Generic.V31.decode bytes = some src ∧
      src.target = BIR.Opt.Release.Platform.linux.name ∧
      p.entry = src.entry ∧ p.code = src.code ∧ emit base p = some t ∧
      Refines base p t h bound r := by
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,code,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨src,decode,target,entry,body⟩ := linked read
  exact ⟨src,p,t,decode,target,entry,body,code,refinement code run⟩

end Oath.X64.Structural
