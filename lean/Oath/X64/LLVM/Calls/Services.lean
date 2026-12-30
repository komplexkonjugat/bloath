import Oath.X64.LLVM.Calls.Frames

/- A trap may reach the dispatcher with any number of outstanding frames.
   The dynamic RSP is used for the CALL and return-slot checks. Only the
   saved RSP is relevant to the nonlocal transfer itself. -/
namespace Oath.X64.LLVM.Calls
open Arch
open Loops (Within Clear)
open Oath.X64.LLVM.Target (File Image)
open Replay (Host)
set_option backward.match.sparseCases false

def recover (e : Image) (f : File) (site : Nat) : Option File := do
  guard (!e.service site "__tls_get_addr" true && (e.blame site).isNone)
  let .image a := f.gp 7 | none
  e.record a
  let tag ← e.trap site
  let j ← f.jump
  guard (f.sp ≤ j.sp)
  Target.recover {f with sp := j.sp} tag

variable {b : World} {h : Host} {f : File} {s : Replay.State} {q : Bank} {next : State}

theorem unwind_ok {site : Nat} (host : BoundHost b h) (r : Rel b s.saved s.serial f {s.cpu with core := next})
    (mem : next.mem = s.cpu.core.mem) (live : s.done = false)
    (arg : Holds b x (f.gp 7)) (pc : s.cpu.core.pc = site)
    (ok : recover b.image f site = some u) :
    Replies b s.serial u (Replay.respond b.image h (.call site) s next (ptr b.sp f.sp) x) := by
  simp only [recover,guard,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i a ha
  rw [ha] at arg
  obtain ⟨_,record,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tag,tagged,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨j,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,get⟩ := Option.bind_eq_some_iff.mp rest
  have bytes : Memory b f.cells s.cpu.core.mem := mem ▸ (show Memory b f.cells next.mem from r.mem)
  delta Replay.respond
  simp only [guard,ite_eq_left pc,bind,pure,Option.bind,valid.1,valid.2,
    Option.isSome_none,Bool.false_eq_true,ite_false,show x = a from arg,record,tagged]
  exact Arch.recover (f := {f with sp := j.sp}) host r.layout bytes r.mx r.jump r.serial live get

def nested (e : Image) (f : File) (edge : Edge) (os : List Operand) : Option File := do
  let .call site := edge | none
  guard (Target.direct f.pc os = some site ∧ f.aligned = true ∧
    Within (-4096) (f.sp-8) 8 ∧ Clear f.cells (f.sp-8) 8 ∧
    (f.jump.all fun j => f.sp ≤ j.buffer) = true ∧ Loops.fills e edge = false)
  recover e f site

def request (e : Image) (q : Bank) (p : Int) (edge : Edge) (os : List Operand) : Option File := do
  if unwinds e edge then nested e q.file edge os
  else return (← Loops.request e (context q) (localFrame q p) edge os).file

def ServiceOK (b : World) (h : Host) (s : Replay.State) (l : Line) (os : List Operand) (u : File) :=
  ∃ z, s.cpu.core.dispatch .call os = .ok z ∧ ∃ t,
    Loops.service b.image h l {s with cpu := {s.cpu with core := z}} = some t ∧
    t.done = false ∧ Rel b t.saved t.serial u t.cpu ∧ Loops.Safe b (-4096) t.cpu.core.mem

theorem nested_ok (host : BoundHost b h) (live : s.done = false)
    (rel : Rel b s.saved s.serial f s.cpu) (safe : Loops.Safe b (-4096) s.cpu.core.mem)
    (l : Line) (pc : f.pc = l.pc+l.inst.length) (small : f.pc < 2^64)
    (ok : nested b.image f l.edge os = some u) : ServiceOK b h s l os u := by
  unfold nested at ok
  split at ok <;> try contradiction
  rename_i site he
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨hit,align,span,clear,_,notFill⟩ := valid
  obtain ⟨x,w,rfl,rfl⟩ := relative hit
  obtain ⟨_,_,get⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pre,adj⟩ := safe.geo.call _ span (of_decide_eq_true align)
  have target : s.cpu.core.target (.rel x w) = .ok (Word.wrap 64 (f.pc + Word.signed w x)) := by
    unfold State.target; rw [rel.pc]; rfl
  obtain ⟨z,next,op,atSite,ret,mem,kept,r⟩ := Loops.callFrame safe rel small span clear adj target
  obtain ⟨arg,read,den,_⟩ := r.reg GP.rdi
  have good : SysV.beforeCall (ptr b.sp f.sp) = true ∧ next.pc = l.pc+l.inst.length :=
    ⟨pre,r.pc.trans pc⟩
  have sp : next.regs.read GP.rsp = some (ptr b.sp f.sp) := r.sp
  change next.regs.read GP.rdi = some arg at read
  let t := {s with cpu := {s.cpu with core := z}}
  obtain ⟨out,done,_,alive,post⟩ := unwind_ok (s := t) host r mem live den atSite get
  refine ⟨z,op,out,?_,alive,post,Loops.replySafe host kept done⟩
  simp only [Loops.service,ret,Except.toOption,bind,Option.bind,sp,guard,ite_eq_left good,pure,
    read,Loops.respond,notFill,Bool.false_eq_true,ite_false]
  rw [he]
  exact done

theorem request_ok (host : BoundHost b h) (live : s.done = false) (serial : s.serial = 0)
    (v : Valid b s.saved q s.cpu) (l : Line)
    (pc : q.file.pc = l.pc+l.inst.length) (small : q.file.pc < 2^64)
    (ok : request b.image q p l.edge os = some u) : ServiceOK b h s l os u := by
  unfold request at ok
  split at ok
  · exact nested_ok host live (serial.symm ▸ v.rel) v.safe l pc small ok
  obtain ⟨a,req,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have entry : Loops.HoldsAt b (context q) s.saved s.serial .empty (localFrame q p) s.cpu := by
    rw [serial]; exact v.localFrame _
  obtain ⟨z,run,t,reply,alive,post⟩ := Loops.request_ok host live entry l pc small req
  exact ⟨z,run,t,reply,alive,post.rel,post.safe⟩

end Oath.X64.LLVM.Calls
