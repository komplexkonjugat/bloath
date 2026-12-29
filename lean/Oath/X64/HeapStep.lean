import Oath.X64.HeapLive

/- The target does not consult the source, countdown, activation log
   or checker. At each imported PC it takes a provider step; everywhere
   else it takes one ordinary machine step, including CALL and RET. -/
namespace Oath.X64.Structural.Heap
open Oath.BIR.Generic (Config Site)
open Oath.Ground (must Path)
set_option backward.match.sparseCases false

def Context.service (ctx : Context) (x : Cpu) := ctx.host.imports.service x.machine.core.pc

def Context.Step (ctx : Context) (provider : Provider) (x y : Cpu) :=
  x.machine.core.pc ≠ ctx.image.stop ∧
    match ctx.service x with
    | some k => provider k x y
    | none => Machine.Step x.machine y.machine ∧ y.blocks = x.blocks ∧ y.failed = x.failed

def Context.next (ctx : Context) (x : Cpu) : Option Cpu := do
  match ctx.service x with
  | some k => invoke ctx.rt k x
  | none => return {x with machine := ← exactStep x.machine}

variable {ctx : Context} {provider : Provider} {x y : Cpu} {c d : Cursor} {bound : Nat}

theorem step (runtime : Contract ctx.rt provider) (running : x.machine.core.pc ≠ ctx.image.stop)
    (ok : ctx.next x = some y) : must (ctx.Step provider) x (· = y) := by
  unfold Context.next at ok
  simp only [must,Context.Step]
  split at ok
  · next k _ =>
    obtain ⟨⟨z,edge⟩,all⟩ := runtime k _ _ ok
    exact ⟨⟨z,running,edge⟩,fun z hit => all z hit.2⟩
  · next _ =>
    obtain ⟨m,move,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨⟨z,edge⟩,all⟩ := instruction move
    refine ⟨⟨⟨z,x.blocks,x.failed⟩,running,edge,rfl,rfl⟩,?_⟩
    rintro ⟨out,bs,failed⟩ ⟨_,h,rfl,rfl⟩
    cases all out h
    rfl

def imported (ctx : Context) (xs : Frames) (x y : Cpu) (ins : Inst) : Option Frames := do
  let a::_ := xs.stack | none
  let resume := x.machine.core.pc+ins.length
  guard (ins.calls && a.intact ctx.image.program x.machine && SysV.beforeCall a.alloc.bottom &&
    decide (y.machine.core.regs.read GP.rsp = some (a.alloc.bottom-8) ∧
      y.machine.core.mem.load (a.alloc.bottom-8) 8 = some resume) &&
    ctx.image.code.lines.any (fun l => l.pc == resume))
  return xs

def track (ctx : Context) (xs : Frames) (x y : Cpu) : Option Frames := do
  if (ctx.service x).isSome then
    let a::_ := xs.stack | none
    guard (a.intact ctx.image.program y.machine)
    return xs
  let ins ← ctx.image.current x.machine
  if (ctx.service y).isSome then imported ctx xs x y ins
  else frames ctx.image xs x.machine y.machine

def Corresponds (ctx : Context) (x y : Cpu) :=
  (∃ l ∈ ctx.image.code.lines, l.pc = x.machine.core.pc ∧
      x.machine.core.mem.fetch x.machine.core.pc = some l.inst ∧
      exactStep x.machine = some y.machine ∧ Machine.Step x.machine y.machine ∧
      y.blocks = x.blocks ∧ y.failed = x.failed) ∨
  ∃ k, ctx.service x = some k ∧ invoke ctx.rt k x = some y ∧
    SysV.returned x.machine y.machine = true ∧ y.machine.core.regs.read GP.r10 = some ctx.rt.tls

theorem correspondence (ok : ctx.next x = some y) (stack : track ctx xs x y = some ys) :
    Corresponds ctx x y := by
  unfold Context.next at ok
  split at ok
  · next k pc =>
    have called := invoked ok
    exact .inr ⟨k,pc,ok,called.1,called.2.2.1⟩
  · next pc =>
    simp only [track,pc,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at stack
    obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp stack
    obtain ⟨fetch,l,mem,addr,rfl⟩ := current_line read
    obtain ⟨_,move,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨⟨z,edge⟩,all⟩ := instruction move
    exact .inl ⟨l,mem,addr,fetch,move,all z edge ▸ edge,rfl,rfl⟩

-- A zero descriptor may mean an empty live buffer or an uninitialized
-- home. Consult ownership before even a no-op DropSlot is accepted.
def droppable (p : Program) (i : Config) (k : Site) :=
  match BIR.Generic.fetch p.code k,i.1 with
  | some {action := .drop s,..},.run st => (st.frame.get (.slot s)).isSome
  | _,_ => true

def sync (ctx : Context) (bound : Nat) (c : Cursor) : Option (Config × Nat) := do
  match ctx.image.site c.cpu.machine.core.pc with
  | none => guard (0 < c.left); return (c.source,c.left-1)
  | some k =>
    guard (cut ctx c k && droppable ctx.image.program c.source k)
    return (← Storage.dispatched ctx.image.program c.source,bound)

def advance (ctx : Context) (bound : Nat) (c : Cursor) : Option Cursor := do
  guard (c.cpu.machine.core.pc ≠ ctx.image.stop)
  let (i,n) ← sync ctx bound c
  let y ← ctx.next c.cpu
  let xs ← track ctx c.frames c.cpu y
  guard (!y.failed && ctx.protectedState y xs)
  return ⟨y,i,xs,n⟩

def Edge (ctx : Context) (bound : Nat) (c d : Cursor) := advance ctx bound c = some d

def Sync (ctx : Context) (bound : Nat) (c d : Cursor) :=
  (ctx.image.site c.cpu.machine.core.pc = none ∧ d.source = c.source ∧ d.left < c.left) ∨
    ∃ k, ctx.image.site c.cpu.machine.core.pc = some k ∧ cut ctx c k = true ∧
      Storage.dispatched ctx.image.program c.source = some d.source ∧ d.left = bound

structure Transition (ctx : Context) (bound : Nat) (c d : Cursor) : Prop where
  running : c.cpu.machine.core.pc ≠ ctx.image.stop
  move : ctx.next c.cpu = some d.cpu
  stack : track ctx c.frames c.cpu d.cpu = some d.frames
  clean : d.cpu.failed = false
  valid : ctx.protectedState d.cpu d.frames = true
  sync : Sync ctx bound c d

theorem transition (ok : Edge ctx bound c d) : Transition ctx bound c d := by
  simp only [Edge,advance,guard] at ok
  split at ok
  · next running =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨i,n⟩,align,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,move,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,stack,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next valid =>
      cases h
      obtain ⟨clean,valid⟩ := Bool.and_eq_true_iff.mp valid
      simp only [Bool.not_eq_true'] at clean
      refine ⟨running,move,stack,clean,valid,?_⟩
      simp only [Heap.sync,guard] at align
      split at align
      · next no =>
        split at align
        · next pos => cases align; exact .inl ⟨no,rfl,Nat.sub_lt pos Nat.zero_lt_one⟩
        · contradiction
      · next k pc =>
        split at align
        · next hit =>
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp align
          obtain ⟨_,src,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .inr ⟨k,pc,(Bool.and_eq_true_iff.mp hit).1,src,rfl⟩
        · contradiction
    · contradiction
  · contradiction

def finish (ctx : Context) (c : Cursor) : Option Result := do
  guard (c.cpu.blocks = [] ∧ c.cpu.failed = false)
  Structural.finish ctx.image c.frames c.cpu.machine c.source

theorem finished (h : finish ctx c = some r) :
    c.cpu.blocks = [] ∧ c.cpu.failed = false ∧ r.out = c.cpu.machine ∧ Exit ctx.image c.source r := by
  simp only [finish,guard] at h
  split at h
  · next clean =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨clean.1,clean.2,Structural.finished h⟩
  · contradiction

def Ready (ctx : Context) (bound : Nat) (c : Cursor) :=
  c.left ≤ bound ∧ ((∃ r, finish ctx c = some r) ∨ ∃ d, Edge ctx bound c d)

def Safe (ctx : Context) (bound : Nat) (c : Cursor) :=
  ∀ n d, Path (Edge ctx bound) c n d → Ready ctx bound d

theorem invariant {inv : Cursor → Prop} (start : inv c)
    (enabled : ∀ x, inv x → Ready ctx bound x)
    (preserve : ∀ x y, inv x → Edge ctx bound x y → inv y) :
    Safe ctx bound c := by
  intro n d path
  apply enabled
  induction path with
  | nil => exact start
  | more _ step ih => exact preserve _ _ ih step

theorem Safe.after (h : Safe ctx bound c) (edge : Edge ctx bound c d) : Safe ctx bound d :=
  fun _ _ path => h _ _ (Ground.join (.more .nil edge) path)

theorem enabled (h : Safe ctx bound c) (live : c.cpu.machine.core.pc ≠ ctx.image.stop) :
    ∃ d, Edge ctx bound c d := by
  rcases (h 0 _ .nil).2 with ⟨_,exit⟩|next
  · obtain ⟨_,_,eq,stop⟩ := finished exit
    exact False.elim (live (eq ▸ stop.pc))
  · exact next

end Oath.X64.Structural.Heap
