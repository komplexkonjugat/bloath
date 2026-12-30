import Oath.X64.LLVM.Validate
import Oath.X64.LLVM.ISA
import Oath.X64.NumericFlow

/- Concrete replay at link coordinates. The caller supplies the installation,
   including the address of the external _setjmp, the thread's TLS base,
   volatile service replies and floating production choices. All instructions,
   including CALL and RET, execute on Machine. Only the transitions from a
   service entry back to wrapper code use a service contract. -/
namespace Oath.X64.LLVM.Replay
open Oath.X64.LLVM.Target (Image)
open Ground (Path)
set_option backward.match.sparseCases false

structure Host where
  tls : Nat
  setjmp : Nat
  volatile : Nat → Volatile

def Host.slots (h : Host) : TrapSlots := ⟨⟨h.tls,0x5c8⟩,0x488,0x434,0x430⟩

structure State where
  cpu : Machine
  saved : Option Continuation := none
  serial : Nat := 0
  calls : Nat := 0
  done : Bool := false

def service (e : Image) (h : Host) (l : Line) (s : State) : Option State := do
  let m := s.cpu
  let v := h.volatile s.calls
  let next ← (m.core.ret 0).toOption
  let sp ← next.regs.read GP.rsp
  guard (SysV.beforeCall sp && next.pc == l.pc+l.inst.length)
  let arg ← next.regs.read GP.rdi
  let t ← h.slots.read next.mem
  let c : Continuation := ⟨arg,t.jump,next.pc,next.regs⟩
  let r := {s with calls := s.calls+1,cpu := c.resume m false v}
  match l.edge with
  | .indirect p =>
    guard (e.service p "_setjmp" && m.core.pc == h.setjmp &&
      decide (m.core.mem.load p 8 = some h.setjmp))
    guard (!t.inTrap && t.code == 0 && t.jump != arg && sp ≤ arg && arg%16 == 0 &&
      arg+256 < 2^64 && s.saved.isNone)
    return {r with saved := some c}
  | .call p =>
    guard (m.core.pc = p)
    if e.service p "__tls_get_addr" true then
      guard (e.moduleAt arg)
      return {r with cpu := {r.cpu with core := r.cpu.core.put GP.rax h.tls}}
    if (e.blame p).isSome then
      let _ ← e.stringAt arg
      let _ ← e.stringAt (← next.regs.read GP.rsi)
      return {r with cpu := {r.cpu with core := r.cpu.core.put GP.rax (v.gp GP.rax).toNat}}
    e.record arg
    let tag ← e.trap p
    let j ← s.saved
    return {r with cpu := ← j.longjmp h.slots m tag v,saved := none}
  | _ => none

def finish (e : Image) (h : Host) (l : Line) (s : State) : Option State :=
  if l.inst.calls then service e h l s
  else some {s with done := Target.isReturn l.inst.operation.name}

def reply (ρ : Inputs) (n : Nat) : Plan → Option Nat
  | .exact _ => none
  | .produce p => some (choose p.format p.usual (ρ.reply n))

def count : Plan → Nat
  | .exact _ => 0
  | .produce _ => 1

def code (ls : List Line) (s : State) : Option Line := do
  let l ← ls.find? (fun l => l.pc == s.cpu.core.pc)
  let xs := encode l.inst
  guard (!s.done && decide (s.cpu.core.mem.window l.pc xs.length = xs))
  return l

def issue (e : Image) (h : Host) (ls : List Line) (ρ : Inputs) (s : State) : Option State := do
  let l ← code ls s
  let p ← s.cpu.issue.toOption
  let m ← p.answer (reply ρ s.serial p)
  finish e h l {s with cpu := m,serial := s.serial+count p}

-- A transition records the executed instruction, the architectural step
-- and the post-call contract separately. A payload cannot invent a step.
def Edge (e : Image) (h : Host) (ls : List Line) (s t : State) : Prop :=
  ∃ l ∈ ls, s.cpu.core.pc = l.pc ∧ s.cpu.core.mem.fetch l.pc = some l.inst ∧
    ∃ p m, s.cpu.issue = .ok p ∧ s.cpu.Step m ∧
      finish e h l {s with cpu := m,serial := s.serial+count p} = some t

theorem fetched (hit : code ls s = some l) :
    l ∈ ls ∧ s.cpu.core.pc = l.pc ∧ s.cpu.core.mem.fetch l.pc = some l.inst := by
  obtain ⟨u,find,ok⟩ := Option.bind_eq_some_iff.mp hit
  simp only [guard] at ok
  split at ok
  · next valid =>
    cases ok
    have bytes := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
    have here := List.find?_some find
    refine ⟨List.mem_of_find?_eq_some find,(Nat.eq_of_beq_eq_true here).symm,
      ByteMap.fetch_iff.mpr (ByteMap.window_exec (n := (encode l.inst).length) (rest := []) ?_)⟩
    rw [List.append_nil]
    exact bytes
  · contradiction

theorem stepped (hit : issue e h ls ρ s = some t) : Edge e h ls s t := by
  obtain ⟨l,line,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,op,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,answer,post⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨mem,pc,read⟩ := fetched line
  have plan : s.cpu.issue = .ok p := by
    cases eq : s.cpu.issue <;> rw [eq] at op <;> cases op; rfl
  exact ⟨l,mem,pc,read,p,m,plan,⟨p,plan,Plan.answer_iff.mpr ⟨_,answer⟩⟩,post⟩

def run (e : Image) (h : Host) (ls : List Line) (ρ : Inputs) : Nat → State → Option Machine
  | 0,s => if s.done then some s.cpu else none
  | k+1,s => if s.done then some s.cpu else
      (issue e h ls ρ s).bind (run e h ls ρ k)

def Returned (e : Image) (h : Host) (ls : List Line) (m u : Machine) : Prop :=
  ∃ n t, Path (Edge e h ls) {cpu := m} n t ∧ t.done = true ∧ t.cpu = u

theorem ran (ok : run e h ls ρ k s = some m) :
    ∃ n t, Path (Edge e h ls) s n t ∧ t.done = true ∧ t.cpu = m := by
  induction k generalizing s with
  | zero =>
    rw [run] at ok
    split at ok <;> try contradiction
    exact ⟨0,s,.nil,by assumption,Option.some.inj ok⟩
  | succ k ih =>
    rw [run] at ok
    split at ok
    · exact ⟨0,s,.nil,by assumption,Option.some.inj ok⟩
    · obtain ⟨u,step,tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n,t,path,ret,eq⟩ := ih tail
      exact ⟨_,t,Ground.join (.more .nil (stepped step)) path,ret,eq⟩

-- Run blood_last_trap_code on the same thread, reusing the caller's
-- return slot. The result is a separate ABI observation after the export.
def get (e : Image) (h : Host) (m : Machine) : Option Nat := do
  let g ← selectExport e.elf.symbols (ascii "blood_last_trap_code")
  let bytes ← e.atVA g.value g.size
  let ls ← decodeStream g.value bytes.toList
  let sp ← m.core.regs.read GP.rsp
  let start := {m with core := {m.core.put GP.rsp (sp-8) with pc := g.value}}
  let out ← run e h ls ⟨fun _ => 0,fun _ => 0⟩ ls.length {cpu := start}
  guard (SysV.returned start out)
  out.core.regs.read GP.rax 32

theorem getter (ok : get e h m = some n) :
    ∃ g bytes ls sp start out,
      selectExport e.elf.symbols (ascii "blood_last_trap_code") = some g ∧
      e.atVA g.value g.size = some bytes ∧ decodeStream g.value bytes.toList = some ls ∧
      m.core.regs.read GP.rsp = some sp ∧
      start = {m with core := {m.core.put GP.rsp (sp-8) with pc := g.value}} ∧
      Returned e h ls start out ∧ SysV.returned start out = true ∧
      out.core.regs.read GP.rax 32 = some n := by
  obtain ⟨g,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bs,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ls,lines,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sp,stack,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,path,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok <;> try contradiction
  exact ⟨g,bs,ls,sp,_,out,found,read,lines,stack,rfl,ran path,by assumption,ok⟩

def registers (a : ABI) (ρ : Inputs) (m : Machine) :=
  Structural.Numeric.inputs m a.inputs (a.inputs.map fun p => (argument p).eval ρ)

def value (a : ABI) (m : Machine) : Option Nat :=
  if a.vector then SysV.Result.xmm0.read m a.width else m.core.regs.read GP.rax a.width

structure Result where
  cpu : Machine
  answer : Outcome

/- Keep the concrete replay independent of the source tree. At each PC
   check the register projections that the symbolic file still knows,
   including low lanes and partial registers. At RET read the actual
   result register and TLS. No expected result is passed to the runner. -/
open Oath.X64.LLVM.Target (File Value)
open GroundProgress (Point)

def represents (h : Host) (ρ : Inputs) (m : Machine) (raw : Option Nat) : Value → Bool
  | .unknown | .upper | .shifted | .restored | .depth => true
  | .word x => decide (raw = some (x.eval ρ))
  | .input x w => raw.any fun v => v%2^w == x.eval ρ
  | .saved i => (State.index i).toOption.any fun r => decide (m.core.regs.read r = raw)
  | .stack i => (m.core.regs.read GP.rsp).any fun sp => decide (raw = some (Word.wrap 64 (sp+i)))
  | .tls i => decide (raw = some (Word.wrap 64 (h.tls+i)))
  | .image p => decide (raw = some p)
  | .parent => (h.slots.read m.core.mem).any fun t => decide (raw = some t.jump)
  | .stale => raw.any (· != 0)

def synchronized (h : Host) (ρ : Inputs) (m : Machine) (f : File) (s : State) :=
  let regs := s.cpu.core.regs
  s.cpu.core.pc == f.pc && s.serial == f.serial &&
  represents h ρ m (regs.read GP.rsp) (.stack f.sp) &&
  (List.finRange 16).all fun i =>
    represents h ρ m (regs.read i) (f.regs i.val) &&
    represents h ρ m (some (s.cpu.vec i).low.val) (f.xmm i.val)

def capture (h : Host) (a : ABI) (ρ : Inputs) (f : File) (u : Machine) : Option Outcome := do
  let v ← (if a.vector then f.xmm 0 else f.regs 0).narrow a.width
  let x ← File.bits v
  let t ← h.slots.read u.core.mem
  let b ← value a u
  (t.observe b).filter fun _ => decide (t.inTrap = false ∧ f.code = .word (.lit t.code) ∧ x.eval ρ = b)

theorem captured (ex : Target.Exit f a ρ o) (ok : capture h a ρ f u = some v) :
    v = o ∧ ∃ t b, h.slots.read u.core.mem = some t ∧ value a u = some b ∧ t.observe b = some v := by
  obtain ⟨x,n,read,code,seen⟩ := ex.result
  simp only [capture,bind,Option.bind_eq_some_iff,Option.filter_eq_some_iff,decide_eq_true_eq,
    read,Option.some.injEq] at ok
  obtain ⟨_,rfl,_,bits,t,tls,_,reg,obs,idle,tag,rfl⟩ := ok
  cases bits
  cases code.symm.trans tag
  have same := seen t.jump
  rw [← idle] at same
  exact ⟨Option.some.inj (obs.symm.trans same),t,_,tls,reg,obs⟩

def walk (e : Image) (h : Host) (a : ABI) (ρ : Inputs) (m : Machine) :
    Nat → File → State → Option Result
  | 0,_,_ => none
  | k+1,f,s => do
    guard (synchronized h ρ m f s)
    let mv ← Target.issue e a f
    let t ← issue e h e.lines ρ s
    match mv.pick ρ with
    | .run g => walk e h a ρ m k g t
    | .stop _ =>
      guard t.done
      return ⟨t.cpu,← capture h a ρ f t.cpu⟩

def Paired (e : Image) (h : Host) (a : ABI) (ρ : Inputs) (m : Machine) (stale : Bool)
    (x y : State × Point) : Prop :=
  Edge e h e.lines x.1 y.1 ∧ GroundProgress.Edge e a ρ.word stale x.2 y.2 ∧
    ∃ k f, x.2 = .live ρ.reply k (.run f) ∧ synchronized h ρ m f x.1 = true

def Traced (e : Image) (h : Host) (a : ABI) (ρ : Inputs) (m : Machine) (stale : Bool)
    (k : Nat) (f : File) (s : State) (r : Result) : Prop :=
  ∃ n y, Path (Paired e h a ρ m stale) (s,.live ρ.reply k (.run f)) n y ∧
    y.1.done = true ∧ y.1.cpu = r.cpu ∧ GroundProgress.out ρ.word y.2 r.answer

theorem traced (ok : walk e h a ρ m k f s = some r) (stale : Bool) :
    Traced e h a ρ m stale k f s r ∧
    ∃ t b, h.slots.read r.cpu.core.mem = some t ∧ value a r.cpu = some b ∧
      t.observe b = some r.answer := by
  induction k generalizing f s with
  | zero => contradiction
  | succ k ih =>
    rw [walk] at ok
    simp only [guard] at ok
    split at ok
    · next sync =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨mv,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨t,run,ok⟩ := Option.bind_eq_some_iff.mp ok
      have one : Path (Paired e h a ρ m stale) (s,.live ρ.reply (k+1) (.run f)) 1
          (t,.live ρ.reply k (mv.pick ρ)) :=
        .more .nil ⟨stepped run,.execute hit,_,_,rfl,sync⟩
      split at ok
      · next g next =>
        rw [next] at one
        obtain ⟨⟨_,_,path,post⟩,obs⟩ := ih ok
        exact ⟨⟨_,_,Ground.join one path,post⟩,obs⟩
      · next ans last =>
        split at ok
        · next done =>
          obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨o,seen,eq⟩ := Option.bind_eq_some_iff.mp ok
          cases eq
          obtain ⟨rfl,obs⟩ := captured (Target.return_only hit last).2 seen
          rw [last] at one
          exact ⟨⟨_,_,one,done,rfl,rfl⟩,obs⟩
        · contradiction
    · contradiction

theorem project (path : Path (Paired e h a ρ m stale) x n y) :
    Path (Edge e h e.lines) x.1 n y.1 ∧
      Path (GroundProgress.Edge e a ρ.word stale) x.2 n y.2 := by
  induction path with
  | nil => exact ⟨.nil,.nil⟩
  | more _ step ih => exact ⟨.more ih.1 step.1,.more ih.2 step.2.1⟩

def initial (e : Image) (a : ABI) (stale : Bool) := Target.initial a e.elf.entry.value stale

def replay (c : Certificate) (h : Host) (ρ : Inputs) (m : Machine) : Option Result := do
  let before ← (h.slots.read m.core.mem).filter fun t =>
    m.core.pc == c.image.elf.entry.value && registers c.abi ρ m && !t.inTrap
  let r ← walk c.image h c.abi ρ m (Target.budget c.image)
    (initial c.image c.abi (before.code != 0)) {cpu := m}
  let last ← h.slots.read r.cpu.core.mem
  let wire ← get c.image h r.cpu
  Option.guard (fun _ => SysV.returned m r.cpu && before.jump == last.jump && wire == last.code) r

structure Invocation (c : Certificate) (h : Host) (ρ : Inputs) (m : Machine) (r : Result) : Prop where
  pc : m.core.pc = c.image.elf.entry.value
  inputs : registers c.abi ρ m = true
  steps : Returned c.image h c.image.lines m r.cpu
  abi : SysV.returned m r.cpu = true
  observed : ∃ before last bits, h.slots.read m.core.mem = some before ∧ before.inTrap = false ∧
    h.slots.read r.cpu.core.mem = some last ∧ last.jump = before.jump ∧
    get c.image h r.cpu = some last.code ∧ value c.abi r.cpu = some bits ∧
    last.observe bits = some r.answer
  trace : ∃ stale, Traced c.image h c.abi ρ m stale (Target.budget c.image)
    (initial c.image c.abi stale) {cpu := m} r

theorem invoked (ok : replay c h ρ m = some r) : Invocation c h ρ m r := by
  simp only [replay,bind,Option.bind_eq_some_iff,Option.filter_eq_some_iff,Option.guard_eq_some_iff,
    Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq_true_eq] at ok
  obtain ⟨before,⟨entry,⟨pc,input⟩,idle⟩,_,path,last,tls,wire,getter,rfl,⟨abi,jump⟩,rfl⟩ := ok
  obtain ⟨trace,t,b,read,reg,seen⟩ := traced path (before.code != 0)
  cases Option.some.inj (read.symm.trans tls)
  refine ⟨pc,input,?_,abi,⟨before,_,b,entry,idle,tls,jump.symm,getter,reg,seen⟩,_,trace⟩
  obtain ⟨_,_,steps,ret,eq,_⟩ := trace
  exact ⟨_,_,(project steps).1,ret,eq⟩

def invoke (bir : BIR.Generic.V31.Bytes) (elf : Bytes) (name : Octets) (h : Host) (ρ : Inputs)
    (m : Machine) (hint : Option Hint := none) : Option Result := do
  replay (← check bir elf name hint) h ρ m

theorem corresponds (ok : invoke bir elf name h ρ m sidecar = some r) :
    ∃ c, check bir elf name = some c ∧ Correspondence bir elf name c ∧ Invocation c h ρ m r ∧
      ∀ mode, ∃ n j, Path (BIR.Generic.Wide c.source.image.code)
        ((entry c.source.entry name c.abi).start (args ρ c.abi.inputs) mode) n j ∧
        Source.sees mode j r.answer := by
  obtain ⟨c,ok,call⟩ := Option.bind_eq_some_iff.mp ok
  have run := invoked call
  refine ⟨c,no_authority ok,sound ok,run,fun mode => ?_⟩
  obtain ⟨stale,_,_,steps,_,_,out⟩ := run.trace
  have root : Path (GroundProgress.Edge c.image c.abi ρ.word stale) .enter 1
      (.live ρ.reply (Target.budget c.image) (GroundProgress.start c.image c.abi stale)) :=
    .more .nil (.schedule ρ.reply)
  have path := Ground.join root (project steps).2
  rw [seeded,← GroundProgress.fresh]
  exact GroundProgress.reflects (sound ok).source ((sound ok).target stale) path out mode

theorem sentinel (call : Invocation c h ρ m r) (fail : r.answer = .trap k) :
    value c.abi r.cpu = some 0 ∧ get c.image h r.cpu = some (k+1) ∧
      get c.image h r.cpu ≠ some 0 := by
  obtain ⟨_,_,_,_,_,_,_,wire,value,seen⟩ := call.observed
  rw [fail] at seen
  obtain ⟨rfl,code,_⟩ := TLS.sentinel seen
  rw [wire,code]
  exact ⟨value,rfl,fun x => Nat.succ_ne_zero _ (Option.some.inj x)⟩

end Oath.X64.LLVM.Replay
