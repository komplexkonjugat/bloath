import Oath.X64.LLVM.Loops.Access

/- The callee is reached by an actual near CALL. In addition to the
   scalar services, admit the relocation for the libc byte fill. Its
   footprint and arguments are taken from the post-CALL machine. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Value Image)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {j : Option Continuation} {n : Nat}
  {m : Machine} {s : Replay.State} {c : Context} {r : Frame} {t : Heap} {next : State}

def fills (e : Image) : Edge → Bool
  | .call site => e.service site "memset" true
  | _ => false

def fillReply (h : Host) (s : Replay.State) (next : State) (dst : Nat) : Option Replay.State := do
  let k := Continuation.mk dst 0 next.pc next.regs
  let count ← next.regs.read GP.rdx
  let byte ← next.regs.read GP.rsi 8
  let mem ← fillBytes s.cpu.core.mem dst byte count
  let m := k.resume s.cpu false (h.volatile s.calls)
  return {s with calls := s.calls+1,cpu := {m with core := {m.core.put GP.rax dst with mem}}}

def respond (e : Image) (h : Host) (edge : Edge) (s : Replay.State) (next : State) (sp arg : Nat) :=
  if fills e edge then do
    guard (s.cpu.core.pc = destination h edge)
    fillReply h s next arg
  else Replay.respond e h edge s next sp arg

def service (e : Image) (h : Host) (l : Line) (s : Replay.State) : Option Replay.State := do
  let next ← (s.cpu.core.ret 0).toOption
  let sp ← next.regs.read GP.rsp
  guard (SysV.beforeCall sp = true ∧ next.pc = l.pc+l.inst.length)
  respond e h l.edge s next sp (← next.regs.read GP.rdi)

theorem callFrame (safe : Safe b lo m.core.mem) (rel : Rel b j n f m) (small : f.pc < 2^64)
    (span : Within lo (f.sp-8) 8) (clear : Clear f.cells (f.sp-8) 8)
    (adj : ptr b.sp (f.sp-8)+8 = ptr b.sp f.sp) (target : m.core.target a = .ok dst) :
    ∃ z next, m.core.single .call a = .ok z ∧ z.pc = dst ∧ z.ret 0 = .ok next ∧
      next.mem = z.mem ∧ Safe b lo z.mem ∧ Rel b j n f {m with core := next} := by
  let p := ptr b.sp (f.sp-8)
  have loc : Word.wrap 64 (↑(ptr b.sp f.sp) - 8) = p := by
    rw [Int.sub_eq_add_neg,ptr_add]; rfl
  obtain ⟨mem,st,read⟩ := write_bytes (safe.stack _ _ span (.inr rfl)) f.pc
  obtain ⟨kept,bytes⟩ := Loops.preserve safe rel.mem span clear st
  change mem.load p 8 = some (f.pc%2^64) at read
  rw [Nat.mod_eq_of_lt small] at read
  let z : State := {m.core.put GP.rsp p with pc := dst,mem}
  let next : State := {z.put GP.rsp (ptr b.sp f.sp) with pc := f.pc}
  refine ⟨z,next,?_,rfl,?_,rfl,kept,{rel with pc := rfl,mem := bytes,gp := ?_}⟩
  · unfold State.single
    simp only [target,bind,pure,Except.bind,Except.pure,State.push,State.gp,rel.sp,need,
      loc,State.store,State.put,rel.pc,st,p]
    rfl
  · have sp : z.regs.read GP.rsp = some p := SysV.read_sp _ (ptr_lt ..)
    change p+8 = ptr b.sp f.sp at adj
    have load : z.load p 64 = .ok f.pc := congrArg (need .read) read
    simp only [State.ret,State.gp,sp,need,bind,Except.bind,load,adj]
    rfl
  · intro i
    by_cases eq : GP.rsp = i
    · subst i; exact ⟨_,Regs.write64 ..,Nat.mod_eq_of_lt (ptr_lt ..)⟩
    · simp only [next,z,State.put,Regs.write_other _ eq]
      exact rel.gp i

theorem capture (host : BoundHost b h) (rel : Rel b s.saved s.serial f {s.cpu with core := next})
    (mem : next.mem = s.cpu.core.mem) (live : s.done = false)
    (geo : Geometry b lo) (span : Within lo (f.sp-8) 8)
    (arg : Holds b x (f.gp 7)) (pc : s.cpu.core.pc = h.setjmp)
    (service : b.image.service site "_setjmp" = true) (ok : Target.capture f = some u) :
    Replies b s.serial u (Replay.respond b.image h (.indirect site) s next (ptr b.sp f.sp) x) := by
  unfold Target.capture at ok
  cases reg : f.gp 7 <;> rw [reg] at ok <;> try contradiction
  rename_i buf
  rw [reg] at arg
  change x = ptr b.sp buf at arg
  subst x
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,_,lower,upper,align,jump,code,active⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨le,mod,room,pos,diff⟩ := geo.buffer _ _ span lower upper align
  obtain ⟨j,parent,read⟩ := rel.mem.slots rel.layout host jump code active (by decide)
  change j = b.parent at parent
  subst j
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have got : s.cpu.core.mem.load site 8 = some h.setjmp := by
    rw [← mem,host.2]; exact rel.mem.got _ service
  change h.slots.read next.mem = _ at read
  have guardOK : b.image.service site "_setjmp" = true ∧ s.cpu.core.pc = h.setjmp ∧
      s.cpu.core.mem.load site 8 = some h.setjmp := ⟨service,pc,got⟩
  unfold Replay.respond
  simp only [Replies,guard,ite_eq_left guardOK,bind,pure,Option.bind,read,
    ne_eq,diff,le,mod,room,true_and]
  let k : Continuation := ⟨ptr b.sp buf,0,next.pc,next.regs⟩
  have bytes : Memory b f.cells s.cpu.core.mem := mem ▸ (show Memory b f.cells next.mem from rel.mem)
  refine ⟨_,rfl,rfl,live,rel.layout,rel.pc,resumed (k := k) (preserved rel.gp) _ _ false,
    fun _ => trivial,unknown _ _,rel.mx,bytes,?_,rel.serial⟩
  intro q hq
  cases hq
  exact ⟨_,rfl,rel.pc,rfl,pos,preserve_twice _,preserved rel.gp⟩

theorem recoverSafe {tag : Nat} (host : BoundHost b h) (safe : Safe b lo s.cpu.core.mem)
    (ok : Replay.recover h s tag = some u) : Safe b lo u.cpu.core.mem := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,write,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  unfold Replay.unwind at write
  rw [host.1] at write
  obtain ⟨_,a,rest⟩ := Option.bind_eq_some_iff.mp write
  obtain ⟨_,d,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,z,w⟩ := Option.bind_eq_some_iff.mp rest
  exact (((safe.keep a (privateTLS _ _ (by decide))).keep d (privateTLS _ _ (by decide))).keep z
    (privateTLS _ _ (by decide))).keep w (privateTLS _ _ (by decide))

theorem replySafe (host : BoundHost b h) (safe : Safe b lo s.cpu.core.mem)
    (ok : Replay.respond b.image h edge s next sp arg = some u) : Safe b lo u.cpu.core.mem := by
  cases edge <;> try contradiction
  case indirect =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact safe
  case call =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at rest
    split at rest
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact safe
    split at rest
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact safe
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,recover⟩ := Option.bind_eq_some_iff.mp rest
    exact recoverSafe host safe recover

def memset (r : Frame) (lo : Int) : Option Frame := do
  let .fill size v :: es := r.events | none
  let .stack i := r.file.gp 7 | none
  guard (Within lo i size ∧ r.file.sp ≤ i ∧ Clear r.file.cells i size ∧
    (r.file.jump.all fun j => i+size ≤ j.buffer || j.buffer+256 ≤ i) = true ∧
    r.file.scalar 64 (.reg 2 64) = some (.lit size) ∧ r.file.scalar 8 (.reg 6 8) = some v)
  return {r.set r.file.clobber with base := some i,events := es}

theorem fill_ok (rel : Rel b s.saved s.serial r.file {s.cpu with core := next})
    (mem : next.mem = s.cpu.core.mem) (live : s.done = false)
    (safe : Safe b c.lo s.cpu.core.mem) (arg : Holds b x (r.file.gp 7))
    (head : ∀ a es, r.events = a::es → ∃ p q, Touch b.arg p a q ∧ Trace b.arg q es t)
    (ok : memset r c.lo = some u) :
    ∃ z, fillReply h s next x = some z ∧ z.done = false ∧ HoldsAt b c z.saved z.serial t u z.cpu := by
  unfold memset at ok
  split at ok <;> try contradiction
  rename_i size v es he
  split at ok <;> try contradiction
  rename_i i gp
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨span,_,clear,_,count,value⟩ := valid
  cases ok
  rw [gp] at arg
  change x = ptr b.sp i at arg
  subst x
  obtain ⟨_,_,step,tr⟩ := head _ _ he
  cases step with
  | fill _ small =>
    have bytes : Memory b r.file.cells s.cpu.core.mem := mem ▸
      (show Memory b r.file.cells next.mem from rel.mem)
    obtain ⟨out,done,after,written,here⟩ := paint_ok safe bytes span clear small
    have len : need .undefinedValue (next.regs.read GP.rdx) = .ok size := (rel.num rfl count).1
    have data : need .undefinedValue (next.regs.read GP.rsi 8) = .ok (v.eval b.arg) := (rel.num rfl value).1
    cases e : next.regs.read GP.rdx <;> rw [e] at len <;> try contradiction
    cases d : next.regs.read GP.rsi 8 <;> rw [d] at data <;> try contradiction
    cases len; cases data
    simp only [fillReply,e,d,done,bind,pure,Option.bind]
    let k : Continuation := ⟨ptr b.sp i,0,next.pc,next.regs⟩
    have bank : BankOK b r.file.clobber.gp
        ((k.resume s.cpu false (h.volatile s.calls)).core.put GP.rax (ptr b.sp i)).regs := by
      intro a
      have result := replaceAX (k := k) (preserved rel.gp) (h.volatile s.calls) s.cpu
        (x := ptr b.sp i) (d := .unknown) trivial a
      by_cases eq : a.val = 0
      · have same : a = GP.rax := Fin.ext eq
        subst a; exact result
      simp only [Nat.beq_eq_true_eq,eq,ite_false] at result
      simp only [File.gp,File.clobber,Nat.beq_eq_true_eq]
      exact result
    exact ⟨_,rfl,live,⟨rel.layout,rel.pc,bank,fun _ => trivial,unknown _ _,rel.mx,written,
      rel.jump,rel.serial⟩,after,.inr ⟨_,here,tr⟩,noFlag _ _⟩

def request (e : Image) (c : Context) (r : Frame) (edge : Edge) (os : List Operand) : Option Frame := do
  guard (Target.matchesCall r.file.pc os edge = true ∧ r.file.aligned = true ∧
    Within c.lo (r.file.sp-8) 8 ∧ Clear r.file.cells (r.file.sp-8) 8 ∧
    (r.file.jump.all fun j => r.file.sp ≤ j.buffer) = true ∧ r.available c = true)
  if fills e edge then memset r c.lo else return r.set (← Target.service e r.file edge)

theorem request_ok (host : BoundHost b h) (live : s.done = false)
    (v : HoldsAt b c s.saved s.serial t r s.cpu) (l : Line)
    (pc : r.file.pc = l.pc+l.inst.length) (small : r.file.pc < 2^64)
    (ok : request b.image c r l.edge os = some u) :
    ∃ z, s.cpu.core.dispatch .call os = .ok z ∧ ∃ q,
      service b.image h l {s with cpu := {s.cpu with core := z}} = some q ∧
      q.done = false ∧ HoldsAt b c q.saved q.serial t u q.cpu := by
  simp only [request,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨matching,align,span,clear,_,available⟩ := valid
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  have site : ∃ a, os = [a] ∧ s.cpu.core.target a = .ok (destination h l.edge) := by
    by_cases fill : fills b.image l.edge = true
    · cases kind : l.edge <;> rw [kind] at matching fill <;> try contradiction
      obtain ⟨_,_,rfl,rfl⟩ := relative (of_decide_eq_true matching)
      exact ⟨_,rfl,by unfold State.target; dsimp only; rw [v.rel.pc]; rfl⟩
    rw [ite_eq_right fill] at ok
    obtain ⟨_,req,_⟩ := Option.bind_eq_some_iff.mp ok
    exact callee host v.rel matching req
  obtain ⟨a,rfl,target⟩ := site
  obtain ⟨pre,adj⟩ := v.safe.geo.call _ span (of_decide_eq_true align)
  obtain ⟨z,next,op,atSite,ret,mem,safe,rel⟩ := callFrame v.safe v.rel small span clear adj target
  obtain ⟨x,read,arg,_⟩ := rel.reg GP.rdi
  have good : SysV.beforeCall (ptr b.sp r.file.sp) = true ∧ next.pc = l.pc+l.inst.length :=
    ⟨pre,rel.pc.trans pc⟩
  have sp : next.regs.read GP.rsp = some (ptr b.sp r.file.sp) := rel.sp
  change next.regs.read GP.rdi = some x at read
  let q := {s with cpu := {s.cpu with core := z}}
  refine ⟨z,op,?_⟩
  simp only [service,ret,Except.toOption,bind,Option.bind,sp,guard,ite_eq_left good,pure,read,respond]
  by_cases fill : fills b.image l.edge = true
  · rw [ite_eq_left fill] at ok ⊢
    rw [ite_eq_left atSite]
    apply fill_ok (s := q) rel mem live safe arg _ ok
    intro a es eq
    obtain ⟨_,_,_,step,tail⟩ := v.head eq
    exact ⟨_,_,step,tail⟩
  rw [ite_eq_right fill] at ok ⊢
  obtain ⟨f,req,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have replies : Replies b s.serial f (Replay.respond b.image h l.edge q next (ptr b.sp r.file.sp) x) := by
    cases kind : l.edge <;> rw [kind] at req atSite <;> try contradiction
    case call => exact direct_service (s := q) host rel mem live arg atSite req
    case indirect =>
      unfold Target.service at req
      simp only [guard] at req
      split at req <;> try contradiction
      exact capture (s := q) host rel mem live safe.geo span arg atSite (by assumption) req
  obtain ⟨out,done,_,alive,post⟩ := replies
  exact ⟨out,done,alive,post,replySafe host safe done,v.other available _,noFlag _ _⟩

end Oath.X64.LLVM.Loops
