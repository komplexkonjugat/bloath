import Oath.X64.LLVM.Calls.Dispatch

/- Local CALLs execute the actual push, transfer and RET. Remember the
   concrete nonvolatiles independently of the symbolic return-address
   cells. A tail transfer shares the original return slot. -/
namespace Oath.X64.LLVM.Calls
open Arch
open Loops (Same withArgs Safe Window ProbeAction Within)
open Oath.X64.LLVM.Target (File Image Value)
open Replay (Host)
set_option backward.match.sparseCases false

structure Level where
  caller : File
  tails : Nat := 0

structure Frame where
  bank : Bank
  mark : Int := 0
  levels : List Level := []
  trace : List Boundary := []

structure Run where
  state : Replay.State
  saves : List Regs := []

def fixed : Value → Bool
  | .unknown | .input .. => false
  | _ => true

theorem unique (hx : Holds b x v) (hy : Holds b y v) (h : fixed v) : x = y := by
  cases v <;> try contradiction
  case saved =>
    obtain ⟨i,hi,rx⟩ := hx
    obtain ⟨j,hj,ry⟩ := hy
    cases Fin.ext (hi.trans hj.symm)
    exact Option.some.inj (rx.symm.trans ry)
  case stale => exact hx.1.trans hy.1.symm
  all_goals exact Eq.trans hx (Eq.symm hy)

def Matches (b : World) (f : File) (regs : Regs) := ∀ i ∈ Regs.saved,
  ∃ x, regs.value i = some x ∧ Holds b x.toNat (f.gp i.val)

inductive Spine (b : World) : List Level → List Regs → Prop
  | nil : Spine b [] []
  | push : Matches b l.caller regs → Spine b ls rs → Spine b (l::ls) (regs::rs)

def clean (k : Nat) (ls : List Level) :=
  ls.all fun l => Regs.saved.all fun i => Loops.uses k (l.caller.gp i.val)

theorem Spine.fresh (s : Spine b ls rs) (e : Same k b.arg σ) (ok : clean k ls) :
    Spine (withArgs b σ) ls rs := by
  induction s with
  | nil => exact .nil
  | push h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    refine .push ?_ (ih tail)
    intro i mem
    obtain ⟨x,hit,den⟩ := h i mem
    exact ⟨x,hit,Loops.fresh_value e den (List.all_eq_true.mp head _ mem)⟩

def stable (s f : File) :=
  Regs.saved.all fun i => fixed (f.gp i.val) && decide (s.gp i.val = f.gp i.val)

theorem kept (r : Rel b j 0 f m) (entry : Matches b g regs) (ok : stable f g)
    (sp : Nat) : regs.preserved (m.core.put GP.rsp sp).regs = true := by
  apply List.all_eq_true.mpr
  intro i mem
  have ne : GP.rsp ≠ i := fun eq => Bool.false_ne_true
    (show SysV.contains Regs.saved GP.rsp = true from SysV.member.mpr (eq.symm ▸ mem))
  obtain ⟨x,read,hx⟩ := entry i mem
  obtain ⟨y,get,hy⟩ := r.gp i
  obtain ⟨good,same⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
  rw [of_decide_eq_true same] at hy
  cases UInt64.toNat_inj.mp (unique hx hy good)
  simp only [State.put,Regs.write_other _ ne,read,get,decide_true,Option.isSome_some]
  rfl

structure Live (b : World) (f : Frame) (s : Run) : Prop where
  active : s.state.done = false
  serial : s.state.serial = 0
  valid : Valid b s.state.saved f.bank s.state.cpu
  spine : Spine b f.levels s.saves

def context (q : Bank) : Loops.Context := ⟨q.log.facts,-4096,true⟩
def localFrame (q : Bank) (p : Int) : Loops.Frame := ⟨q.file,none,[],none,p⟩

theorem Valid.localFrame (v : Valid b j q m) (p : Int) :
    Loops.HoldsAt b (context q) j 0 .empty (Calls.localFrame q p) m :=
  ⟨v.rel,v.safe,.inl ⟨rfl,rfl⟩,Loops.noFlag _ _⟩

def internal (e : Image) : Edge → Bool
  | .call p => e.elf.text.covers p 1 && !e.service p "__tls_get_addr" true &&
    (e.blame p).isNone && (e.trap p).isNone
  | _ => false

def unwinds (e : Image) : Edge → Bool
  | .call p => !e.service p "__tls_get_addr" true && (e.blame p).isNone && (e.trap p).isSome
  | _ => false

inductive Event
  | plain
  | enter
  | leave
  | service (l : Line)

def event (e : Image) (pc : Nat) : Decoded → Option Event
  | .base i => do
    let edge ← i.edge pc
    if i.calls then return if internal e edge then .enter else .service ⟨pc,i,edge⟩
    if Target.isReturn i.operation.name then return .leave
    return .plain
  | _ => some .plain

def finish (e : Image) (h : Host) (s : Run) (m : Machine) : Event → Option Run
  | .plain => some {s with state := {s.state with cpu := m}}
  | .enter => do
    guard (SysV.beforeCall (← s.state.cpu.core.regs.read GP.rsp))
    return ⟨{s.state with cpu := m},s.state.cpu.core.regs::s.saves⟩
  | .leave => do
    match s.saves with
    | [] => return ⟨{s.state with cpu := m,done := true},[]⟩
    | r::rs =>
      guard (r.preserved m.core.regs)
      return ⟨{s.state with cpu := m},rs⟩
  | .service l => do
    let t ← Loops.service e h l {s.state with cpu := m}
    return ⟨t,if unwinds e l.edge then [] else s.saves⟩

def push (f : File) (x w : Nat) : Option File := do
  guard (f.aligned = true ∧ Within (-4096) (f.sp-8) 8 ∧ f.pc < 2^64)
  let g ← f.adjust (-8)
  let r ← g.save (.stack (f.sp-8)) 64 (.word (.lit f.pc))
  return {r with pc := Word.wrap 64 (f.pc + Word.signed w x)}

variable {f g : File} {b : World} {h : Host} {j : Option Continuation} {m : Machine}
  {q : Bank} {s : Run}

theorem push_ok (v : Valid b j q m) (ok : push q.file x w = some g) :
    ∃ z, m.core.dispatch .call [.rel x w] = .ok z ∧
      SysV.beforeCall (ptr b.sp q.file.sp) = true ∧
      Valid b j (q.forget g) {m with core := z} := by
  simp only [push,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨align,span,fit⟩ := valid
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,adj,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,put,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  let p := ptr b.sp (q.file.sp-8)
  have loc : Word.wrap 64 (↑(ptr b.sp q.file.sp) - 8) = p := by
    rw [Int.sub_eq_add_neg,ptr_add]; rfl
  have move := v.rel.adjust adj (x := p) (Nat.mod_eq_of_lt (ptr_lt ..))
  obtain ⟨t,st,rel⟩ := move.save put (y := p) rfl (x := q.file.pc) (Nat.mod_eq_of_lt fit)
  have store : m.core.mem.store p 8 q.file.pc = some t.mem := Loops.stored (s := m.core.put GP.rsp p)
    (w := 64) st
  have safe := v.safe.keep store (v.safe.geo.privateStack span)
  let dst := Word.wrap 64 (q.file.pc + Word.signed w x)
  refine ⟨{t with pc := dst},?_,(v.safe.geo.call _ span (of_decide_eq_true align)).1,
    v.forget (rel.atPC dst) safe⟩
  change (m.core.put GP.rsp p).store p 64 q.file.pc = .ok t at st
  change m.core.single .call (.rel x w) = _
  delta State.single State.target
  simp only [State.push,State.gp,v.rel.sp,need,loc,
    v.rel.pc,st,bind,pure,Except.bind,Except.pure]; rfl

def pop (f g : File) : Option File := do
  guard (f.sp = g.sp-8 ∧ Within (-4096) (g.sp-8) 8 ∧ stable f g = true ∧
    f.lookup f.sp 64 = some (.word (.lit g.pc)))
  return {← f.adjust 8 with pc := g.pc}

theorem pop_ok (v : Valid b j q m) (entry : Matches b f regs) (ok : pop q.file f = some g) :
    ∃ z, m.core.dispatch .ret [] = .ok z ∧ regs.preserved z.regs = true ∧
      Valid b j (q.forget g) {m with core := z} := by
  simp only [pop,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨sp,span,same,read⟩ := valid
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,adj,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨x,get,den,_⟩ := v.rel.mem.lookup read
  change x = f.pc at den
  subst x
  have lt : q.file.sp < 0 := sp.symm ▸ span.2.1
  rw [World.addr,ite_eq_left lt] at get
  have load : m.core.load (ptr b.sp q.file.sp) 64 = .ok f.pc := congrArg (need .read) get
  have plus : ptr b.sp (q.file.sp+8) = ptr b.sp q.file.sp+8 :=
    v.safe.geo.linear _ 8 (by rw [sp]; exact span)
  let p := ptr b.sp (q.file.sp+8)
  have move := v.rel.adjust adj (x := p) (Nat.mod_eq_of_lt (ptr_lt ..))
  refine ⟨{m.core.put GP.rsp p with pc := f.pc},?_,kept v.rel entry same p,
    v.forget (move.atPC f.pc) v.safe⟩
  change m.core.ret 0 = _
  simp only [State.ret,State.gp,v.rel.sp,need,load,bind,pure,Except.bind,Except.pure,
    Nat.add_zero,← plus]; rfl

end Oath.X64.LLVM.Calls
