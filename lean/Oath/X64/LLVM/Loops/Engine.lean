import Oath.X64.LLVM.Loops.Services

namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Image)
open Replay (Host)
set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

-- LLVM can form the increment with LEA between a pair of CMOVs. The
-- old comparison must remain live, including on the untaken path.
def displaced (s : Frame) (c : Context) (i j k size : Nat) (off : Int) :
    Option (Transition c s .lea [.reg i 32,.mem ⟨false,some j,none,k,off⟩ size]) :=
  match eq : s.file.scalar 32 (.reg j 32) with
  | none => none
  | some x =>
    if h : 0 ≤ off then
      ordinary s c _ _ (s.file.write (.reg i 32) (.word (.bin .add 32 x (.lit off.toNat)))) (by
        intro b saved n m u r put
        obtain ⟨v,read,low⟩ := r.component eq
        change Core b saved n m u (m.core.pair .lea (.reg i 32) (.mem ⟨false,some j,none,k,off⟩ size))
        delta State.pair
        simp only [State.address,Bool.false_eq_true,ite_false,read,bind,Except.bind,
          show m.core.component none = .ok 0 from rfl,Int.natCast_zero,Int.zero_mul,Int.add_zero,
          pure,Except.pure]
        apply r.write put
        have wrap : Word.wrap 64 (↑v + off) = (v+off.toNat)%2^64 := by
          rw [← Int.toNat_of_nonneg h,Int.toNat_natCast,← Int.natCast_add]
          exact congrArg Int.toNat (Int.natCast_emod _ _).symm
        change Word.wrap 64 (↑v + off) % 2^32 = (x.eval b.arg + off.toNat)%2^32
        rw [low,Nat.mod_add_mod,wrap,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 32 ≤ 64))])
        (by intro; apply bindMem; intro; apply writeReg)
    else none

def extra (s : Frame) (c : Context) :
    (op : Mnemonic) → (os : List Operand) → Option (Transition c s op os)
  | .jmp,[.rel x w] => some (jump s c x w)
  | .jcc cc,[.rel x w] => jcc s c cc x w
  | .pop,[.reg i 64 false] => pop s c i
  | .add,[.reg 4 64 false,.imm x w] => adjust s c false x w
  | .sub,[.reg 4 64 false,.imm x w] => adjust s c true x w
  | .sub,[.reg i 64 false,.imm x w] => limitReg s c i x w
  | .cmp,[.reg 4 64 false,.reg i 64 false] => stackCmp s c i
  | .lea,[.reg i 32 false,.mem ⟨false,some j,none,k,off⟩ w] => displaced s c i j k w off
  | .mov,[.reg i 8 false,a] => move8 s c i a
  | .mov,[.reg d 32 false,.reg i 32 false] => copyLow s c d i
  | .mov,[.mem ⟨false,some a,some k,1,off⟩ 8,.reg d 8 false] => store8 s c a k off d
  | .mov,[.mem a w,x] => spill s c a w x
  | .movzx,[.reg d 32 false,.mem ⟨false,some a,some k,1,off⟩ 8] => movzx s c d a k off
  | .cmp,[.mem ⟨false,some a,some k,4,0⟩ 32,.reg d 32 false] => cmpSlice s c a k d
  | .or,[.mem ⟨false,some a,some k,1,off⟩ 8,.reg d 8 false] => or8 s c a k off d
  | .setcc cc,[.reg i 8 false] => setByte s c cc i
  | .or,[.reg d 8 false,.reg i 8 false] => orByte s c d i
  | .shl,[.reg d 8 false,.reg i 8 false] => shlByte s c d i
  | .bt,[.reg d 32 false,.reg i 32 false] => bt s c d i
  | .inc,[.reg i w false] => inc s c i w
  | .nop,[] => some ⟨s,fun _ v => ⟨_,rfl,v⟩⟩
  | _,_ => none

def standard (s : Frame) (c : Context) :
    (op : Mnemonic) → (os : List Operand) → Option (Transition c s op os)
  | .cmp,[d,a] => compare s c d a false
  | .test,[d,a] => compare s c d a true
  | op,[.reg i w h,a] => ordinaryPair s c i w h a op
  | _,_ => none

def pageStore (s : Frame) (c : Context) :
    (op : Mnemonic) → (os : List Operand) → Option (Recorded c s op os)
  | .mov,[.mem a 64,.imm 0 w] => touch s c a w
  | _,_ => none

def regular (s : Frame) (c : Context) (free : s.probed - s.file.sp ≠ Probe.page) :
    (op : Mnemonic) → (os : List Operand) → Option (Recorded c s op os)
  | .push,[.reg i 64 false] => push s c i
  | op,os => do
    let f ← standard s c op os <|> extra s c op os
    if same : f.val.probed = s.probed then
      return ⟨f.val,by
        intro b j n t m env v
        obtain ⟨z,run,holds⟩ := f.property env v
        refine ⟨z,run,holds,?_⟩
        rw [same]
        exact .keep free⟩
    else none

def compute (s : Frame) (c : Context) (op : Mnemonic) (os : List Operand) :
    Option (Recorded c s op os) :=
  if due : s.probed - s.file.sp = Probe.page then pageStore s c op os
  else regular s c due op os

def execute (e : Image) (a : ABI) (c : Context) (s : Frame) (l : Line) : Option (Node Frame) := do
  let r := s.atPC (l.pc+l.inst.length)
  let op := l.inst.operation
  if l.inst.calls then
    guard (!s.probe)
    let f ← request e c r l.edge op.operands
    guard (f.probed = s.probed)
    return .run f
  if Target.isReturn op.name then
    guard (!s.probe && s.events.isEmpty && op.operands.isEmpty)
    return .stop (← r.file.report a)
  return .run (← compute r c op.name op.operands).val

def afterFrame (s : Frame) : Node Frame → Frame
  | .run f => f
  | .stop _ => s

-- Check both ends against the *old* mark, even for an instruction that
-- itself touches the stack. A call also descends to its return slot.
def Window (lo p i j : Int) (calls : Bool) :=
  lo ≤ i ∧ i ≤ 0 ∧ p-i ≤ Probe.page ∧ lo ≤ j ∧ j ≤ 0 ∧ p-j ≤ Probe.page ∧
    (calls = true → lo ≤ i-8 ∧ p-(i-8) ≤ Probe.page)
instance (lo p i j calls) : Decidable (Window lo p i j calls) := by unfold Window; infer_instance

def issue (e : Image) (a : ABI) (c : Context) (s : Frame) : Option (Node Frame) := do
  let l ← e.lines.find? fun l => l.pc == s.file.pc
  let u ← execute e a c s l
  guard (Window c.lo s.probed s.file.sp (afterFrame s u).file.sp l.inst.calls)
  return u

def finish (e : Image) (h : Host) (l : Line) (s : Replay.State) : Option Replay.State :=
  if l.inst.calls then service e h l s else some {s with done := Target.isReturn l.inst.operation.name}

def Step (e : Image) (h : Host) (s t : Replay.State) :=
  s.done = false ∧ ∃ l, Fetched e s l ∧ ∃ m, s.cpu.Step m ∧ finish e h l {s with cpu := m} = some t

-- A trace of stack offsets is evidence about the fetched instructions,
-- RSP and memory of the actual run. RET releases the frame.
def ProbeEdge (top : Nat) (e : Image) (lo : Int) (s q : Replay.State) (p z : Int) :=
  ∃ l i j, Fetched e s l ∧ Window lo p i j l.inst.calls ∧
    s.cpu.core.regs.read GP.rsp = some (ptr top i) ∧
    (q.done = false → q.cpu.core.regs.read GP.rsp = some (ptr top j)) ∧
    ProbeAction top {s.cpu.core with pc := l.pc+l.inst.length} q.cpu.core.mem p i
      l.inst.operation.name l.inst.operation.operands z j

-- A uniquely determined successor, with successful service response
-- for *every* raw successor. A failed service cannot discharge the goal.
def Next (e : Image) (h : Host) (s t : Replay.State) :=
  s.done = false ∧ ∃ l m, Fetched e s l ∧ s.cpu.issue = .ok (.exact m) ∧
    finish e h l {s with cpu := m} = some t ∧
    (e.lines.find? fun l => l.pc == s.cpu.core.pc) = some l

def Result (b : World) (h : Host) (a : ABI) (c : Context) (t : Heap)
    (q : Replay.State) : Node Frame → Prop
  | .run f => q.done = false ∧ HoldsAt b c q.saved q.serial t f q.cpu
  | .stop ans => q.done = true ∧ Safe b c.lo q.cpu.core.mem ∧ Returned b h a q.cpu (ans.eval b.arg)

variable {b : World} {h : Host} {a : ABI} {c : Context} {s q : Replay.State} {t : Heap}
  {r : Frame} {e : Image}

theorem exact_step (op : s.cpu.issue = .ok (.exact m)) : s.cpu.Step z ↔ z = m := by
  constructor
  · rintro ⟨_,eq,hit⟩
    cases op.symm.trans eq
    exact hit
  · rintro rfl; exact ⟨_,op,rfl⟩

theorem Next.enabled (n : Next e h s q) : Step e h s q ∧
    ∃ l, Fetched e s l ∧ ∀ m, s.cpu.Step m → finish e h l {s with cpu := m} = some q := by
  obtain ⟨live,l,m,f,op,reply,_⟩ := n
  exact ⟨⟨live,l,f,m,(exact_step op).mpr rfl,reply⟩,l,f,fun _ step => (exact_step op).mp step ▸ reply⟩

theorem Next.only (file : Target.read elf name = some e) (n : Next e h s q)
    (step : Step e h s p) : p = q := by
  obtain ⟨_,l,f,post⟩ := n.enabled
  obtain ⟨_,i,g,m,run,reply⟩ := step
  cases f.unique file g
  exact Option.some.inj (reply.symm.trans (post _ run))

theorem execute_ok (host : BoundHost b h) (env : TrueAt c.facts b.arg)
    (live : s.done = false) (v : HoldsAt b c s.saved s.serial t r s.cpu)
    (pc : r.file.pc = l.pc) (small : l.pc+l.inst.length < 2^64)
    (ok : execute b.image a c r l = some u) :
    ∃ m q, s.cpu.exec l.inst = .ok (.exact m) ∧ finish b.image h l {s with cpu := m} = some q ∧
      Result b h a c t q u ∧ ProbeAction b.sp {s.cpu.core with pc := l.pc+l.inst.length}
        q.cpu.core.mem r.probed r.file.sp l.inst.operation.name l.inst.operation.operands
        (afterFrame r u).probed (afterFrame r u).file.sp := by
  let m := {s.cpu with core := {s.cpu.core with pc := l.pc+l.inst.length}}
  have next : s.cpu.exec l.inst =
      dispatched m l.inst.fields.head.vex l.inst.operation.name l.inst.operation.operands := by
    unfold Machine.exec
    delta dispatched
    rw [State.exec,v.rel.pc,pc,ite_eq_left small]
    rfl
  rw [next]
  have step := v.atPC (l.pc+l.inst.length)
  unfold execute at ok
  dsimp only at ok
  unfold finish
  split at ok
  · next calls =>
    have call : l.inst.operation.name = .call := by
      unfold Inst.calls at calls
      cases eq : l.inst.operation.name <;> rw [eq] at calls <;> first | rfl | contradiction
    obtain ⟨_,free,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨f,req,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,same,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [guard,Frame.probe,Bool.not_eq_true',decide_eq_false_iff_not] at free same
    split at free <;> try contradiction
    split at same <;> try contradiction
    rename_i unpaid equal
    obtain ⟨z,run,q,reply,alive,rel⟩ := request_ok (s := {s with cpu := m}) host live step l rfl small req
    simp only [ite_eq_left calls]
    rw [dispatched,call,run]
    refine ⟨_,q,rfl,reply,⟨alive,rel⟩,?_⟩
    dsimp only [afterFrame]
    rw [equal]
    exact .keep unpaid
  · next calls =>
    simp only [ite_eq_right calls]
    split at ok
    · next ret =>
      obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ans,report,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp only [guard] at guarded
      split at guarded <;> try contradiction
      rename_i good
      obtain ⟨done,out⟩ := step.rel.ret host (Target.observed report b.arg)
      rw [dispatched,ret,Target.is_return ret,List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp good).2]
      unfold State.dispatch
      dsimp only
      rw [done]
      have free := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
      simp only [Frame.probe,Bool.not_eq_true',decide_eq_false_iff_not] at free
      exact ⟨_,_,rfl,rfl,⟨rfl,step.safe,out⟩,.keep free⟩
    · next ret =>
      obtain ⟨f,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨z,op,rel,action⟩ := f.property env step
      rw [dispatched,op,Bool.eq_false_iff.mpr ret]
      exact ⟨_,_,rfl,rfl,⟨rfl,rel⟩,action⟩

theorem issue_ok (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (env : TrueAt c.facts b.arg) (live : s.done = false)
    (v : HoldsAt b c s.saved s.serial t r s.cpu) (ok : issue b.image a c r = some u) :
    ∃ q, Next b.image h s q ∧ ProbeEdge b.sp b.image c.lo s q r.probed (afterFrame r u).probed ∧
      Result b h a c t q u := by
  obtain ⟨l,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨node,run,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,win,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simp only [guard] at win
  split at win <;> try contradiction
  rename_i bound
  have part := (Target.decoded file).2.2.1
  have mem := List.mem_of_find?_eq_some get
  have hit := List.find?_some get
  have pc : r.file.pc = l.pc := (Nat.eq_of_beq_eq_true hit).symm
  have fetch := part.fetch v.rel.mem.text mem
  obtain ⟨m,q,op,reply,result,action⟩ := execute_ok host env live v pc (part.member mem).2.2.1 run
  have seen : Fetched b.image s l := ⟨mem,v.rel.pc.trans pc,fetch⟩
  refine ⟨q,⟨live,l,m,seen,?_,reply,by rw [v.rel.pc]; exact get⟩,
    ⟨l,_,_,seen,bound,v.rel.sp,?_,action⟩,result⟩
  · rw [Machine.issue,ite_eq_left v.rel.mx,v.rel.pc,pc,fetch]
    exact op
  · intro active
    cases u with
    | run => exact result.2.rel.sp
    | stop => exact False.elim (Bool.false_ne_true (active.symm.trans result.1))

end Oath.X64.LLVM.Loops
