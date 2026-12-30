import Oath.X64.LLVM.Loops.Dispatch

/- A page of cumulative descent leaves a mandatory touch outstanding.
   Its only successor is the decoded zero store at RSP. The compare reads the
   actual pointer register; distinct offsets are distinguished by the
   non-wrapping caller reservation. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Value)
set_option backward.match.sparseCases false
variable {b : World} {f : File} {j : Option Continuation} {n : Nat} {m : Machine}

theorem stored {s : State} (h : s.store p w v = .ok u) :
    s.mem.store p (w/8) v = some u.mem := by
  unfold State.store need at h
  cases eq : s.mem.store p (w/8) v <;> rw [eq] at h <;> cases h
  rfl

def spill (s : Frame) (c : Context) (a : Address) (w : Nat) (x : Operand) :
    Option (Transition c s .mov [.mem a w,x]) :=
  match hp : s.file.pointer a with
  | none => none
  | some d =>
    match hi : File.slot d,ok : s.file.copy false (.mem a w) x with
    | some i,some f =>
      if allow : s.available c = true ∧ File.allocated i w then some ⟨s.set f,by
        intro b j n t m _ r
        obtain ⟨z,step,rel⟩ := r.rel.copy ok
        obtain ⟨p,addr,holds,_⟩ := r.rel.pointer hp
        have loc := slot_addr holds hi
        have st : ∃ v, m.core.store (b.addr i) w v = .ok z := by
          subst p
          change m.core.pair .mov (.mem a w) x = _ at step
          unfold State.pair at step
          dsimp only [Operand.width] at step
          cases val : m.core.source w x <;> rw [val] at step <;> try contradiction
          delta State.write at step
          simp only [addr,bind,Except.bind] at step
          exact ⟨_,step⟩
        obtain ⟨v,hv⟩ := st
        exact ⟨z,step,rel,r.safe.keep (stored hv) (r.safe.geo.privateCell r.rel.layout allow.2),
          r.other allow.1 _,noFlag _ _⟩⟩
      else none
    | _,_ => none

def pop (s : Frame) (c : Context) (i : Nat) : Option (Transition c s .pop [.reg i 64]) :=
  ordinary s c _ _ (s.file.pop i) (fun r e => r.pop e)
    (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)

def moveSP (f : File) (sp : Int) : File :=
  {f with sp,flags := .unknown,cells := f.cells.filter fun cell => sp ≤ cell.addr}

theorem move_ok (r : Rel b j n f m) (sp : Int) (g : Flags) :
    Rel b j n (moveSP f sp) {m with core := State.put {m.core with flags := g} GP.rsp (ptr b.sp sp)} := by
  refine {r with gp := ?_,flags := unknown _ _,mem := {r.mem with cells := ?_}}
  · intro i
    change ∃ v, (m.core.regs.write GP.rsp 64 (ptr b.sp sp)).value i = some v ∧ _
    by_cases same : GP.rsp = i
    · subst i; exact ⟨_,Regs.write64 ..,Nat.mod_eq_of_lt (ptr_lt ..)⟩
    · rw [Regs.write_other _ same]
      have ne : i.val ≠ 4 := fun h => same (Fin.ext h.symm)
      simp only [File.gp,moveSP,Nat.beq_eq_true_eq,ne,ite_false]
      simpa only [File.gp,Nat.beq_eq_true_eq,ne,ite_false] using r.gp i
  · exact fun cell mem => r.mem.cells _ (List.mem_filter.mp mem).1

theorem push_reg (r : Rel b j n f m) (a : GP) (read : m.core.regs.read a = some x) :
    m.core.single .push (.reg a.val 64) =
      (m.core.put GP.rsp (ptr b.sp (f.sp-8))).store (ptr b.sp (f.sp-8)) 64 x := by
  have src : m.core.source 64 (.reg a.val 64) = .ok x := by
    change (State.index a.val >>= fun reg => m.core.gp reg 64) = _
    simp only [State.index,dite_eq_left a.isLt,Fin.eta,bind,Except.bind,State.gp,read]; rfl
  have loc : Word.wrap 64 (↑(ptr b.sp f.sp) - 8) = ptr b.sp (f.sp-8) := by
    rw [Int.sub_eq_add_neg,ptr_add]; rfl
  delta State.single
  simp only [src,State.push,State.gp,r.sp,need,bind,Except.bind,loc]

-- A padding push writes a real qword but carries no value to be restored.
-- Keep saved registers in the ordinary spill model; the padding slot can
-- be anywhere in the reservation and must be disjoint from all live data.
def push (s : Frame) (c : Context) (i : Nat) : Option (Recorded c s .push [.reg i 64]) :=
  let sp := s.file.sp-8
  let mark := min s.probed sp
  if ok : i < 16 ∧ s.available c = true ∧ Within c.lo sp 8 ∧
      s.probed - s.file.sp ≠ Probe.page ∧ s.probed - sp ≤ Probe.page then
    if pad : sp < -4096 ∧ s.file.gp i = .unknown ∧ Clear s.file.cells sp 8 ∧
        (s.file.jump.all fun j => s.file.sp ≤ j.buffer || j.buffer+256 ≤ sp) = true then
      some ⟨{s.set (moveSP s.file sp) with probed := mark},by
        intro b j n t m _ r
        obtain ⟨hi,avail,span,due,_⟩ := ok
        obtain ⟨x,read,_⟩ := r.rel.reg ⟨i,hi⟩
        obtain ⟨mem,st,_⟩ := write_bytes (r.safe.stack _ _ span (.inr rfl)) x
        have moved := move_ok r.rel sp m.core.flags
        have free : Clear (moveSP s.file sp).cells sp 8 := List.all_eq_true.mpr fun cell h =>
          List.all_eq_true.mp pad.2.2.1 cell (List.mem_filter.mp h).1
        obtain ⟨safe,bytes⟩ := preserve r.safe moved.mem span free st
        let z := {m.core.put GP.rsp (ptr b.sp sp) with mem}
        refine ⟨z,?_,⟨{moved with mem := bytes},safe,r.other avail mem,noFlag _ _⟩,.push due read st⟩
        change m.core.single .push (.reg i 64) = _
        rw [push_reg r.rel ⟨i,hi⟩ read]
        dsimp only [sp] at st
        simp only [State.store,State.put,show 64/8 = 8 by decide,st]; rfl⟩
    else
      match eq : s.file.push i with
      | none => none
      | some f =>
        if same : f.sp = sp then some ⟨{s.set f with probed := mark},by
          intro b j n t m _ r
          obtain ⟨hi,avail,span,due,_⟩ := ok
          let a : GP := ⟨i,hi⟩
          obtain ⟨z,step,rel⟩ := r.rel.push a eq
          obtain ⟨x,read,_⟩ := r.rel.reg a
          refine ⟨z,step,?_⟩
          rw [push_reg r.rel a read] at step
          have st := stored step
          refine ⟨⟨rel,r.safe.keep st (r.safe.geo.privateStack span),r.other avail _,noFlag _ _⟩,?_⟩
          change ProbeAction _ _ _ _ _ _ _ mark f.sp
          rw [same]
          exact .push due read st⟩
        else none
  else none

def stackOp (sub : Bool) := if sub then Mnemonic.sub else Mnemonic.add

def adjust (s : Frame) (c : Context) (sub : Bool) (x w : Nat) :
    Option (Transition c s (stackOp sub) [.reg 4 64,.imm x w]) :=
  let k := Word.signed w x
  let sp := s.file.sp + if sub then -k else k
  if ok : 0 ≤ k ∧ (sub = true → k ≤ Probe.page) ∧ s.probed - sp ≤ Probe.page ∧
      s.probed - s.file.sp ≠ Probe.page ∧ c.lo ≤ sp ∧ sp ≤ 0 ∧
      (s.file.jump.all fun j => sp ≤ j.buffer) = true ∧ s.available c = true then
    some ⟨s.set (moveSP s.file sp),by
      intro b j n t m _ r
      let p := ptr b.sp s.file.sp
      have read : m.core.read (.reg 4 64) = .ok p := by
        change need .undefinedValue (m.core.regs.read GP.rsp) = _
        rw [r.rel.sp]; rfl
      let g := Flags.arithmetic sub 64 p (Word.sext w 64 x) false
      have eq : g.1 = ptr b.sp sp := adjust_value b.sp s.file.sp k sub
      refine ⟨_,?_,move_ok r.rel sp g.2,r.safe,r.pending,noFlag _ _⟩
      have step : bin m.core sub (.reg 4 64) (.imm x w) =
          .ok (State.put {m.core with flags := g.2} GP.rsp (ptr b.sp sp)) := by
        rw [← eq,bin,read]; rfl
      cases sub <;> exact step⟩
  else none

def touch (s : Frame) (c : Context) (a : Address) (w : Nat) :
    Option (Recorded c s .mov [.mem a 64,.imm 0 w]) :=
  if ok : s.file.pointer a = some (.stack s.file.sp) ∧ Within c.lo s.file.sp 8 ∧
      Clear s.file.cells s.file.sp 8 ∧ s.file.jump.isNone = true ∧ s.available c = true ∧
      Word.sext w 64 0 = 0 then
    some ⟨{s with probed := min s.probed s.file.sp},by
      intro b j n t m _ r
      obtain ⟨dest,span,clear,_,available,zero⟩ := ok
      obtain ⟨p,addr,holds,_⟩ := r.rel.pointer dest
      have pos : p = ptr b.sp s.file.sp := holds
      subst p
      obtain ⟨out,st,_⟩ := write_bytes (r.safe.stack _ _ span (.inr rfl)) 0
      obtain ⟨safe,mem⟩ := preserve r.safe r.rel.mem span clear st
      refine ⟨{m.core with mem := out},?_,⟨{r.rel with mem},safe,r.other available out,r.flags⟩,
        .touch addr st⟩
      change m.core.pair .mov (.mem a 64) (.imm 0 w) = _
      delta State.pair State.write State.source
      simp only [Operand.width,zero,addr,bind,Except.bind,
        State.store,show 64/8 = 8 by decide,st]; rfl⟩
  else none

theorem reg64 (r : Rel b j n f m) (h : i < 16) (d : f.gp i = .stack p) :
    m.core.read (.reg i 64) = .ok (ptr b.sp p) := by
  obtain ⟨v,get,den,_⟩ := r.reg ⟨i,h⟩
  change Holds b v (f.gp i) at den
  rw [d] at den
  rw [show v = _ from (den : v = _)] at get
  delta State.read
  simp only [State.gp,State.index,dite_eq_left h,bind,Except.bind,get]; rfl

def limitReg (s : Frame) (c : Context) (i x w : Nat) :
    Option (Transition c s .sub [.reg i 64,.imm x w]) :=
  match hp : s.file.gp i with
  | .stack p =>
    let dest := p + -Word.signed w x
    if ok : i < 16 ∧ i ≠ 4 ∧ c.lo ≤ dest ∧ dest ≤ 0 then
      some ⟨s.set ({s.file with flags := .unknown} |>.set i (.stack dest)),by
        intro b j n t m _ r
        let g := Flags.arithmetic true 64 (ptr b.sp p) (Word.sext w 64 x) false
        have eq : g.1 = ptr b.sp dest := adjust_value b.sp p (Word.signed w x) true
        let a : GP := ⟨i,ok.1⟩
        have den : Holds b g.1.toUInt64.toNat (.stack dest) := by
          rw [eq]; exact Nat.mod_eq_of_lt (ptr_lt ..)
        refine ⟨_,?_,(r.rel.withFlags (unknown _ g.2)).set a ok.2.1 (Regs.write64 ..) den,
          r.safe,r.pending,noFlag _ _⟩
        change bin m.core true (.reg i 64) (.imm x w) = _
        rw [bin,reg64 r.rel ok.1 hp]
        delta State.write
        simp only [State.index,dite_eq_left ok.1,bind,Except.bind]; rfl⟩
    else none
  | _ => none

def stackCmp (s : Frame) (c : Context) (i : Nat) :
    Option (Transition c s .cmp [.reg 4 64,.reg i 64]) :=
  match hp : s.file.gp i with
  | .stack p =>
    if ok : i < 16 ∧ c.lo ≤ p ∧ p ≤ 0 ∧ c.lo ≤ s.file.sp ∧ s.file.sp ≤ 0 then
      some ⟨s.special {s.file with flags := .unknown} 2 (.lit (decide (s.file.sp = p)).toNat),by
        intro b j n t m _ r
        let g := (Flags.arithmetic true 64 (ptr b.sp s.file.sp) (ptr b.sp p) false).2
        refine ⟨_,?_,r.rel.withFlags (unknown _ g),r.safe,r.pending,?_⟩
        · change cmp m.core false (.reg 4 64) (.reg i 64) = _
          rw [cmp,reg64 r.rel (by decide : 4 < 16) rfl]
          have src : m.core.source 64 (.reg i 64) = _ := reg64 r.rel ok.1 hp
          rw [Operand.width,src]; rfl
        · intro k x tag
          cases Option.some.inj tag
          have z : g.zf = _ := cmp_zero (by decide : 0 < 64) (ptr_lt ..) (ptr_lt ..)
          change g.zf.map Bool.toNat = _
          rw [z,Option.map_some,Expr.eval]
          have eq : (ptr b.sp s.file.sp = ptr b.sp p) ↔ s.file.sp = p :=
            ⟨r.safe.geo.distinct _ _ ok.2.2.2.1 ok.2.2.2.2 ok.2.1 ok.2.2.1,congrArg _⟩
          simp only [eq]⟩
    else none
  | _ => none

end Oath.X64.LLVM.Loops
