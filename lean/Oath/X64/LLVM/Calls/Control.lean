import Oath.X64.LLVM.Calls.Turn

namespace Oath.X64.LLVM.Calls
open Arch
open Oath.X64.LLVM.Target (File Image)
set_option backward.match.sparseCases false

def enter (e : Image) (a : ABI) (f : Frame) (vex : Bool) (x w : Nat) :
    Option (Turn e a f .enter .call [.rel x w] (basic vex .call [.rel x w])) := do
  let g ← (push f.bank.file x w).attach
  if ok : Ready f then
    let r : Frame := {f with
      bank := f.bank.forget g.val,levels := ⟨f.bank.file,0⟩::f.levels,trace := .enter g.val::f.trace}
    return ⟨[.run r],by
      intro b h s _ _ _ v
      obtain ⟨z,run,good,valid⟩ := push_ok v.valid g.property
      refine ⟨.exact {s.state.cpu with core := z},by rw [basic,dispatched,run],?_⟩
      rintro u (hu : u = _)
      subst u
      refine ⟨⟨{s.state with cpu := {s.state.cpu with core := z}},s.state.cpu.core.regs::s.saves⟩,?_,_,.head _,_,reflSame ..,
        Nat.le_refl _,⟨v.active,v.serial,valid,.push (fun i _ => v.valid.rel.gp i) v.spine⟩,.keep ok⟩
      simp only [finish,v.valid.rel.sp,bind,Option.bind,good]; rfl⟩
  else none

def leave (e : Image) (a : ABI) (f : Frame) (vex : Bool) :
    Option (Turn e a f .leave .ret [] (basic vex .ret [])) := do
  if ok : Ready f then
    match eq : f.levels with
    | [] =>
      let ans ← (f.bank.file.report a).attach
      return ⟨[.stop ans.val],by
        intro b h s _ _ host v
        obtain ⟨ret,out⟩ := v.valid.rel.ret host (Target.observed ans.property b.arg)
        have step : s.state.cpu.core.dispatch .ret [] = .ok (Arch.ret b s.state.cpu).core := ret
        refine ⟨.exact (Arch.ret b s.state.cpu),by rw [basic,dispatched,step]; rfl,?_⟩
        rintro u (hu : u = _)
        subst u
        have sp := v.spine
        rw [eq] at sp
        have empty : s.saves = [] := by generalize s.saves = rs at sp ⊢; cases sp; rfl
        exact ⟨⟨{s.state with cpu := Arch.ret b s.state.cpu,done := true},[]⟩,
          by rw [finish,empty]; rfl,_,.head _,_,reflSame ..,Nat.le_refl _,
          ⟨rfl,v.valid.safe,v.valid.env,out⟩,.keep ok⟩⟩
    | l::ls =>
      let g ← (pop f.bank.file l.caller).attach
      let r := {f with
        bank := f.bank.forget g.val,levels := ls,
        trace := List.replicate (l.tails+1) (.leave f.bank.file) ++ f.trace}
      return ⟨[.run r],by
        intro b h s _ _ _ v
        have sp := v.spine
        rw [eq] at sp
        have parts : ∃ t ts, s.saves = t::ts ∧ Matches b l.caller t ∧ Spine b ls ts := by
          generalize s.saves = rs at sp ⊢
          cases sp with | push u w => exact ⟨_,_,rfl,u,w⟩
        obtain ⟨t,ts,saved,entry,tail⟩ := parts
        obtain ⟨z,run,kept,valid⟩ := pop_ok v.valid entry g.property
        refine ⟨.exact {s.state.cpu with core := z},by rw [basic,dispatched,run],?_⟩
        rintro u (hu : u = _)
        subst u
        refine ⟨⟨{s.state with cpu := {s.state.cpu with core := z}},ts⟩,?_,_,.head _,_,reflSame ..,
          Nat.le_refl _,⟨v.active,v.serial,valid,tail⟩,.keep ok⟩
        rw [finish,saved]; simp only [kept]; rfl⟩
  else none

def service (e : Image) (a : ABI) (f : Frame) (vex : Bool) (l : Line) (os : List Operand) :
    Option (Turn e a f (.service l) .call os (basic vex .call os)) := do
  let g ← (request e f.bank f.mark l.edge os).attach
  if ok : Ready f ∧ f.pc = l.pc+l.inst.length ∧ f.pc < 2^64 ∧ g.val.serial = 0 then
    let r := {f with bank := f.bank.forget g.val,levels := if unwinds e l.edge then [] else f.levels}
    return ⟨[.run r],by
      intro b h s image _ host v
      have req : request b.image f.bank f.mark l.edge os = some g.val := by rw [image]; exact g.property
      obtain ⟨z,run,t,reply,alive,rel,safe⟩ := request_ok host v.active v.serial v.valid l
        ok.2.1 ok.2.2.1 req
      rw [image] at reply
      have serial := rel.serial.symm.trans ok.2.2.2
      have post : Rel b t.saved 0 g.val t.cpu := by rw [← serial]; exact rel
      refine ⟨.exact {s.state.cpu with core := z},by rw [basic,dispatched,run],?_⟩
      rintro u (hu : u = _)
      subst u
      refine ⟨⟨t,if unwinds e l.edge then [] else s.saves⟩,by rw [finish,reply]; rfl,
        _,.head _,_,reflSame ..,Nat.le_refl _,⟨alive,serial,v.valid.forget post safe,?_⟩,.keep ok.1⟩
      dsimp only [r]
      split
      · exact .nil
      · exact v.spine⟩
  else none

-- LLVM can elide the publication when a helper cannot trap. Reuse
-- the restore rule for the redundant write of the existing parent.
-- The physical slot must already contain the parent, and all later
-- observations (including recovery) still read the actual cells.
def restore (e : Image) (q : Bank) (vex : Bool) (d : Address) (src : Operand) :
    Option (Transition e q (basic vex .mov [.mem d 64,src])) := do
  let j ← q.file.jump
  guard (q.file.pointer d = some (.tls 0x488) ∧ q.file.read 64 src = some .parent ∧
    q.file.lookup 0x488 64 = some .parent)
  let u := {q with file := {q.file with parent := .stack j.buffer}}
  let r ← Loops.spill (localFrame u 0) (context u) d 64 src
  return exactOp e q _ (q.forget r.val.file) rfl (by
    intro b c m _ _ v
    have t : Valid b c u m := {v with rel := {v.rel with pc := v.rel.pc}}
    obtain ⟨z,run,holds⟩ := r.property v.env.1 (t.localFrame _)
    exact ⟨{m with core := z},by rw [basic,dispatched,run],v.forget holds.rel holds.safe⟩)

def fallback (e : Image) (a : ABI) (f : Frame) (vex : Bool) :
    (op : Mnemonic) → (os : List Operand) → Option (Turn e a f .plain op os (basic vex op os))
  | .jcc cc,os => fork e a f vex cc (.jcc cc) os
  | .cmov cc,os => fork e a f vex cc (.cmov cc) os
  | .cmp,[d,z] => do emit e a f _ _ _ (← pointerCmp e f.bank vex d z)
  | .mov,[.mem d 64,src] => do emit e a f _ _ _ (← restore e f.bank vex d src)
  | _,_ => none

def control (e : Image) (a : ABI) (f : Frame) (vex : Bool) :
    (ev : Event) → (op : Mnemonic) → (os : List Operand) → Option (Turn e a f ev op os (basic vex op os))
  | .enter,.call,[.rel x w] => enter e a f vex x w
  | .leave,.ret,[] => leave e a f vex
  | .service l,.call,os => service e a f vex l os
  | .plain,op,os =>
    (do emit e a f _ _ _ (← numeric e f.bank vex op os)) <|>
      intOp e a f vex op os <|> fallback e a f vex op os
  | _,_,_ => none

def Decoded.act : Decoded → Act
  | .base i => basic i.fields.head.vex i.operation.name i.operation.operands
  | .double g => doubleOp g
  | .more _ op => fun m => op.exec m

def Decoded.op : Decoded → Mnemonic
  | .base i => i.operation.name
  | _ => .nop

def Decoded.operands : Decoded → List Operand
  | .base i => i.operation.operands
  | _ => []

def Decoded.calls : Decoded → Bool
  | .base i => i.calls
  | _ => false

def turn (e : Image) (a : ABI) (f : Frame) :
    (i : Decoded) → (ev : Event) → Option (Turn e a f ev i.op i.operands i.act)
  | .base i,ev => control e a f i.fields.head.vex ev i.operation.name i.operation.operands
  | .double g,.plain => do emit e a f _ _ _ (← double e f.bank g)
  | .more _ op,.plain => do emit e a f _ _ _ (← more e f.bank op)
  | _,_ => none

theorem Decoded.exec_ok (i : Decoded) (m : Machine) (small : m.core.pc+i.length < 2^64) :
    i.exec m = i.act (advance m (m.core.pc+i.length)) := by
  cases i with
  | base i =>
    change m.core.pc+i.length < 2^64 at small
    rw [Decoded.exec,Machine.exec,State.exec,ite_eq_left small]; rfl
  | double g =>
    change m.core.pc+(Fields.codec.write g).length < 2^64 at small
    simp only [Decoded.exec,Machine.execSD,ite_eq_right (Nat.not_le_of_lt small)]
    rfl
  | more n op => exact ite_eq_left small

end Oath.X64.LLVM.Calls
