import Oath.X64.LLVM.Return

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Transfer)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {f : File} {m : Machine} {a : ABI} {s : Replay.State}
  {os : List Operand} {edge : Edge} {t : Transfer}

def Mapped (b : World) (h : Host) (a : ABI) (s : Replay.State) : Node File → Prop
  | .run u => Related b u s
  | .stop ans => s.done = true ∧ Returned b h a s.cpu (ans.eval b.arg)

def Advances (b : World) (h : Host) (a : ABI) (s : Replay.State) (l : Line)
    (e : Effect Plan) (node : Node File) :=
  ∃ p, e = .ok p ∧ Scalar p ∧ ∃ u,
    Replay.finish b.image h l {s with
      cpu := commit (b.arg.reply s.serial) p,serial := s.serial+Replay.count p} = some u ∧
    u.serial = s.serial+Replay.count p ∧ Mapped b h a u node

def Routes (b : World) (c : Option Continuation) (n : Nat) (t : Transfer) (e : Effect Plan) :=
  ∃ u, t.move.pick b.arg = .run u ∧ Plans b c n u e

theorem Rel.branch (r : Rel b c n f m) (ok : Target.jump f edge os cc = some t) :
    Routes b c n t (dispatched m vex (match cc with | none => .jmp | some k => .jcc k) os) := by
  obtain ⟨p,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rfl,rfl⟩ := relative hit
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp rest
  cases cc with
  | none =>
    cases go
    refine ⟨_,rfl,integer ⟨_,?_,r.atPC _⟩⟩
    unfold State.dispatch State.single State.target
    simp only [r.pc,bind,pure,Except.bind,Except.pure]
  | some k =>
    obtain ⟨v,test,pick⟩ := select_branch r.flags go
    refine ⟨_,pick,integer ?_⟩
    cases v
    · unfold State.dispatch State.single
      dsimp only
      rw [State.condition,test]
      exact ⟨_,rfl,r⟩
    · refine ⟨_,?_,r.atPC _⟩
      unfold State.dispatch State.single State.target
      simp only [State.condition,test,need,bind,Except.bind,ite_true,pure,Except.pure,r.pc]

theorem Rel.ordinary (r : Rel b c n f m) (ok : Transfer.go <$> f.compute op os = some t) :
    Routes b c n t (dispatched m vex op os) := by
  obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨_,rfl,r.compute run⟩

theorem Rel.route (r : Rel b c n f m) (other : op ≠ Mnemonic.call)
    (ok : Target.route b.image f edge os op = some t) :
    Routes b c n t (dispatched m vex op os) := by
  cases op <;> try contradiction
  case jmp => exact r.branch (cc := none) ok
  case jcc k => exact r.branch (cc := some k) ok
  case cmov k =>
    match os with
    | [d,z] =>
      obtain ⟨u,pick,run⟩ := r.cmov (cc := k) (d := d) (a := z) ok
      exact ⟨u,pick,integer run⟩
    | [] | [_] | _::_::_::_ => contradiction
  all_goals exact r.ordinary ok

theorem Rel.transfer (host : BoundHost b h) (live : s.done = false)
    (r : Rel b s.saved s.serial f m) (l : Line) (pc : f.pc = l.pc+l.inst.length)
    (small : f.pc < 2^64)
    (ok : Target.route b.image f l.edge l.inst.operation.operands l.inst.operation.name = some t) :
    Advances b h a s l (dispatched m l.inst.fields.head.vex l.inst.operation.name
      l.inst.operation.operands) (t.move.pick b.arg) := by
  by_cases calls : l.inst.calls = true
  · have call : l.inst.operation.name = .call := by
      unfold Inst.calls at calls
      cases eq : l.inst.operation.name <;> rw [eq] at calls <;> first | rfl | contradiction
    rw [call] at ok
    unfold Target.route at ok
    dsimp only at ok
    obtain ⟨u,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨z,run,reply⟩ := Rel.call (s := {s with cpu := m}) host live r l pc small hit
    unfold dispatched
    rw [call,run]
    refine ⟨_,rfl,trivial,?_⟩
    simp only [Replay.finish,calls,ite_true,commit,Replay.count,Nat.add_zero]
    exact reply
  · have no := Bool.eq_false_iff.mpr calls
    have call : l.inst.operation.name ≠ .call := by
      intro eq
      exact calls (by rw [Inst.calls,eq])
    have ret : Target.isReturn l.inst.operation.name = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      rw [Target.is_return yes] at ok
      contradiction
    obtain ⟨u,pick,p,run,scalar,rel⟩ := r.route (vex := l.inst.fields.head.vex) call ok
    rw [pick]
    refine ⟨p,run,scalar,?_⟩
    simp only [Replay.finish,no,Bool.false_eq_true,ite_false,ret]
    have index : Arch.serial s.serial p = s.serial + Replay.count p := by cases p <;> rfl
    rw [index] at rel
    exact ⟨_,rfl,rfl,rfl,rel⟩

theorem Rel.execute (host : BoundHost b h) (live : s.done = false)
    (r : Rel b s.saved s.serial f s.cpu) (l : Line) (here : f.pc = l.pc)
    (small : l.pc+l.inst.length < 2^64) (ok : Target.execute b.image a f l = some mv) :
    Advances b h a s l (s.cpu.exec l.inst) (mv.pick b.arg) := by
  let m := {s.cpu with core := {s.cpu.core with pc := l.pc+l.inst.length}}
  have next : s.cpu.exec l.inst =
      dispatched m l.inst.fields.head.vex l.inst.operation.name l.inst.operation.operands := by
    unfold Machine.exec dispatched
    rw [State.exec,r.pc,here,ite_eq_left small]
    rfl
  rw [next]
  have step := r.atPC (l.pc+l.inst.length)
  unfold Target.execute at ok
  split at ok
  · next valid =>
    obtain ⟨ret,empty⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ans,report,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨done,out⟩ := step.ret host (Target.observed (s := {f with pc := l.pc+l.inst.length})
      (a := a) (ans := ans) report b.arg)
    have calls : l.inst.calls = false := by rw [Inst.calls,Target.is_return ret]
    rw [Target.is_return ret,List.isEmpty_iff.mp empty]
    unfold dispatched State.dispatch
    dsimp only
    rw [done]
    refine ⟨_,rfl,trivial,?_⟩
    rw [Replay.finish,ite_eq_right (by rw [calls]; decide),ret]
    exact ⟨_,rfl,rfl,rfl,out⟩
  · obtain ⟨t,op,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact step.transfer host live l rfl small op

-- A successful symbolic issue at *any* related live state actually
-- fetches, issues and steps in the installed Machine. The serial number
-- increases only at an arithmetic production.
theorem issue (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (rel : Related b f s) (hit : Target.issue b.image a f = some mv) :
    ∃ l ∈ b.image.lines, s.cpu.core.pc = l.pc ∧ s.cpu.core.mem.fetch l.pc = some l.inst ∧
      Advances b h a s l s.cpu.issue (mv.pick b.arg) := by
  obtain ⟨live,r⟩ := rel
  obtain ⟨i,e,fetch,_,small,_,member,step⟩ := Target.installed file hit r.mem.text
  refine ⟨_,member,r.pc,fetch,?_⟩
  rw [Machine.issue,ite_eq_left r.mx,r.pc,fetch]
  exact r.execute host live _ rfl small step

end Oath.X64.LLVM.Arch
