import Oath.X64.LLVM.Calls.Services

namespace Oath.X64.LLVM.Calls
open Arch
open Loops (Same withArgs Safe Window ProbeAction)
open Oath.X64.LLVM.Target (File Image)
open Replay (Host)
set_option backward.match.sparseCases false

abbrev Frame.sp (f : Frame) := f.bank.file.sp
abbrev Frame.pc (f : Frame) := f.bank.file.pc
def Frame.atPC (f : Frame) (pc : Nat) := {f with bank := f.bank.atPC pc}
def Run.atPC (s : Run) (pc : Nat) := {s with state := {s.state with cpu := advance s.state.cpu pc}}

def after (f : Frame) : Node Frame → Frame
  | .run g => g
  | .stop _ => f

def Post (b : World) (h : Host) (a : ABI) (f : Frame) (t : Run) : Node Frame → Prop
  | .run g => Live b g t
  | .stop ans => t.state.done = true ∧ Safe b (-4096) t.state.cpu.core.mem ∧
      f.bank.log.Valid b.arg ∧ Returned b h a t.state.cpu (ans.eval b.arg)

def Covers (e : Image) (a : ABI) (f : Frame) (ev : Event) (op : Mnemonic)
    (os : List Operand) (act : Act) (us : List (Node Frame)) :=
  ∀ {b h s}, b.image = e → Loaded b → BoundHost b h → Live b f s →
    ∃ p, act s.state.cpu = .ok p ∧ ∀ z, p.Next z → ∃ t, finish e h s z ev = some t ∧
      ∃ u ∈ us, ∃ σ, Same f.bank.fresh b.arg σ ∧ f.bank.fresh ≤ (after f u).bank.fresh ∧
        Post (withArgs b σ) h a f t u ∧
        ProbeAction b.sp s.state.cpu.core t.state.cpu.core.mem f.mark f.sp op os
          (after f u).mark (after f u).sp

abbrev Turn (e : Image) (a : ABI) (f : Frame) (ev : Event) (op : Mnemonic)
    (os : List Operand) (act : Act) := {us : List (Node Frame) // Covers e a f ev op os act us}

def Ready (f : Frame) := f.mark-f.sp ≠ Probe.page
instance (f) : Decidable (Ready f) := by unfold Ready; infer_instance

theorem reflSame (ρ : Inputs) (n) : Same n ρ ρ := ⟨rfl,fun _ _ => rfl⟩

def emit (e : Image) (a : ABI) (f : Frame) (op : Mnemonic) (os : List Operand)
    (act : Act) (t : Transition e f.bank act) : Option (Turn e a f .plain op os act) :=
  if ok : Ready f ∧ clean f.bank.fresh f.levels = true then
    some ⟨[.run {f with bank := t.val}],by
      intro b h s image loaded _ v
      obtain ⟨p,op,next⟩ := t.property.2 image loaded v.valid
      refine ⟨p,op,?_⟩
      intro z reply
      obtain ⟨σ,same,valid⟩ := next z reply
      exact ⟨_,rfl,_,.head _,σ,same,t.property.1,
        ⟨v.active,v.serial,valid,v.spine.fresh same ok.2⟩,.keep ok.1⟩⟩
  else none

def Frame.tail (f : Frame) (op : Mnemonic) : Frame :=
  match op,f.levels with
  | .jmp,l::ls =>
    if f.sp = l.caller.sp-8 ∧ stable f.bank.file l.caller = true then
      {f with levels := {l with tails := l.tails+1}::ls,trace := .enter f.bank.file::f.trace}
    else f
  | _,_ => f

theorem tail_ok {f : Frame} (sp : Spine b f.levels rs) (op) :
    Spine b (f.tail op).levels rs := by
  unfold Frame.tail
  split
  · next l ls _ eq =>
    split
    · rw [eq] at sp
      cases sp with
      | push v w => exact .push v w
    · exact sp
  · exact sp

def intOp (e : Image) (a : ABI) (f : Frame) (vex : Bool) (op : Mnemonic) (os : List Operand) :
    Option (Turn e a f .plain op os (basic vex op os)) := do
  let r ← Loops.compute (localFrame f.bank f.mark) (context f.bank) op os
  let g := {f.tail op with bank := f.bank.forget r.val.file,mark := r.val.probed}
  return ⟨[.run g],by
    intro b h s _ _ _ v
    obtain ⟨z,run,holds,probe⟩ := r.property v.valid.env.1 (v.valid.localFrame _)
    refine ⟨.exact {s.state.cpu with core := z},by rw [basic,dispatched,run],?_⟩
    rintro u (hu : u = _)
    subst u
    exact ⟨_,rfl,_,.head _,_,reflSame ..,Nat.le_refl _,⟨v.active,v.serial,
      v.valid.forget holds.rel holds.safe,tail_ok v.spine op⟩,probe⟩⟩

def Log.assumeBit (l : Log) (x : Expr) (b : Bool) :=
  {l with facts := Loops.condition (Loops.norm x) b :: l.facts}

theorem Log.assumed {l : Log} {x : Expr} (v : l.Valid ρ) (bit : decide (x.eval ρ = 1) = b) :
    (l.assumeBit x b).Valid ρ := by
  refine ⟨?_,v.2⟩
  intro y mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact (Loops.cond_iff ..).mpr bit
  · exact v.1 _ old

def Frame.assumeBit (f : Frame) (x : Expr) (b : Bool) :=
  {f with bank := {f.bank with log := f.bank.log.assumeBit x b}}

-- A zero upper bound (e.g. after 32 logical shifts) proves the last
-- recursive call takes its base case, without restricting the inputs.
def knownBit : Expr → Option Bool
  | .bin .eq _ x (.lit 0) => if x.top = 0 then some true else none
  | _ => none

theorem bit_ok (hit : knownBit x = some v) (ρ : Inputs) : decide (x.eval ρ = 1) = v := by
  unfold knownBit at hit
  split at hit <;> try contradiction
  rename_i w a
  split at hit <;> try contradiction
  rename_i h
  cases hit
  have zero := Nat.eq_zero_of_le_zero (Nat.le_trans (a.bounded ρ) (Nat.le_of_eq h))
  rw [Expr.eval,Op.run,zero]; rfl

def sided (e : Image) (a : ABI) (f : Frame) (vex : Bool) (op : Mnemonic) (os : List Operand)
    (x : Expr) (bit : Bool) :
    Option {us : List (Node Frame) // ∀ {b h s}, b.image = e → Loaded b → BoundHost b h →
      Live b f s → decide (x.eval b.arg = 1) = bit →
      ∃ p, basic vex op os s.state.cpu = .ok p ∧ ∀ z, p.Next z →
        ∃ t, finish e h s z .plain = some t ∧ ∃ u ∈ us, ∃ σ,
          Same f.bank.fresh b.arg σ ∧ f.bank.fresh ≤ (after f u).bank.fresh ∧
          Post (withArgs b σ) h a f t u ∧ ProbeAction b.sp s.state.cpu.core t.state.cpu.core.mem
            f.mark f.sp op os (after f u).mark (after f u).sp} := do
  let r ← Loops.compute (localFrame f.bank f.mark) (context (f.assumeBit x bit).bank) op os
  let g := {f.assumeBit x bit with
    bank := ((f.assumeBit x bit).bank.forget r.val.file),mark := r.val.probed}
  return ⟨[.run g],by
    intro b h s _ _ _ v eq
    have t : Valid b s.state.saved (f.assumeBit x bit).bank s.state.cpu :=
      {v.valid with env := Log.assumed v.valid.env eq}
    obtain ⟨z,run,holds,probe⟩ := r.property t.env.1 (t.localFrame _)
    refine ⟨.exact {s.state.cpu with core := z},by rw [basic,dispatched,run],?_⟩
    rintro u (hu : u = _)
    subst u
    exact ⟨_,rfl,_,.head _,_,reflSame ..,Nat.le_refl _,⟨v.active,v.serial,
      t.forget holds.rel holds.safe,v.spine⟩,probe⟩⟩

def fork (e : Image) (a : ABI) (f : Frame) (vex : Bool) (cc : Nat) (op : Mnemonic)
    (os : List Operand) : Option (Turn e a f .plain op os (basic vex op os)) := do
  let x ← f.bank.file.flags.predicate (cc/2)
  let one := sided e a f vex op os x
  if hit : knownBit x = some true then
    let t ← one true
    return ⟨t.val,fun i l h v => t.property i l h v (bit_ok hit _)⟩
  let y ← one true
  let n ← one false
  return ⟨y.val ++ n.val,by
    intro b h s i l host v
    cases bit : decide (x.eval b.arg = 1)
    · obtain ⟨p,run,post⟩ := n.property i l host v bit
      refine ⟨p,run,fun z hz => ?_⟩
      obtain ⟨t,reply,u,mem,rest⟩ := post z hz
      exact ⟨t,reply,u,List.mem_append_right _ mem,rest⟩
    · obtain ⟨p,run,post⟩ := y.property i l host v bit
      refine ⟨p,run,fun z hz => ?_⟩
      obtain ⟨t,reply,u,mem,rest⟩ := post z hz
      exact ⟨t,reply,u,List.mem_append_left _ mem,rest⟩⟩

-- After returning from a non-trapping helper LLVM may compare the
-- published jump buffer against the saved pointer before restoring it.
def pointerCmp (e : Image) (q : Bank) (vex : Bool) (d a : Operand) :
    Option (Transition e q (basic vex .cmp [d,a])) := do
  let y ← (q.file.read d.width d).attach
  if h : Target.operands d a = true ∧ fixed y.val = true ∧ q.file.read d.width a = some y.val then
    return exactOp e q _ (q.forget {q.file with flags := .zero d.width (.lit 0)}) rfl (by
      intro b j m _ _ v
      obtain ⟨dst,src,pos,_⟩ := args_ok h.1
      obtain ⟨x,read,hx,lt⟩ := v.rel.loc dst y.property
      obtain ⟨z,get,hz,sz⟩ := v.rel.src src h.2.2
      cases unique hx hz h.2.1
      let flags := (Flags.arithmetic true d.width x x false).2
      have step : m.core.dispatch .cmp [d,a] = .ok {m.core with flags} := by
        change cmp m.core false d a = _
        rw [cmp,read,get]; rfl
      exact ⟨{m with core := {m.core with flags}},by rw [basic,dispatched,step],v.forget
        (v.rel.withFlags (zero_ok (by unfold flags; rw [cmp_zero pos lt sz,decide_eq_true rfl]; rfl))) v.safe⟩)
  else none

end Oath.X64.LLVM.Calls
