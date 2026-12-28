import Oath.BIR.Generic.SafetyResize

/- The same local simulation covers scalar and memory operations. A
   backing-field read is only a reference. A buffer owner must move; a
   second location cannot gain ownership through a non-consuming read. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def Container.copyable (k : Container) := k matches .seq _

def memoryAssign (a : Abstract) (z : Interval) : Action → Option Abstract
  | .fill d n src width => do
    let _ ← a.operand ⟨width,false⟩ src
    if n < 2^64 ∧ (Interval.mk n n).within z then
      some (replace a (.reg d) ⟨.seq ⟨width,.owned n⟩,z⟩)
    else none
  | .empty d (.word width) =>
    if (Interval.mk 0 0).within z then some (replace a (.reg d) ⟨.buf width false,z⟩) else none
  | .resize op => resize a z op
  | .copy d x take => do
    let b ← a.objects x
    if b.kind.movable ∧ (take = true ∨ b.kind.copyable) ∧ b.length.within z then
      some (moveObject a d x take {b with length := z})
    else none
  | .length d slot (some shape) => do
    let i ← a.object slot (.seq shape)
    if i.within z then some (readLength a d slot z) else none
  | .bufLen d slot (.word width) shared => do
    let i ← a.object slot (.buf width shared)
    if i.within z then some (readLength a d slot z) else none
  | .bufField d slot (.word width) shared => do
    let _ ← a.object slot (.buf width shared)
    return forget a (.reg d)
  | .drop slot => some (forget a (.slot slot))
  | _ => none

def memoryTransfer (a : Abstract) (act : Action) (z : Interval) (selected : Bool) : Option Abstract :=
  match act with
  | .guard (.load r s ix t) mode => access a (.seq t) s ix r true mode z selected
  | .guard (.store s ix r t) mode => access a (.seq t) s ix r false mode z selected
  | .guard (.bufGet r s ix w u) mode => access a (.buf w u) s ix r true mode z selected
  | .guard (.bufSet s ix r w u) mode => access a (.buf w u) s ix r false mode z selected
  | .guard (.bufPop d s w) mode => pop a d s w mode z selected
  | _ => if selected then none else memoryAssign a z act

def transfer (a : Abstract) (act : Action) (z : Interval) (selected : Bool) : Option Abstract :=
  match scalarTransfer a act z selected with
  | some b => some b
  | none => do
    let b ← memoryTransfer a act z selected
    if z.lo ≤ z.hi ∧ z.hi < 2^64 ∧ b.differences.length ≤ 1024 then some b else none

variable {s : State} {w : World} {ins : Instruction} {a b : Abstract} {z : Interval}

theorem memoryAssign_sound (sat : Satisfies a s w.memory)
    (ok : memoryAssign a z ins.action = some b) (p : Code) : Follows p w s ins b := by
  unfold memoryAssign at ok
  split at ok
  · next d n src width act =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next allow =>
      cases rest
      obtain ⟨_,_,small,value⟩ := sat.operand get
      change operand s width src = _ at value
      have good := replace_sound (x := .reg d) (b := ⟨.seq ⟨width,.owned n⟩,z⟩)
        (v := .owned width n (fun _ => raw w.memory s (.reg src))) sat
        (.owned allow.1 (fun _ _ => small)) (Interval.weaken ⟨Nat.le_refl _,Nat.le_refl _⟩ allow.2)
      exact .inl ⟨_,_,by simp [execute,act,initializer,guard,allow.1,value],post_write good⟩
    · contradiction
  · next d width act =>
    split at ok
    · next allow =>
      cases ok
      have good := replace_sound (x := .reg d) (b := ⟨.buf width false,z⟩)
        (v := .buffer (.word width) 0 (fun _ => .other [])) sat
        (.buffer (by decide) (fun _ bad => nomatch bad))
        (Interval.weaken ⟨Nat.le_refl _,Nat.le_refl _⟩ allow)
      exact .inl ⟨_,_,by simp only [execute,act],post_write good⟩
    · contradiction
  · next _ act => exact resize_sound sat act ok p
  · next d x take act =>
    obtain ⟨obj,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next allow =>
      cases rest
      obtain ⟨v,read,good⟩ := move_sound sat get allow.1 allow.2.2 d take
      exact .inl ⟨_,_,by simp only [execute,act,read],post_write good⟩
    · contradiction
  · next d slot shape act =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next sub =>
      cases rest
      obtain ⟨_,live,size,_⟩ := sat.sequence (object_hit get)
      have good := length_sound sat (object_hit get) sub d
      exact .inl ⟨_,_,by simp only [execute,act,live,size,write],post_write good⟩
    · contradiction
  · next d slot width shared act =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next sub =>
      cases rest
      obtain ⟨_,live,size,_⟩ := sat.buffer (object_hit get)
      have good := length_sound sat (object_hit get) sub d
      exact .inl ⟨_,_,by simp only [execute,act,live,size,write],post_write good⟩
    · contradiction
  · next d slot width shared act =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases rest
    obtain ⟨_,live,_⟩ := sat.buffer (object_hit get)
    exact .inl ⟨_,_,by simp only [execute,act,live],
      post_write (forget_sound sat (.reg d) (.bufferRef slot (.word width)))⟩
  · next slot act =>
    cases ok
    exact .inl ⟨release s slot,w.memory,by simp only [execute,act],rfl,rfl,release_sound sat slot⟩
  · contradiction

theorem memoryTransfer_sound (sat : Satisfies a s w.memory)
    (ok : memoryTransfer a ins.action z selected = some b) (p : Code) :
    Discharged selected ins.action s w.memory ∧ Follows p w s ins b := by
  unfold memoryTransfer at ok
  split at ok
  · next r slot ix t mode act =>
    exact access_sound (k := .seq t) (slot := slot) (ix := ix) (r := r)
      (load := true) (mode := mode) sat act ok p
  · next slot ix r t mode act =>
    exact access_sound (k := .seq t) (slot := slot) (ix := ix) (r := r)
      (load := false) (mode := mode) sat act ok p
  · next r slot ix width shared mode act =>
    exact access_sound (k := .buf width shared) (slot := slot) (ix := ix) (r := r)
      (load := true) (mode := mode) sat act ok p
  · next slot ix r width shared mode act =>
    exact access_sound (k := .buf width shared) (slot := slot) (ix := ix) (r := r)
      (load := false) (mode := mode) sat act ok p
  · next _ _ _ _ act => exact pop_sound sat act ok p
  · split at ok
    · contradiction
    · next no => exact ⟨fun yes => False.elim (no yes),memoryAssign_sound sat ok p⟩

theorem transfer_sound (sat : Satisfies a s w.memory) (hit : fetch p (point s) = some ins)
    (ok : transfer a ins.action z selected = some b) :
    Discharged selected ins.action s w.memory ∧
    ∀ t u, Step (dispatch p) (.run s,w) (.run t,u) →
      point t = nextSite (point s) ∧ t.saved = s.saved ∧ Satisfies b t u.memory := by
  unfold transfer at ok
  split at ok
  · next _ scalar => cases ok; exact scalarTransfer_sound sat hit scalar
  · obtain ⟨_,move,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · cases rest
      obtain ⟨pass,how⟩ := memoryTransfer_sound sat move p
      refine ⟨pass,?_⟩
      intro t u step
      rcases how with ⟨_,_,run,post⟩|⟨_,run⟩
      · cases (tick_iff hit w run).mp step; exact post
      · cases (tick_iff hit w run).mp step
    · contradiction

-- Recover the two actual operands at a selected access. In particular
-- the upper endpoint is the extent of the live datum at this pc.
theorem selected_access {k : Container} (sat : Satisfies a s m)
    (ok : transfer a (.guard (k.check slot ix r load) mode) z true = some b) :
    (∃ v, s.frame.get (.slot slot) = some v ∧ Typed m (.slot slot) k v) ∧
    operand s 64 ix = some (raw m s (.reg ix)) ∧ raw m s (.reg ix) < raw m s (.slot slot) := by
  have hit : ∃ t, access a k slot ix r load mode z true = some t := by
    have scalar : scalarTransfer a (.guard (k.check slot ix r load) mode) z true = none := by
      cases k <;> cases load <;> rfl
    have mem : memoryTransfer a (.guard (k.check slot ix r load) mode) z true =
        access a k slot ix r load mode z true := by cases k <;> cases load <;> rfl
    simp only [transfer,scalar,mem] at ok
    obtain ⟨t,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨t,h⟩
  obtain ⟨_,step⟩ := hit
  obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,index,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · next valid =>
    exact ⟨(sat.storage _ _ (object_hit read)).1,(sat.operand index).2.2.2,
      sat.inside (object_hit read) (operand_hit index) (valid rfl).2⟩
  · contradiction

end Oath.BIR.Generic.Safety
