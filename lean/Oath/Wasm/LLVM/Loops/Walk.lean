import Oath.Wasm.LLVM.Loops.Memory
import Oath.Wasm.LLVM.Loops.Source

namespace Oath.Wasm.LLVM.Loops.T
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def step (p : Image) (g : Laws) (s : T) (op : Instr) : Build (Rule p g s op) :=
  match op with
  | .localGet i => get p g s i
  | .localSet i => put p g s i false
  | .localTee i => put p g s i true
  | .numeric k => numeric p g s k
  | .block t => enter p g s t false
  | .loop t => enter p g s t true
  | .brIf i => brIf p g s i
  | .br i => do
    let b ← jump p s i
    return ⟨b.val,fun r _ => b.property r⟩
  | .select none => select p g s
  | .finish => finish p g s
  | .ret => do
    let b ← leave p s true
    return ⟨b.val,fun r _ => b.property r⟩
  | .globalGet i => globalGet p g s i
  | .globalSet i => globalSet p g s i
  | .memoryFill => fill p g s
  | .access k a => if k < 0x36 then load p g s k a else write p g s k a
  | .call i => call p g s i
  | .unreachable => some ⟨{s with stop := some none},fun _ _ => rfl⟩
  | .int32 n =>
    if ok : s.stop = none then some ⟨s.push (V.const (intWord .i32 n)),by
      intro r _
      simp only [eval,state,push,stack,ok,machine,W.eval,W.cursor,F.eval,List.map_cons,V.literal]; rfl⟩
    else none
  | .int64 n =>
    if ok : s.stop = none then some ⟨s.push (V.const (intWord .i64 n)),by
      intro r _
      simp only [eval,state,push,stack,ok,machine,W.eval,W.cursor,F.eval,List.map_cons,V.literal]; rfl⟩
    else none
  | _ => none

theorem out (s : T) (p : Image) (r : Model) : (s.eval p r).out = [.i32] := by
  unfold eval state
  cases s.stop with
  | none => rfl
  | some v => cases v <;> rfl

def issueAt (p : Image) (g : Laws) (s : T) :
    Build fun t : T => ∀ r, p.live r → Valid g r →
      issue (s.eval p r) = some (.tick (t.eval p r)) :=
  match eq : s.frame.code with
  | [] => none
  | op::ops => do
    let v ← step p g (s.code ops) op
    if h : s.stop = none ∧ p.inst.poisoned = false ∧ (s.sample p).typed ∧ (v.val.sample p).typed then
      return ⟨v.val,by
        intro r live ok
        apply Structural.issuing ((s.typed p r live).trans h.2.2.1)
          ((v.val.typed p r live).trans h.2.2.2) ((s.out p r).trans (v.val.out p r).symm).symm
        have healthy : (s.eval p r).store.poisoned = false := by
          simp only [eval,state,h.1]; exact h.2.1
        rw [dispatch,healthy]
        simp only [eval,state,h.1,machine,W.eval,W.cursor,Cursor.state,F.eval,eq]
        exact v.property r ok⟩
    else none

def cut (s : T) : Bool :=
  s.stop.isSome || match s.frame.labels with
    | ⟨_,_,_,some (_,body)⟩::_ => decide (body = s.frame.code)
    | _ => false

def Walks (p : Image) (g : Laws) (s t : T) :=
  ∀ r, p.live r → Valid g r → Segment p.limit (s.eval p r) (t.eval p r)

def walk (p : Image) (g : Laws) : Nat → (s : T) → Build (Walks p g s)
  | 0,_ => none
  | fuel+1,s => do
    let t ← issueAt p g s
    if t.val.cut then
      return ⟨t.val,fun r live ok => .last (t.property r live ok)⟩
    else if h : rank p.limit (t.val.sample p) < rank p.limit (s.sample p) then
      let u ← walk p g fuel t.val
      return ⟨u.val,by
        intro r live ok
        exact .more (t.property r live ok) (by rw [weight,weight]; exact h) (u.property r live ok)⟩
    else none

end Oath.Wasm.LLVM.Loops.T
