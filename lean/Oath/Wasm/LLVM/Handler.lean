import Oath.Wasm.LLVM.Control

/- The trap routines are ordinary decoded calls. Track their locals,
   concrete stores and cleanup loads. Never invent a trap for a call to
   a particular index. Memory operands must reduce to constants. -/
namespace Oath.Wasm.LLVM
set_option backward.match.sparseCases false

def F.initial (f : Definition) (args : List V) : F :=
  ⟨f,f.body.ops,args.zipIdx.map Prod.swap,[],[]⟩

theorem indexed (ρ : Env) (args : List V) (i : Nat) :
    ((args.map (V.eval ρ)).zipIdx i).map Prod.swap =
      ((args.zipIdx i).map Prod.swap).map (Prod.map id (V.eval ρ)) := by
  induction args generalizing i with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.zipIdx_cons,List.map_cons,ih,List.zipIdx_cons]; rfl

theorem F.initial_eval {m : Module} {i : Nat} {f : Definition}
    (hit : m.definition i = some f) {args : List V} (ty : args.map V.ty = f.sig.params) (ρ : Env) :
    Frame.make m i (args.map (V.eval ρ)) = some ((F.initial f args).eval ρ) := by
  simp only [Frame.make,hit,bind,Option.bind,mapped,ty,beq_self_eq_true,guard,ite_true,
    indexed,eval,initial]
  rfl

namespace W

def call (s : W) (i : Nat) : Build (s.Rule (.call i)) :=
  match hit : s.store.module.definition i with
  | none => none
  | some f =>
    let args := s.frame.stack.reverse
    if h : s.store.module.signatureAt i = some f.sig ∧ args.map V.ty = f.sig.params then
      some ⟨.next {s with frame := F.initial f args, callers := (s.stack []).frame::s.callers},by
        intro ρ
        have ty : f.sig.effect.pop = s.frame.stack.map V.ty := by
          rw [Signature.effect,← h.2]
          simp [args]
        have p : operands f.sig.effect.pop (s.cursor ρ).frame.stack =
            some (s.frame.stack.map (V.eval ρ),[]) := by
          change operands _ (s.frame.stack.map _) = _
          rw [ty]; simpa only [List.append_nil,List.map_nil] using pop ρ s.frame.stack []
        have sig : (s.cursor ρ).store.module.signatureAt i = some f.sig := h.1
        change (s.cursor ρ).perform (.call i) = _
        have eff : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
            (s.cursor ρ).frame.fn.body (.call i) = some f.sig.effect := by
          delta effect
          dsimp only
          rw [sig]; rfl
        delta Cursor.perform
        rw [bind_at eff,bind_at p]
        change (s.cursor ρ).call i (s.frame.stack.map (V.eval ρ)) [] = _
        simp only [Cursor.call,← List.map_reverse]
        have made : Frame.make (s.cursor ρ).store.module i (args.map (V.eval ρ)) = _ :=
          F.initial_eval hit h.2 ρ
        rw [made]; rfl⟩
    else none

def commit (s : W) (mem : Memory) (k addr a : Nat) : W :=
  let log := if k = 0x36 then (addr,a)::s.store.stores.take 3 else s.store.stores
  {s.stack [] with store := {s.store with memory := some mem,stores := log}}

def storeAt (s : W) (k : Nat) (arg : MemArg) (valid : ¬k < 0x36) :
    Build (s.Rule (.access k arg)) :=
  match mem : s.store.memory, eq : s.frame.stack with
  | some m,[⟨t,.num a⟩,⟨.i32,.num b⟩] =>
    if ty : t = accessType k then
      let value := word t a
      let base := word .i32 b
      let addr := base.bits+arg.offset
      match write : m.store addr (2^scalarAlign k) value.bits with
      | none => none
      | some u =>
        some ⟨.next (s.commit u k addr value.bits),by
          intro ρ
          have p : operands [accessType k,.i32] (s.cursor ρ).frame.stack = some ([value,base],[]) := by
            change operands _ (s.frame.stack.map _) = _
            rw [eq,← ty]
            exact pop ρ [⟨t,.num a⟩,⟨.i32,.num b⟩] []
          change (s.cursor ρ).perform (.access k arg) = _
          have memory : (s.cursor ρ).store.memory = some m := mem
          have eff : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
              (s.cursor ρ).frame.fn.body (.access k arg) = some ⟨[accessType k,.i32],[]⟩ :=
            ite_eq_right valid
          delta Cursor.perform
          rw [bind_at eff,bind_at p]
          change ((s.cursor ρ).store.memory >>= fun v =>
            (s.cursor ρ).access ⟨[accessType k,.i32],[]⟩ v k arg [value,base]) = _
          rw [bind_at memory]
          delta Cursor.access
          rw [ite_eq_right valid]
          change (s.cursor ρ).commit _ (m.store addr (2^scalarAlign k) value.bits)
            (if k = 0x36 then some (addr,value.bits) else none) = _
          rw [write]
          delta Cursor.commit
          by_cases h : k = 0x36
          · simp only [ite_eq_left h,Cursor.emit,Cursor.withStore,Effect.apply,p,
              Edge.plan,commit]; rfl
          · simp only [ite_eq_right h,Cursor.emit,Cursor.withStore,Effect.apply,p,
              Edge.plan,commit]; rfl⟩
    else none
  | _,_ => none

def load (s : W) (arg : MemArg) : Build (s.Rule (.access 0x28 arg)) :=
  match mem : s.store.memory,eq : s.frame.stack with
  | some m,[⟨.i32,.num b⟩] =>
    let base := word .i32 b
    match read : m.load (base.bits+arg.offset) 4 with
    | none => none
    | some x =>
      let v := word .i32 (V128.widen 32 32 x false)
      some ⟨.next (s.stack [V.const v]),by
        intro ρ
        have p : operands [.i32] (s.cursor ρ).frame.stack = some ([base],[]) := by
          change operands _ (s.frame.stack.map _) = _
          rw [eq]; exact pop ρ [⟨.i32,.num b⟩] []
        have memory : (s.cursor ρ).store.memory = some m := mem
        change (s.cursor ρ).perform (.access 0x28 arg) = _
        have eff : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
            (s.cursor ρ).frame.fn.body (.access 0x28 arg) = some ⟨[.i32],[.i32]⟩ := rfl
        delta Cursor.perform
        rw [bind_at eff,bind_at p]
        change ((s.cursor ρ).store.memory >>= fun v =>
          (s.cursor ρ).access ⟨[.i32],[.i32]⟩ v 0x28 arg [base]) = _
        rw [bind_at memory]
        have h : (s.cursor ρ).access ⟨[.i32],[.i32]⟩ m 0x28 arg [base] =
            (s.cursor ρ).emit ⟨[.i32],[.i32]⟩ [v] := by
          delta Cursor.access
          rw [ite_eq_left (show 0x28 < 0x36 by decide)]
          change (do
            let some n := m.load (base.bits+arg.offset) 4 | return (s.cursor ρ).fault .memory
            return ← (s.cursor ρ).emit ⟨[.i32],[.i32]⟩ [word .i32 (V128.widen 32 32 n false)]) = _
          rw [read]
        rw [h]
        simp only [Cursor.emit,Effect.apply,p,Edge.plan]
        simp only [eval,cursor,F.eval,stack,List.map_cons,V.literal]
        rfl⟩
  | _,_ => none

def step (s : W) (op : Instr) : Build (s.Rule op) :=
  match op with
  | .localGet i => s.get i
  | .localSet i => s.put i false
  | .localTee i => s.put i true
  | .numeric k => s.numeric k
  | .int32 n => some ⟨.next (s.push (V.const (intWord .i32 n))),by
    intro ρ; simp only [Edge.plan,eval,push,stack,cursor,F.eval,List.map_cons,V.literal]; rfl⟩
  | .int64 n => some ⟨.next (s.push (V.const (intWord .i64 n))),by
    intro ρ; simp only [Edge.plan,eval,push,stack,cursor,F.eval,List.map_cons,V.literal]; rfl⟩
  | .float32 n => some ⟨.next (s.push (V.const (word .f32 n))),by
    intro ρ; simp only [Edge.plan,eval,push,stack,cursor,F.eval,List.map_cons,V.literal]; rfl⟩
  | .float64 n => some ⟨.next (s.push (V.const (word .f64 n))),by
    intro ρ; simp only [Edge.plan,eval,push,stack,cursor,F.eval,List.map_cons,V.literal]; rfl⟩
  | .block t => s.block t
  | .branchIf t => s.branchIf t
  | .brIf i => s.brIf i
  | .br i => do
    let t ← s.jump i
    return ⟨.next t.val,t.property⟩
  | .select none => s.select
  | .finish => s.finish
  | .ret => s.leave true
  | .call i => s.call i
  | .unreachable => some ⟨.trap,fun _ => rfl⟩
  | .access 0x28 arg => s.load arg
  | .access k arg =>
    if h : ¬k < 0x36 then s.storeAt k arg h else none
  | _ => none

end W
end Oath.Wasm.LLVM
