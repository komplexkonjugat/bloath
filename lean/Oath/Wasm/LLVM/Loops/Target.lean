import Oath.Wasm.LLVM.Loops.Laws

/- A target segment keeps the module and memory geometry fixed. The
   globals and four-store window are concrete, and bytes are parameters
   of the segment. Only the instruction's actual continuation is used. -/
namespace Oath.Wasm.LLVM.Loops
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Image where
  inst : Instance
  mem : Memory
  limit : Nat

def Image.live (p : Image) (r : Model) :=
  ∀ i, (r.mem i).pages = p.mem.pages ∧ (r.mem i).limit = p.mem.limit

structure T where
  frame : F
  globals : List Value
  calls : List F := []
  ver : Nat := 0
  log : List (Nat × Nat) := []
  stop : Option (Option V) := none

namespace T

def machine (s : T) (p : Image) (m : Memory) : W :=
  ⟨{p.inst with globals := s.globals,stores := s.log,memory := some m},[.i32],s.frame,s.calls⟩

def cursor (s : T) (p : Image) (r : Model) := (s.machine p (r.mem s.ver)).cursor r.env

def state (s : T) (p : Image) (m : Memory) (ρ : Env) :=
  let w := s.machine p m
  match s.stop with
  | none => w.eval ρ
  | some none => (w.eval ρ).abort .unreachable
  | some (some v) => ⟨w.store,w.out,.returned [v.eval ρ]⟩

def eval (s : T) (p : Image) (r : Model) := s.state p (r.mem s.ver) r.env
def sample (s : T) (p : Image) := s.state p p.mem blank
def stack (s : T) (xs : List V) := {s with frame := {s.frame with stack := xs}}
def push (s : T) (x : V) := s.stack (x::s.frame.stack)
def code (s : T) (ops : List Instr) := {s with frame := {s.frame with code := ops}}
def locals (s : T) (xs : List (Nat × V)) := {s with frame := {s.frame with locals := xs}}

theorem typed (s : T) (p : Image) (r : Model) (ok : p.live r) :
    (s.eval p r).typed = (s.sample p).typed := by
  have same : (s.machine p (r.mem s.ver)).store.typesOK = (s.machine p p.mem).store.typesOK := by
    let fits (m : Memory) (ls : List Limits) := match some m,ls with
      | none,[] => true
      | some a,[l] => decide (l.lower ≤ a.pages) && a.limit == l.upper.elim 65536 id
      | _,_ => false
    delta Instance.typesOK
    apply congrArg (Bool.and _)
    change fits (r.mem s.ver) p.inst.module.allMemories = fits p.mem p.inst.module.allMemories
    cases p.inst.module.allMemories with
    | nil => rfl
    | cons _ l => cases l <;> first | rfl | simp only [fits,(ok s.ver).1,(ok s.ver).2]
  unfold eval sample state
  cases s.stop with
  | none =>
    change (s.machine p (r.mem s.ver) |>.eval r.env).typed = _
    rw [W.uniform _ r.env blank]
    change (_ && _) = (_ && _)
    rw [show ((s.machine p (r.mem s.ver)).eval blank).store.typesOK = _ from same]
    rfl
  | some v =>
    cases v <;> exact congrArg (· && _) same

theorem weight (s : T) (p : Image) (r : Model) :
    rank p.limit (s.eval p r) = rank p.limit (s.sample p) := by
  simp only [eval,sample,state,machine,W.eval,W.cursor]
  cases s.stop with
  | some v => cases v <;> rfl
  | none => cases s.calls <;> rfl

def Rule (p : Image) (g : Laws) (s : T) (op : Instr) (t : T) :=
  ∀ r, Valid g r → (s.cursor p r).execute op = some (.tick (t.eval p r))

theorem popAt (s : T) (p : Image) (r : Model) {a xs : List V}
    (eq : s.frame.stack = a ++ xs) :
    operands (a.map V.ty) (s.cursor p r).frame.stack =
      some (a.map (V.eval r.env),xs.map (V.eval r.env)) := by
  change operands _ (s.frame.stack.map _) = _
  rw [eq]; exact pop _ _ _

def get (p : Image) (g : Laws) (s : T) (i : Nat) : Build (Rule p g s (.localGet i)) :=
  match ty : localType s.frame.fn.sig s.frame.fn.body i,h : s.frame.locals.lookup i with
  | some t,some x =>
    if ok : x.ty = t ∧ s.stop = none then
      some ⟨s.push x,by
        intro r _
        let c := s.cursor p r
        have typ : localType c.frame.fn.sig c.frame.fn.body i = some x.ty := ok.1.symm ▸ ty
        have read : c.frame.get i = some (x.eval r.env) := by
          have loc : c.frame.locals.lookup i = some (x.eval r.env) := by
            change List.lookup i (s.frame.locals.map (Prod.map id (V.eval r.env))) = _
            rw [lookup,h]; rfl
          delta Frame.get
          rw [bind_at typ,loc]
          change (guard (x.ty == x.ty) >>= fun _ => some _) = _
          rw [beq_self_eq_true]; rfl
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.localGet i) =
            some ⟨[],[x.ty]⟩ := by delta effect; dsimp only; rw [typ]; rfl
        change c.perform (.localGet i) = _
        delta Cursor.perform
        have q : operands [] c.frame.stack = some ([],c.frame.stack) := rfl
        rw [bind_at eff,bind_at q]
        change (c.frame.get i >>= fun v => c.emit ⟨[],[x.ty]⟩ [v]) = _
        rw [bind_at read]
        simp only [Cursor.emit,Effect.apply,q,show types [x.eval r.env] = [x.ty] from rfl,
          eval,state,push,stack,ok.2]
        rfl⟩
    else none
  | _,_ => none

def put (p : Image) (g : Laws) (s : T) (i : Nat) (tee : Bool) :
    Build (Rule p g s (if tee then .localTee i else .localSet i)) :=
  match eq : s.frame.stack with
  | [] => none
  | v::xs =>
    if h : localType s.frame.fn.sig s.frame.fn.body i = some v.ty ∧ s.stop = none then
      let a := s.locals ((i,v)::s.frame.locals.filter (fun x => x.1 != i))
      some ⟨a.stack (if tee then v::xs else xs),by
        intro r _
        let c := s.cursor p r
        let d := a.cursor p r
        have q : operands [v.ty] c.frame.stack =
            some ([v.eval r.env],xs.map (V.eval r.env)) := s.popAt p r (a := [v]) eq
        have typ : localType c.frame.fn.sig c.frame.fn.body i = some v.ty := h.1
        have write : c.frame.set i (v.eval r.env) = some d.frame := by
          simp only [Frame.set,typ,V.eval,word,beq_self_eq_true,guard,ite_true]
          simp only [a,c,d,locals,cursor,machine,W.cursor,F.eval,List.map_cons,List.filter_map]
          rfl
        have q' : operands [v.ty] d.frame.stack = some ([v.eval r.env],xs.map (V.eval r.env)) := q
        simp only [eval,state,stack,a,locals,h.2]
        cases tee
        · change c.perform (.localSet i) = _
          have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.localSet i) =
              some ⟨[v.ty],[]⟩ := by delta effect; dsimp only; rw [typ]; rfl
          delta Cursor.perform
          rw [bind_at eff,bind_at q]
          change (c.frame.set i (v.eval r.env) >>= fun f =>
            ({c with frame := f} : Cursor).emit ⟨[v.ty],[]⟩ []) = _
          rw [bind_at write]
          change d.emit ⟨[v.ty],[]⟩ [] = _
          simp only [Cursor.emit,Effect.apply,q']; rfl
        · change c.perform (.localTee i) = _
          have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.localTee i) =
              some ⟨[v.ty],[v.ty]⟩ := by delta effect; dsimp only; rw [typ]; rfl
          delta Cursor.perform
          rw [bind_at eff,bind_at q]
          change (c.frame.set i (v.eval r.env) >>= fun f =>
            ({c with frame := f} : Cursor).emit ⟨[v.ty],[v.ty]⟩ [v.eval r.env]) = _
          rw [bind_at write]
          change d.emit ⟨[v.ty],[v.ty]⟩ [v.eval r.env] = _
          simp only [Cursor.emit,Effect.apply,q',ite_eq_left (show types [v.eval r.env] = [v.ty] from rfl)]
          rfl⟩
    else none

def condition (p : Image) (s : T) : Build fun x : E × T =>
    ∀ r, (s.cursor p r).condition = some (x.1.eval r.env,x.2.cursor p r) :=
  match h : s.frame.stack with
  | ⟨.i32,x⟩::xs =>
    if small : x.hi < 2^32 then some ⟨(x,s.stack xs),by
      intro r
      simp only [Cursor.condition,cursor,machine,W.cursor,F.eval,h,List.map_cons,V.eval,word,
        show Val.i32.width = 32 from rfl,Nat.mod_eq_of_lt (E.small _ small)]; rfl⟩
    else none
  | _ => none

def jump (p : Image) (s : T) (i : Nat) :
    Build fun u : T => ∀ r, (s.cursor p r).branch i = some (.tick (u.eval p r)) :=
  if h : i ≠ s.frame.labels.length ∧ s.stop = none then
    match eq : s.frame.labels.drop i with
    | ⟨[],ops,[],none⟩::ls =>
      some ⟨{s with frame := {s.frame with code := ops,stack := [],labels := ls}},by
        intro r
        simp only [Cursor.branch,cursor,machine,W.cursor,F.eval,ite_eq_right h.1,eq,eval,state,h.2]
        rfl⟩
    | ⟨[],ops,[],some ([],body)⟩::ls =>
      let l : Label := ⟨[],ops,[],some ([],body)⟩
      some ⟨{s with frame := {s.frame with code := body,stack := [],labels := l::ls}},by
        intro r
        simp only [Cursor.branch,cursor,machine,W.cursor,F.eval,ite_eq_right h.1,eq,eval,state,h.2]
        rfl⟩
    | _ => none
  else none

def brIf (p : Image) (g : Laws) (s : T) (i : Nat) : Build (Rule p g s (.brIf i)) := do
  let x ← condition p s
  let b ← test g x.val.1
  if yes : b.val = true then
    let t ← jump p x.val.2 i
    return ⟨t.val,by
      intro r ok
      have ne := of_decide_eq_true ((b.property r ok).trans yes : decide (_ ≠ 0) = true)
      delta Cursor.execute
      simp only [x.property,bind,Option.bind,ite_eq_right ne,t.property]⟩
  else if no : b.val = false ∧ x.val.2.stop = none then
    return ⟨x.val.2,by
      intro r ok
      have z := Decidable.of_not_not (of_decide_eq_false
        ((b.property r ok).trans no.1 : decide (_ ≠ 0) = false))
      delta Cursor.execute
      simp only [x.property,bind,Option.bind,z,ite_true,eval,state,no.2]; rfl⟩
  else none

def enter (p : Image) (g : Laws) (s : T) (bt : BlockType) (loop : Bool) :
    Build (Rule p g s (if loop then .loop bt else .block bt)) :=
  match ty : p.inst.module.blockSig bt,cut : Cursor.splitArms s.frame.code 0 [] none with
  | some ⟨[],[]⟩,some a =>
    if h : s.frame.stack.length = 0 ∧ s.stop = none then
      let l : Label := ⟨[],a.after,[],if loop then some ([],a.yes) else none⟩
      some ⟨{s with frame := {s.frame with code := a.yes,labels := l::s.frame.labels}},by
        intro r _
        delta Cursor.execute
        cases loop <;>
          simp only [Cursor.enter,cursor,machine,W.cursor,F.eval,ty,cut,
            List.length_eq_zero_iff.mp h.1,List.map_nil,bind,Option.bind,eval,state,h.2,l,
            Bool.false_eq_true,ite_true,ite_false] <;> rfl⟩
    else none
  | _,_ => none

def select (p : Image) (g : Laws) (s : T) : Build (Rule p g s (.select none)) :=
  match eq : s.frame.stack with
  | ⟨.i32,x⟩::y::z::xs => do
    let b ← test g x
    if h : z.ty = y.ty ∧ isRef z.ty = false ∧ x.hi < 2^32 ∧ s.stop = none then
      return ⟨s.stack ((if b.val then z else y)::xs),by
        intro r ok
        let k := (s.stack xs).cursor p r
        have same : s.cursor p r =
            k.stack (word .i32 (x.eval r.env)::y.eval r.env::z.eval r.env::k.frame.stack) := by
          simp only [cursor,machine,W.cursor,F.eval,k,stack,eq,List.map_cons,Cursor.stack]; rfl
        change (s.cursor p r).select none = _
        rw [same,Cursor.select_bits _ _ _ _ _ h.1 h.2.1,
          show (word .i32 (x.eval r.env)).bits = x.eval r.env from Nat.mod_eq_of_lt (E.small _ h.2.2.1)]
        simp only [eval,state,stack,h.2.2.2,← b.property r ok,taken]
        by_cases zero : x.eval r.env = 0
        · rw [zero]; rfl
        · rw [ite_eq_right zero,decide_eq_true zero]; rfl⟩
    else none
  | _ => none

end T
end Oath.Wasm.LLVM.Loops
