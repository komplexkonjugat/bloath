import Oath.Wasm.LLVM.Numeric

/- A decoded instruction gives a symbolic plan. The proof on each rule
   checks its concrete Cursor.execute, including the popped suffix. -/
namespace Oath.Wasm.LLVM
open BIR.Generic (FP)
set_option backward.match.sparseCases false

inductive Edge where
  | next (s : W)
  | fork (x : E) (yes no : W)
  | produce (s : W) (f : FP) (x : E)
  | returned (v : V)
  | trap

def Edge.plan (s : W) (ρ : Env) : Edge → Plan
  | .next t => .tick (t.eval ρ)
  | .fork x a b => .tick (if taken (x.eval ρ) then a.eval ρ else b.eval ρ)
  | .produce t f x => .produce (t.cursor ρ) f (floatType f) (x.eval ρ)
  | .returned v => .tick ⟨s.store,s.out,.returned [v.eval ρ]⟩
  | .trap => .tick ((s.eval ρ).abort .unreachable)

def Edge.split (x : E) (a b : W) : Edge :=
  match x with
  | .num n => .next (if taken n then a else b)
  | _ => .fork x a b

theorem Edge.split_plan (s : W) (ρ : Env) (x : E) (a b : W) :
    (split x a b).plan s ρ = .tick (if taken (x.eval ρ) then a.eval ρ else b.eval ρ) := by
  cases x with
  | num n => rw [split,plan,E.eval]; split <;> rfl
  | _ => rfl

def W.Rule (s : W) (op : Instr) (e : Edge) :=
  ∀ ρ, (s.cursor ρ).execute op = some (e.plan s ρ)

def N.edge (s : W) (t : Val) : N → Edge
  | .exact x => .next (s.push ⟨t,x⟩)
  | .produce f x => .produce s f x

theorem N.correct (s : W) (ρ : Env) (args rest : List V) (t : Val)
    (eq : s.frame.stack = args ++ rest) {c : Calculation} {n : N} (h : n.models ρ t c) :
    (s.cursor ρ).calculate ⟨args.map V.ty,[t]⟩ (rest.map (V.eval ρ)) c =
      some ((n.edge (s.stack rest) t).plan s ρ) := by
  cases n with
  | produce f x =>
    obtain ⟨rfl,rfl,_⟩ := h
    rfl
  | exact x =>
    obtain ⟨a,rfl,out⟩ := h
    change (s.cursor ρ).emit _ [word t a] = _
    have p : operands (args.map V.ty) (s.cursor ρ).frame.stack =
        some (args.map (V.eval ρ),rest.map (V.eval ρ)) := by
      change operands _ (s.frame.stack.map _) = _
      rw [eq]; exact pop ρ args rest
    rw [Cursor.emit,Effect.apply]
    simp only [p,bind,Option.bind]
    have ty : types [word t a] = [t] := rfl
    rw [ite_eq_left ty,out]
    rfl

namespace W

def unary (s : W) (k : Nat) (t : Val) (x : V) (xs : List V)
    (eq : s.frame.stack = x::xs) (eff : Numeric.effect k = some ⟨[x.ty],[t]⟩) :
    Build (s.Rule (.numeric k)) := do
  if raw : x.e.hi < 2^x.ty.width then
    let n ← one k t x.e
    return ⟨n.val.edge (s.stack xs) t,by
      intro ρ
      change (s.cursor ρ).perform (.numeric k) = _
      have p : operands [x.ty] (s.cursor ρ).frame.stack =
          some ([x.eval ρ],xs.map (V.eval ρ)) := by
        change operands _ (s.frame.stack.map _) = _
        rw [eq]; exact pop ρ [x] xs
      have hit : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
          (s.cursor ρ).frame.fn.body (.numeric k) = some ⟨[x.ty],[t]⟩ := eff
      delta Cursor.perform
      rw [bind_at hit,bind_at p]
      change (s.cursor ρ).calculate _ _ (Numeric.one k (x.eval ρ).bits) = _
      rw [V.bits ρ raw]
      exact N.correct s ρ [x] xs t eq (n.property ρ)⟩
  else none

def binary (s : W) (k : Nat) (t : Val) (x y : V) (xs : List V)
    (eq : s.frame.stack = y::x::xs) (eff : Numeric.effect k = some ⟨[y.ty,x.ty],[t]⟩) :
    Build (s.Rule (.numeric k)) := do
  if raw : x.e.hi < 2^x.ty.width ∧ y.e.hi < 2^y.ty.width then
    let n ← two k t x.e y.e
    return ⟨n.val.edge (s.stack xs) t,by
      intro ρ
      change (s.cursor ρ).perform (.numeric k) = _
      have p : operands [y.ty,x.ty] (s.cursor ρ).frame.stack =
          some ([y.eval ρ,x.eval ρ],xs.map (V.eval ρ)) := by
        change operands _ (s.frame.stack.map _) = _
        rw [eq]; exact pop ρ [y,x] xs
      have hit : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
          (s.cursor ρ).frame.fn.body (.numeric k) = some ⟨[y.ty,x.ty],[t]⟩ := eff
      delta Cursor.perform
      rw [bind_at hit,bind_at p]
      change (s.cursor ρ).calculate _ _ (Numeric.two k (x.eval ρ).bits (y.eval ρ).bits) = _
      rw [V.bits ρ raw.1,V.bits ρ raw.2]
      exact N.correct s ρ [y,x] xs t eq (n.property ρ)⟩
  else none

def numeric (s : W) (k : Nat) : Build (s.Rule (.numeric k)) :=
  match eff : Numeric.effect k,eq : s.frame.stack with
  | some ⟨[u],[t]⟩,x::xs =>
    if h : x.ty = u then s.unary k t x xs eq (h.symm ▸ eff) else none
  | some ⟨[u,v],[t]⟩,y::x::xs =>
    if h : y.ty = u ∧ x.ty = v then s.binary k t x y xs eq (by rw [h.1,h.2,eff]) else none
  | _,_ => none

def get (s : W) (i : Nat) : Build (s.Rule (.localGet i)) :=
  match ty : localType s.frame.fn.sig s.frame.fn.body i, h : s.frame.locals.lookup i with
  | some t,some v =>
    if ok : (v.ty == t) = true then some ⟨.next (s.push v),by
      intro ρ
      have read : (s.cursor ρ).frame.get i = some (v.eval ρ) := by
        have loc : (s.cursor ρ).frame.locals.lookup i = some (v.eval ρ) := by
          change List.lookup i (s.frame.locals.map (Prod.map id (V.eval ρ))) = _
          rw [lookup,h]; rfl
        have typ : localType (s.cursor ρ).frame.fn.sig (s.cursor ρ).frame.fn.body i = some t := ty
        delta Frame.get
        rw [bind_at typ,loc]
        change (guard (v.ty == t) >>= fun _ => some (v.eval ρ)) = _
        rw [ok]; rfl
      change (s.cursor ρ).perform (.localGet i) = _
      have e : effect s.store.module s.frame.fn.sig s.frame.fn.body (.localGet i) =
          some ⟨[],[v.ty]⟩ := by
        have same := of_decide_eq_true (show decide (v.ty = t) = true from ok)
        delta effect
        dsimp only
        rw [ty,same]; rfl
      have hit : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
          (s.cursor ρ).frame.fn.body (.localGet i) = _ := e
      delta Cursor.perform
      have p : operands [] (s.cursor ρ).frame.stack = some ([],(s.cursor ρ).frame.stack) := rfl
      rw [bind_at hit,bind_at p]
      change ((s.cursor ρ).frame.get i >>= fun val => (s.cursor ρ).emit ⟨[],[v.ty]⟩ [val]) = _
      rw [bind_at read]
      simp only [Cursor.emit,Effect.apply,p,show types [v.eval ρ] = [v.ty] from rfl]
      rfl⟩ else none
  | _,_ => none

def assign (s : W) (i : Nat) (v : V) :=
  {s with frame := {s.frame with locals := (i,v)::s.frame.locals.filter (fun p => p.1 != i)}}

def put (s : W) (i : Nat) (tee : Bool) :
    Build (s.Rule (if tee then .localTee i else .localSet i)) :=
  match eq : s.frame.stack with
  | [] => none
  | v::xs =>
    if ty : localType s.frame.fn.sig s.frame.fn.body i = some v.ty then
      some ⟨.next ((s.assign i v).stack (if tee then v::xs else xs)),by
        intro ρ
        have p : operands [v.ty] (s.cursor ρ).frame.stack =
            some ([v.eval ρ],xs.map (V.eval ρ)) := by
          change operands _ (s.frame.stack.map _) = _
          rw [eq]; exact pop ρ [v] xs
        have typ : localType (s.cursor ρ).frame.fn.sig (s.cursor ρ).frame.fn.body i = some v.ty := ty
        have write : (s.cursor ρ).frame.set i (v.eval ρ) = some ((s.assign i v).cursor ρ).frame := by
          simp only [Frame.set,typ,V.eval,word,beq_self_eq_true,guard,ite_true]
          simp only [assign,cursor,F.eval,List.map_cons,List.filter_map]
          rfl
        cases tee
        · change (s.cursor ρ).perform (.localSet i) = _
          have hit : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
              (s.cursor ρ).frame.fn.body (.localSet i) = some ⟨[v.ty],[]⟩ := by
            delta effect; dsimp only; rw [typ]; rfl
          delta Cursor.perform
          rw [bind_at hit,bind_at p]
          change ((s.cursor ρ).frame.set i (v.eval ρ) >>= fun f =>
            ({s.cursor ρ with frame := f} : Cursor).emit ⟨[v.ty],[]⟩ []) = _
          rw [bind_at write]
          change Cursor.emit _ ⟨[v.ty],[]⟩ [] = _
          simp only [Cursor.emit,Effect.apply,show ((s.assign i v).cursor ρ).frame.stack =
            (s.cursor ρ).frame.stack from rfl,p]; rfl
        · change (s.cursor ρ).perform (.localTee i) = _
          have hit : effect (s.cursor ρ).store.module (s.cursor ρ).frame.fn.sig
              (s.cursor ρ).frame.fn.body (.localTee i) = some ⟨[v.ty],[v.ty]⟩ := by
            delta effect; dsimp only; rw [typ]; rfl
          delta Cursor.perform
          rw [bind_at hit,bind_at p]
          change ((s.cursor ρ).frame.set i (v.eval ρ) >>= fun f =>
            ({s.cursor ρ with frame := f} : Cursor).emit ⟨[v.ty],[v.ty]⟩ [v.eval ρ]) = _
          rw [bind_at write]
          change Cursor.emit _ ⟨[v.ty],[v.ty]⟩ [v.eval ρ] = _
          simp only [Cursor.emit,Effect.apply,show ((s.assign i v).cursor ρ).frame.stack =
            (s.cursor ρ).frame.stack from rfl,p,ite_eq_left (show types [v.eval ρ] = [v.ty] from rfl)]
          rfl⟩
    else none

end W
end Oath.Wasm.LLVM
