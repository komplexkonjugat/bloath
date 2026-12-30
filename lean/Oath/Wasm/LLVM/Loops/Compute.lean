import Oath.Wasm.LLVM.Loops.Target

namespace Oath.Wasm.LLVM.Loops.T
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def negated (g : Laws) (k : Nat) (x y : E) (op : Op)
    (law : ∀ a b, Numeric.two k a b = .exact (decide (op.eval a b = 0)).toNat) :
    Build fun z : E => ∀ r, Valid g r →
      (N.exact z).models r.env .i32 (Numeric.two k (x.eval r.env) (y.eval r.env)) :=
  let e := reduce g (eqz (E.make op x y))
  some ⟨e.val,by
    intro r ok
    refine ⟨_,law ..,?_⟩
    rw [← e.property r ok,eqz,E.make_eval,E.make_eval]; rfl⟩

theorem ge (a b : Nat) : (decide (b ≤ a)).toNat = (decide ((decide (a < b)).toNat = 0)).toNat := by
  by_cases h : a < b
  · rw [decide_eq_true h,decide_eq_false (Nat.not_le_of_lt h)]; rfl
  · rw [decide_eq_false h,decide_eq_true (Nat.le_of_not_lt h)]; rfl

def pair (g : Laws) (k : Nat) (t : Val) (x y : E) :
    Build fun z : E => ∀ r, Valid g r →
      (N.exact z).models r.env t (Numeric.two k (x.eval r.env) (y.eval r.env)) :=
  if h : t = .i32 ∧ (k = 0x47 ∨ k = 0x4f ∨ k = 0x5a) then by
    subst_vars
    have ht := h.1
    subst t
    exact if hk : k = 0x47 then negated g k x y .eq (by
      subst k
      intro a b
      change Calculation.exact (a != b).toNat = _
      rw [bne,LLVM.beq,Op.eval]
      by_cases e : a = b
      · rw [decide_eq_true e]; rfl
      · rw [decide_eq_false e]; rfl)
    else negated g k x y .lt (by
      intro a b
      rcases h.2 with rfl|rfl|rfl
      · contradiction
      · exact congrArg Calculation.exact (ge a b)
      · exact congrArg Calculation.exact (ge a b))
  else if h : t = .i32 ∧ (k = 0x76 ∨ k = 0x74 ∧ !(y matches .num _)) then do
    let z ← query g (fun
      | .numeric op a b c => if (op,a,b) = (k,x,y) then some c else none
      | _ => none) (.numeric k x y)
    return ⟨z.val,by rw [h.1]; exact z.property⟩
  else do
    let n ← two k t x y
    match eq : n.val with
    | .exact e =>
      let a := reduce g e
      return ⟨a.val,by
        intro r ok
        have h := n.property r.env
        rw [eq,N.models,a.property r ok] at h; exact h⟩
    | _ => none

def numeric (p : Image) (g : Laws) (s : T) (k : Nat) : Build (Rule p g s (.numeric k)) :=
  match eff : Numeric.effect k,eq : s.frame.stack with
  | some ⟨[u],[t]⟩,x::xs => do
    if h : u = x.ty ∧ x.e.hi < 2^x.ty.width ∧ s.stop = none then
      let n ← one k t x.e
      match e : n.val with
      | .exact a =>
        return ⟨s.stack (⟨t,a⟩::xs),by
          intro r _
          let c := s.cursor p r
          have q : operands [x.ty] c.frame.stack = some ([x.eval r.env],xs.map (V.eval r.env)) :=
            s.popAt p r (a := [x]) eq
          have hit : effect c.store.module c.frame.fn.sig c.frame.fn.body (.numeric k) =
              some ⟨[x.ty],[t]⟩ := h.1 ▸ eff
          change c.perform (.numeric k) = _
          delta Cursor.perform
          rw [bind_at hit,bind_at q]
          change c.calculate _ _ (Numeric.one k (x.eval r.env).bits) = _
          rw [V.bits _ h.2.1]
          have ev := n.property r.env
          rw [e] at ev
          simp only [eval,state,stack,h.2.2]
          exact N.correct (s.machine p (r.mem s.ver)) r.env [x] xs t eq ev⟩
      | _ => none
    else none
  | some ⟨[u,v],[t]⟩,y::x::xs => do
    if h : u = y.ty ∧ v = x.ty ∧ x.e.hi < 2^x.ty.width ∧ y.e.hi < 2^y.ty.width ∧ s.stop = none then
      let z ← pair g k t x.e y.e
      return ⟨s.stack (⟨t,z.val⟩::xs),by
        intro r ok
        let c := s.cursor p r
        have q : operands [y.ty,x.ty] c.frame.stack =
            some ([y.eval r.env,x.eval r.env],xs.map (V.eval r.env)) := s.popAt p r (a := [y,x]) eq
        have hit : effect c.store.module c.frame.fn.sig c.frame.fn.body (.numeric k) =
            some ⟨[y.ty,x.ty],[t]⟩ := by rw [← h.1,← h.2.1]; exact eff
        change c.perform (.numeric k) = _
        delta Cursor.perform
        rw [bind_at hit,bind_at q]
        change c.calculate _ _ (Numeric.two k (x.eval r.env).bits (y.eval r.env).bits) = _
        rw [V.bits _ h.2.2.1,V.bits _ h.2.2.2.1]
        simp only [eval,state,stack,h.2.2.2.2]
        exact N.correct (s.machine p (r.mem s.ver)) r.env [y,x] xs t eq (z.property r ok)⟩
    else none
  | _,_ => none

def call (p : Image) (g : Laws) (s : T) (i : Nat) : Build (Rule p g s (.call i)) :=
  match hit : p.inst.module.definition i with
  | none => none
  | some f =>
    let args := s.frame.stack.reverse
    if h : p.inst.module.signatureAt i = some f.sig ∧ args.map V.ty = f.sig.params ∧
        s.stop = none ∧ s.calls.length = 0 then
      some ⟨{s with frame := F.initial f args,calls := (s.stack []).frame::s.calls},by
        intro r _
        let c := s.cursor p r
        have ty : f.sig.effect.pop = s.frame.stack.map V.ty := by
          rw [Signature.effect,← h.2.1]; simp [args]
        have q : operands f.sig.effect.pop c.frame.stack = some (s.frame.stack.map (V.eval r.env),[]) := by
          rw [ty]
          simpa only [List.map_nil] using s.popAt p r (a := s.frame.stack) (xs := []) (List.append_nil _).symm
        have sig : c.store.module.signatureAt i = some f.sig := h.1
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.call i) = some f.sig.effect := by
          delta effect; dsimp only; rw [sig]; rfl
        change c.perform (.call i) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change c.call i (s.frame.stack.map (V.eval r.env)) [] = _
        simp only [Cursor.call,← List.map_reverse,eval,state,h.2.2.1]
        have made : Frame.make c.store.module i (args.map (V.eval r.env)) = _ :=
          F.initial_eval hit h.2.1 r.env
        rw [made]; rfl⟩
    else none

def leave (p : Image) (s : T) (explicit : Bool) :
    Build fun t : T => ∀ r, (s.cursor p r).leave explicit = some (.tick (t.eval p r)) :=
  match eq : s.calls,st : s.frame.stack with
  | [],[x] =>
    if h : s.frame.fn.sig.effect.push = [x.ty] then
      some ⟨{s with stop := some (some x)},by
        intro r
        have q : operands (s.cursor p r).frame.fn.sig.effect.push (s.cursor p r).frame.stack =
            some ([x.eval r.env],[]) := by
          change operands s.frame.fn.sig.effect.push _ = _
          rw [h]; exact s.popAt p r (a := [x]) (xs := []) st
        have calls : (s.cursor p r).callers = [] := by simp [cursor,machine,W.cursor,eq]
        simp only [Cursor.leave,q,calls,bind,Option.bind]
        cases explicit <;> rfl⟩
    else none
  | _,_ => none

def finish (p : Image) (g : Laws) (s : T) : Build (Rule p g s .finish) :=
  if h : s.frame.code.length = 0 ∧ s.stop = none then
    match eq : s.frame.labels with
    | [] => do
      let t ← leave p s false
      return ⟨t.val,by
        intro r _
        have nil : (s.cursor p r).frame.code = [] := List.length_eq_zero_iff.mp h.1
        have ls : (s.cursor p r).frame.labels = [] := eq
        change (s.cursor p r).finish = _
        simp only [Cursor.finish,nil,ls]; exact t.property r⟩
    | ⟨[],ops,rs,_⟩::ls =>
      if ty : (s.frame.stack.map V.ty == rs) = true then
        some ⟨{s with frame := {s.frame with code := ops,labels := ls}},by
          intro r _
          change (s.cursor p r).finish = _
          simp only [Cursor.finish,cursor,machine,W.cursor,F.eval,List.length_eq_zero_iff.mp h.1,
            eq,mapped,ty,eval,state,h.2,Cursor.resume,List.append_nil]; rfl⟩
      else none
    | _ => none
  else none

end Oath.Wasm.LLVM.Loops.T
