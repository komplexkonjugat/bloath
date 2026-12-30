import Oath.Wasm.LLVM.Loops.Compute

/- The effective address is a mathematical sum. A wrapped sum cannot
   justify a nonzero memarg offset. The release handlers use an absolute
   offset and a constant register; only their i32.store advances the log. -/
namespace Oath.Wasm.LLVM.Loops.T
set_option backward.match.sparseCases false
set_option backward.do.legacy true

deriving instance DecidableEq for Effect

def globalGet (p : Image) (g : Laws) (s : T) (i : Nat) : Build (Rule p g s (.globalGet i)) :=
  match eq : Wasm.lookup s.globals i with
  | some v =>
    if h : effect p.inst.module s.frame.fn.sig s.frame.fn.body (.globalGet i) =
        some ⟨[],[v.ty]⟩ ∧ s.stop = none then
      some ⟨s.push (V.const v),by
        intro r _
        let c := s.cursor p r
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.globalGet i) = _ := h.1
        have q : operands [] c.frame.stack = some ([],c.frame.stack) := rfl
        change c.perform (.globalGet i) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change (Wasm.lookup s.globals i >>= fun v' => c.emit ⟨[],[v.ty]⟩ [v']) = _
        rw [bind_at eq]
        simp only [Cursor.emit,Effect.apply,q,show types [v] = [v.ty] from rfl,eval,state,
          push,stack,h.2,machine,W.eval,W.cursor,F.eval,List.map_cons,V.literal]; rfl⟩
    else none
  | none => none

def globalSet (p : Image) (g : Laws) (s : T) (i : Nat) : Build (Rule p g s (.globalSet i)) :=
  match eq : s.frame.stack,ty : Wasm.lookup p.inst.module.allGlobals i with
  | ⟨t,.num a⟩::xs,some gt =>
    let v := word t a
    if h : (gt.writable && gt.ty == t && (Wasm.lookup s.globals i).isSome) = true ∧
        effect p.inst.module s.frame.fn.sig s.frame.fn.body (.globalSet i) = some ⟨[t],[]⟩ ∧
        s.stop = none then
      some ⟨{s.stack xs with globals := s.globals.set i v},by
        intro r _
        let c := s.cursor p r
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.globalSet i) = _ := h.2.1
        have q : operands [t] c.frame.stack = some ([v],xs.map (V.eval r.env)) :=
          s.popAt p r (a := [⟨t,.num a⟩]) eq
        have update : c.store.setGlobal i v = some {c.store with globals := s.globals.set i v} := by
          delta Instance.setGlobal
          have hit : Wasm.lookup c.store.module.allGlobals i = some gt := ty
          rw [bind_at hit]
          change (guard (gt.writable && gt.ty == t && (Wasm.lookup s.globals i).isSome) >>= _) = _
          rw [h.1]; rfl
        change c.perform (.globalSet i) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change (c.store.setGlobal i v >>= fun a => (c.withStore a).emit ⟨[t],[]⟩ []) = _
        rw [bind_at update]
        simp only [Cursor.emit,Cursor.withStore,Effect.apply,q,eval,state,stack,h.2.2]; rfl⟩
    else none
  | _,_ => none

def load (p : Image) (g : Laws) (s : T) (k : Nat) (arg : MemArg) :
    Build (Rule p g s (.access k arg)) :=
  match eq : s.frame.stack with
  | ⟨.i32,x⟩::xs => do
    if h : (k = 0x28 ∨ k = 0x2d) ∧ arg.offset = 0 ∧ x.hi < 2^32 ∧ s.stop = none then
      let n := 2^scalarAlign k
      let z ← query g (fun
        | .load v w a y => if (v,w,a) = (s.ver,n,x) then some y else none
        | _ => none) (.load s.ver n x)
      return ⟨s.stack (⟨.i32,z.val⟩::xs),by
        intro r ok
        let c := s.cursor p r
        let base := word .i32 (x.eval r.env)
        have q : operands [.i32] c.frame.stack = some ([base],xs.map (V.eval r.env)) :=
          s.popAt p r (a := [⟨.i32,x⟩]) eq
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.access k arg) =
            some ⟨[.i32],[.i32]⟩ := by rcases h.1 with rfl|rfl <;> rfl
        have hit : (r.mem s.ver).load (base.bits+arg.offset) (2^scalarAlign k) =
            some (z.val.eval r.env) := by
          rw [h.2.1,Nat.add_zero,show base.bits = x.eval r.env from Nat.mod_eq_of_lt (E.small _ h.2.2.1)]
          exact z.property r ok
        change c.perform (.access k arg) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change c.access ⟨[.i32],[.i32]⟩ (r.mem s.ver) k arg [base] = _
        have lt : k < 0x36 := by rcases h.1 with rfl|rfl <;> decide
        have ty : accessType k = .i32 := by rcases h.1 with rfl|rfl <;> rfl
        have sign : [0x2c,0x2e,0x30,0x32,0x34].contains k = false := by
          rcases h.1 with rfl|rfl <;> rfl
        delta Cursor.access
        rw [ite_eq_left lt]
        simp only [hit,ty,sign,Cursor.emit,Effect.apply,q,eval,state,stack,h.2.2.2]
        rfl⟩
    else none
  | _ => none

def write (p : Image) (g : Laws) (s : T) (k : Nat) (arg : MemArg) :
    Build (Rule p g s (.access k arg)) :=
  match eq : s.frame.stack with
  | [⟨.i32,y⟩,⟨.i32,x⟩] => do
    if h : (k = 0x36 ∨ k = 0x3a) ∧ x.hi < 2^32 ∧ y.hi < 2^32 ∧ s.stop = none then
      let addr ← (show Build fun a : E => ∀ ρ, a.eval ρ = x.eval ρ + arg.offset from
        if zero : arg.offset = 0 then some ⟨x,by intro ρ; rw [zero,Nat.add_zero]⟩
        else match x with
          | .num u => some ⟨.num (u+arg.offset),fun _ => rfl⟩
          | _ => none)
      let log ← (show Build fun l : List (Nat × Nat) => ∀ ρ, l = if k = 0x36 then
            (addr.val.eval ρ,y.eval ρ)::s.log.take 3 else s.log from
        if word : k = 0x36 then
          match addr.val,y with
          | .num u,.num v => some ⟨(u,v)::s.log.take 3,by
            intro ρ; rw [ite_eq_left word]; rfl⟩
          | _,_ => none
        else some ⟨s.log,fun _ => (ite_eq_right word).symm⟩)
      let n := 2^scalarAlign k
      let z ← query g (fun
        | .store v w a b u => if (v,w,a,b) = (s.ver,n,addr.val,y) then some u else none
        | _ => none) (.store s.ver n addr.val y)
      return ⟨{s.stack [] with ver := z.val,log := log.val},by
        intro r ok
        let c := s.cursor p r
        let a := word .i32 (x.eval r.env)
        let b := word .i32 (y.eval r.env)
        have q : operands [.i32,.i32] c.frame.stack = some ([b,a],[]) :=
          s.popAt p r (a := [⟨.i32,y⟩,⟨.i32,x⟩]) (xs := []) eq
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.access k arg) =
            some ⟨[.i32,.i32],[]⟩ := by rcases h.1 with rfl|rfl <;> rfl
        have da : a.bits+arg.offset = addr.val.eval r.env :=
          (congrArg (· + arg.offset) (Nat.mod_eq_of_lt (E.small r.env h.2.1))).trans (addr.property _).symm
        have db : b.bits = y.eval r.env := Nat.mod_eq_of_lt (E.small _ h.2.2.1)
        have put : (r.mem s.ver).store (addr.val.eval r.env) n (y.eval r.env) =
            some (r.mem z.val) := z.property r ok
        change c.perform (.access k arg) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change c.access ⟨[.i32,.i32],[]⟩ (r.mem s.ver) k arg [b,a] = _
        have lt : ¬k < 0x36 := by rcases h.1 with rfl|rfl <;> decide
        delta Cursor.access
        rw [ite_eq_right lt]
        change c.commit _ ((r.mem s.ver).store (a.bits+arg.offset) n b.bits)
          (if k = 0x36 then some (a.bits+arg.offset,b.bits) else none) = _
        rw [da,db,put]
        delta Cursor.commit
        simp only [eval,state,stack,h.2.2.2,log.property r.env]
        by_cases isWord : k = 0x36 <;>
          simp only [isWord,ite_true,ite_false,Cursor.emit,Cursor.withStore,Effect.apply,q] <;> rfl⟩
    else none
  | _ => none

def fill (p : Image) (g : Laws) (s : T) : Build (Rule p g s .memoryFill) :=
  match eq : s.frame.stack with
  | [⟨.i32,n⟩,⟨.i32,y⟩,⟨.i32,x⟩] => do
    if h : x.hi < 2^32 ∧ y.hi < 2^32 ∧ n.hi < 2^32 ∧ s.stop = none then
      let z ← query g (fun
        | .fill v a b w u => if (v,a,b,w) = (s.ver,x,y,n) then some u else none
        | _ => none) (.fill s.ver x y n)
      return ⟨{s.stack [] with ver := z.val},by
        intro r ok
        let c := s.cursor p r
        let val := fun e : E => word .i32 (e.eval r.env)
        have q : operands [.i32,.i32,.i32] c.frame.stack = some ([val n,val y,val x],[]) :=
          s.popAt p r (a := [⟨.i32,n⟩,⟨.i32,y⟩,⟨.i32,x⟩]) (xs := []) eq
        have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body .memoryFill =
            some ⟨[.i32,.i32,.i32],[]⟩ := rfl
        have put : (r.mem s.ver).fill (val x).bits (val y).bits (val n).bits = some (r.mem z.val) := by
          rw [show (val x).bits = _ from Nat.mod_eq_of_lt (E.small r.env h.1),
            show (val y).bits = _ from Nat.mod_eq_of_lt (E.small r.env h.2.1),
            show (val n).bits = _ from Nat.mod_eq_of_lt (E.small r.env h.2.2.1)]
          exact z.property r ok
        change c.perform .memoryFill = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change c.commit _ ((r.mem s.ver).fill (val x).bits (val y).bits (val n).bits) = _
        rw [put]
        delta Cursor.commit
        simp only [eval,state,stack,h.2.2.2,Cursor.emit,Cursor.withStore,Effect.apply,q]; rfl⟩
    else none
  | _ => none

end Oath.Wasm.LLVM.Loops.T
