import Oath.Wasm.LLVM.Optimized.Leaf
import Oath.Wasm.LLVM.Optimized.Integer

/- Reconstruct the argument prefix and the exact operand suffix. A
   callee's upper bound is the stack pointer at the call, and normal
   return must restore that pointer before the caller can resume. -/
namespace Oath.Wasm.LLVM.Optimized.Context
open Loops (Image T)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def keep (c : Context) (s : T) (l : Layout) (op : Instr) (g : Loops.Laws := [])
    (valid : ∀ ρ, On c.cuts ρ → ∀ m, Loops.Valid g (model ρ m) := by
      intro _ _ _; exact Loops.empty _) : Build (c.Rule s l op) := do
  let t ← T.step c.image g s op
  return ⟨(t.val,l),fun ρ ok m live => ⟨m,live,t.property (model ρ m) (valid ρ ok m)⟩⟩

def sp (s : T) : Option Nat := do
  let v ← s.globals.head?
  guard (v.ty = .i32)
  return v.bits

def call (c : Context) (s : T) (l : Layout) (i : Nat) :
    Build (c.Rule s l (.call i)) :=
  match hit : c.image.inst.module.definition i with
  | none => none
  | some f =>
    let args := s.frame.stack.take f.sig.params.length
    let rest := s.frame.stack.drop f.sig.params.length
    let enter := F.initial f args.reverse
    if h : c.image.inst.module.signatureAt i = some f.sig ∧ args.reverse.map V.ty = f.sig.params ∧
        s.stop = none then
      let next := {s with frame := enter,calls := (s.stack rest).frame::s.calls}
      some ⟨(next,{l with ceilings := (sp s).getD c.w.top::l.ceilings}),by
        intro ρ _ m live
        refine ⟨m,⟨live.bytes,live.publicBytes,live.clean,live.arrays⟩,?_⟩
        let k := (s.machine c.image m).cursor ρ
        have ty : f.sig.effect.pop = args.map V.ty := by
          rw [Signature.effect,← h.2.1]; simp
        have q : operands f.sig.effect.pop k.frame.stack =
            some (args.map (V.eval ρ),rest.map (V.eval ρ)) := by
          rw [ty]; exact popAt (s := s) c.image ρ m (List.take_append_drop ..).symm
        have sig : k.store.module.signatureAt i = some f.sig := h.1
        have eff : effect k.store.module k.frame.fn.sig k.frame.fn.body (.call i) = some f.sig.effect := by
          delta effect; dsimp only; rw [sig]; rfl
        change k.perform (.call i) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change k.call i (args.map (V.eval ρ)) (rest.map (V.eval ρ)) = _
        simp only [Cursor.call,← List.map_reverse,T.state,next,h.2.2]
        have made : Frame.make k.store.module i (args.reverse.map (V.eval ρ)) = _ :=
          F.initial_eval hit h.2.1 ρ
        rw [made]; rfl⟩
    else none

def leave (c : Context) (s : T) (l : Layout) (explicit : Bool) :
    Build (c.Rule s l (if explicit then .ret else .finish)) :=
  match eq : s.calls with
  | [] => c.keep s l (if explicit then .ret else .finish)
  | f::fs => do
    let cap::caps := l.ceilings | none
    guard ((sp s).getD c.w.top = cap)
    if h : s.frame.fn.sig.effect.push = s.frame.stack.map V.ty ∧ s.stop = none ∧
        (explicit = true ∨ s.frame.code.length = 0 ∧ s.frame.labels.length = 0) then
      let t := {s with frame := {f with stack := s.frame.stack ++ f.stack},calls := fs}
      return ⟨(t,{l with ceilings := caps,redZone := false}),by
        intro ρ _ m live
        refine ⟨m,⟨live.bytes,live.publicBytes,live.clean,live.arrays⟩,?_⟩
        let k := (s.machine c.image m).cursor ρ
        have q : operands k.frame.fn.sig.effect.push k.frame.stack =
            some (s.frame.stack.map (V.eval ρ),[]) := by
          change operands s.frame.fn.sig.effect.push (s.frame.stack.map _) = _
          rw [h.1]; simpa only [List.append_nil,List.map_nil] using pop ρ s.frame.stack []
        have more : k.callers = f.eval ρ::fs.map (F.eval ρ) := by
          simp only [k,T.machine,W.cursor,eq,List.map_cons]
        have go : k.leave explicit = some (.tick (t.state c.image m ρ)) := by
          simp only [Cursor.leave,q,more,bind,Option.bind,T.state,t,h.2.1,T.machine,W.eval,W.cursor,
            F.eval,List.map_append]
          cases explicit <;> rfl
        rcases h.2.2 with rfl|⟨ops,labels⟩
        · exact go
        · cases explicit
          · change k.finish = _
            rw [Cursor.finish,show k.frame.code = [] from List.length_eq_zero_iff.mp ops,
              show k.frame.labels = [] from List.length_eq_zero_iff.mp labels]
            exact go
          · exact go⟩
    else none

def pair (g : Cuts) (m : Memory) (k : Nat) (t : Val) (x y : E) :
    Build fun z : E => ∀ ρ, On g ρ →
      (N.exact z).models ρ t (Numeric.two k (x.eval ρ) (y.eval ρ)) :=
  if op : k = 0x4d then
    match y with
    | .num n => some ⟨E.make .lt x (.num (n+1)),by
      intro ρ _
      subst k
      refine ⟨_,rfl,?_⟩
      rw [E.make_eval,Op.eval,E.eval,E.eval]
      simp only [Nat.lt_succ_iff]; rfl⟩
    | _ => none
  else if op : k = 0x76 then
    match y with
    | .num n => do
      let z ← right g x (n%32)
      return ⟨z.val,by
        intro ρ ok; subst k; refine ⟨_,rfl,?_⟩; rw [← z.property ρ ok]; rfl⟩
    | _ => none
  else do
    let a ← T.pair [] k t x y
    let z := simplify g a.val
    return ⟨z.val,by
      intro ρ ok
      obtain ⟨v,ev,eq⟩ := a.property (model ρ m) (Loops.empty _)
      refine ⟨v,ev,?_⟩
      rw [← z.property ρ ok]; exact eq⟩

-- Both word ABIs use the same cuts for comparisons, shifts and integer
-- normalization. This rule depends only on the current operand stack.
def binaryStack (c : Context) (k : Nat) (stack : List V) :
    Build fun out : List V => ∀ (s : W), s.frame.stack = stack → ∀ ρ, On c.cuts ρ →
      (s.cursor ρ).execute (.numeric k) = some (.tick ((s.stack out).eval ρ)) :=
  match eff : Numeric.effect k,stack with
  | some ⟨[u,v],[t]⟩,y::x::xs => do
    if h : u = y.ty ∧ v = x.ty ∧ x.e.hi < 2^x.ty.width ∧ y.e.hi < 2^y.ty.width then
      let z ← pair c.cuts c.image.mem k t x.e y.e
      return ⟨⟨t,z.val⟩::xs,by
        intro s st ρ ok
        let a := s.cursor ρ
        have args : s.frame.stack = [y,x] ++ xs := st
        have q : operands [y.ty,x.ty] a.frame.stack =
            some ([y.eval ρ,x.eval ρ],xs.map (V.eval ρ)) := by
          change operands _ (s.frame.stack.map _) = _
          rw [args]; exact pop ρ [y,x] xs
        have hit : effect a.store.module a.frame.fn.sig a.frame.fn.body (.numeric k) =
            some ⟨[y.ty,x.ty],[t]⟩ := by rw [← h.1,← h.2.1]; exact eff
        change a.perform (.numeric k) = _
        delta Cursor.perform
        rw [bind_at hit,bind_at q]
        change a.calculate _ _ (Numeric.two k (x.eval ρ).bits (y.eval ρ).bits) = _
        rw [V.bits _ h.2.2.1,V.bits _ h.2.2.2]
        exact N.correct s ρ [y,x] xs t args (z.property ρ ok)⟩
    else none
  | _,_ => none

def numeric (c : Context) (s : T) (l : Layout) (k : Nat) : Build (c.Rule s l (.numeric k)) :=
  match Numeric.effect k with
  | some ⟨[_,_],[_]⟩ => do
    let z ← c.binaryStack k s.frame.stack
    if h : s.stop = none then
      return ⟨(s.stack z.val,l),by
        intro ρ ok m live
        refine ⟨m,live,?_⟩
        simp only [T.state,T.stack,h]
        exact z.property (s.machine c.image m) rfl ρ ok⟩
    else none
  | _ => c.keep s l (.numeric k)

def test (g : Cuts) (x : E) : Build fun b => ∀ ρ, On g ρ → taken (x.eval ρ) = b :=
  match x with
  | .bin .eq (.bin .lt (.bin (.add w) a b) y) (.num 0) =>
    let l := range g a
    let r := range g b
    if h : y = a ∧ l.val.hi + r.val.hi < 2^w then
      some ⟨true,by
        intro ρ ok
        have lt := Nat.lt_of_le_of_lt (Nat.add_le_add (l.property ρ ok).2 (r.property ρ ok).2) h.2
        simp only [E.eval,Op.eval,h.1,Nat.mod_eq_of_lt lt,
          decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right ..))]
        rfl⟩
    else decideTest g (.bin .eq (.bin .lt (.bin (.add w) a b) y) (.num 0))
  | .bin .eq (.bin .eq (.bin (.band 32) a (.num 255)) (.bin (.add 32) y (.num n))) (.num 0) =>
    let r := range g y
    if h : 256 ≤ r.val.lo+n ∧ r.val.hi+n < 2^32 then
      some ⟨true,by
        intro ρ ok
        obtain ⟨lo,hi⟩ := r.property ρ ok
        have lt := Nat.lt_of_le_of_lt (Nat.add_le_add_right hi n) h.2
        have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt (a.eval ρ) (by decide : 0 < 256))
          (Nat.le_trans h.1 (Nat.add_le_add_right lo n)))
        simp only [E.eval,Op.eval,show (255 : Nat) = 2^8-1 from rfl,mask 32 _ 8 (by decide),
          Nat.mod_eq_of_lt lt,show (2^8 : Nat) = 256 from rfl,decide_eq_false ne]
        rfl⟩
    else none
  | v => decideTest g v

def branch (c : Context) (s : T) (l : Layout) (op : Instr) : Build (c.Rule s l op) := do
  let v::_ := s.frame.stack | none
  let b ← test c.cuts v.e
  c.keep s l op [.test v.e b.val] (by
    intro ρ ok m
    exact Loops.cons.mpr ⟨b.property ρ ok,Loops.empty _⟩)

def step (c : Context) (s : T) (l : Layout) (op : Instr) : Build (c.Rule s l op) :=
  match op with
  | .access 0x2d a => c.load s l a
  | .access 0x3a a => c.store s l a
  | .access 0x36 a => c.report s l a
  | .simd 12 (.raw bs) => c.literal s l bs
  | .simd 11 (.memory arg) => c.clear s l arg
  | .memoryFill => c.bulk s l false
  | .memoryCopy => c.bulk s l true
  | .numeric k => c.numeric s l k
  | .call i => if l.redZone then none else c.call s l i
  | .ret => c.leave s l true
  | .finish => if s.frame.labels.isEmpty then c.leave s l false else c.keep s l .finish
  | .globalSet 0 => do
    let ⟨.i32,.num a⟩::_ := s.frame.stack | none
    guard (!l.redZone ∧ c.w.low ≤ a ∧ a ≤ l.ceiling c.w ∧ a ≤ c.w.top ∧ a < 2^32 ∧ a%16 = 0)
    c.keep s l (.globalSet 0)
  | .brIf i => c.branch s l (.brIf i)
  | .select none => c.branch s l (.select none)
  | .localGet i => c.keep s l (.localGet i)
  | .localSet i => c.keep s l (.localSet i)
  | .localTee i => c.keep s l (.localTee i)
  | .int32 n => c.keep s l (.int32 n)
  | .int64 n => c.keep s l (.int64 n)
  | .block t => c.keep s l (.block t)
  | .loop t => c.keep s l (.loop t)
  | .br i => c.keep s l (.br i)
  | .globalGet 0 => c.keep s l (.globalGet 0)
  | .unreachable => c.keep s l .unreachable
  | _ => none

def issueAt (c : Context) (s : T) (l : Layout) :
    Build fun z : T × Layout => ∀ ρ, On c.cuts ρ → ∀ m, Live c.image c.w c.spec l ρ m →
      ∃ u, Live c.image c.w c.spec z.2 ρ u ∧
        issue (s.state c.image m ρ) = some (.tick (z.1.state c.image u ρ)) :=
  match eq : s.frame.code with
  | [] => none
  | op::ops => do
    let v ← c.step (s.code ops) l op
    let p := c.image
    if h : s.stop = none ∧ p.inst.poisoned = false ∧ (s.sample p).typed ∧ (v.val.1.sample p).typed then
      return ⟨v.val,by
        intro ρ ok m live
        obtain ⟨u,good,step⟩ := v.property ρ ok m live
        refine ⟨u,good,?_⟩
        have first := s.typed p (model ρ m) (fun _ => live.fits)
        have last := v.val.1.typed p (model ρ u) (fun _ => good.fits)
        apply Structural.issuing (first.trans h.2.2.1) (last.trans h.2.2.2)
          ((s.out p (model ρ m)).trans (v.val.1.out p (model ρ u)).symm).symm
        have healthy : (s.eval p (model ρ m)).store.poisoned = false := by
          simp only [T.eval,T.state,h.1]; exact h.2.1
        rw [dispatch,healthy]
        simp only [T.eval,T.state,h.1,T.machine,W.eval,W.cursor,Cursor.state,F.eval,eq]
        exact step⟩
    else none

end Oath.Wasm.LLVM.Optimized.Context
