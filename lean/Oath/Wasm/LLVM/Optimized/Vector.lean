import Oath.Wasm.LLVM.Optimized.Lanes
import Oath.Wasm.LLVM.Loops.Memory

namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

inductive Calc where
  | exact (v : V)
  | produce (q : Q)

def Calc.ty : Calc → Val | .exact v => v.ty | .produce _ => .v128
def Calc.value (ρ : Env) : Calc → Calculation
  | .exact v => .exact (v.e.eval ρ)
  | .produce q => .arithmetic .f32 (q.raw.eval ρ)

def Calc.plan (s : W) (ρ : Env) : Calc → Plan
  | .exact v => .tick ((s.push v).eval ρ)
  | .produce q => .produce (s.cursor ρ) .f32 .v128 (q.raw.eval ρ)

def arith (x y : Q) (k : Nat) := x.zip (E.bin (.fp .f32 k)) y
def gt (x y : Q) := (arith x y 25).map Q.mask

theorem arith_ok (x y : Q) (k : Nat) : (arith x y k).ok := by
  simp only [arith,Q.zip,Q.ok,E.hi,Op.max]
  decide

theorem arith_eval (ρ : Env) {x y : Q} (hx : x.ok) (hy : y.ok) (k : Nat) :
    V128.build 32 (fun i => FP.f32.binary k (laneBits 32 (x.raw.eval ρ) i)
      (laneBits 32 (y.raw.eval ρ) i)) = (arith x y k).raw.eval ρ := by
  apply Q.build ρ (arith_ok ..)
  intro i hi
  rw [Q.lane ρ hx _ hi,Q.lane ρ hy _ hi]
  revert i
  exact Q.four rfl rfl rfl rfl

theorem gt_eval (ρ : Env) {x y : Q} (hx : x.ok) (hy : y.ok) :
    V128.build 32 (fun i => if FP.f32.predicate 25 (laneBits 32 (x.raw.eval ρ) i)
      (laneBits 32 (y.raw.eval ρ) i) then 2^32-1 else 0) = (gt x y).raw.eval ρ := by
  have ok : (gt x y).ok := by
    simp only [gt,arith,Q.map,Q.zip,Q.ok,Q.mask,E.hi,Op.max]
    exact decide_eq_true ⟨Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)⟩
  apply Q.build ρ ok
  intro i hi
  rw [Q.lane ρ hx _ hi,Q.lane ρ hy _ hi]
  have eq (a b : E) : (if FP.f32.predicate 25 (a.eval ρ) (b.eval ρ) then 2^32-1 else 0) =
      (Q.mask (.bin (.fp .f32 25) a b)).eval ρ := by
    change _ = (2^32-1)*(FP.f32.predicate 25 (a.eval ρ) (b.eval ρ)).toNat % 2^32
    cases FP.f32.predicate 25 (a.eval ρ) (b.eval ρ) <;> rfl
  revert i
  exact Q.four (eq ..) (eq ..) (eq ..) (eq ..)

def binary (x y : Q) (hx : x.ok) (hy : y.ok) (k : Nat) :
    Build fun r : Calc => ∀ ρ, V128.two k (x.raw.eval ρ) (y.raw.eval ρ) = r.value ρ :=
  match k with
  | 0xe4 => some ⟨.produce (arith x y 16),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 16)⟩
  | 0xe5 => some ⟨.produce (arith x y 17),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 17)⟩
  | 0xe6 => some ⟨.produce (arith x y 18),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 18)⟩
  | 0x44 => some ⟨.exact ⟨.v128,(gt x y).raw⟩,fun ρ => congrArg Calculation.exact (gt_eval ρ hx hy)⟩
  | 0x4e => some ⟨.exact ⟨.v128,(x.zip (E.bin (.band 32)) y).raw⟩,
      fun ρ => congrArg Calculation.exact (Q.band ρ hx hy)⟩
  | _ => none

def constant (n : Nat) : Q := ⟨.num (laneBits 32 n 0),.num (laneBits 32 n 1),
  .num (laneBits 32 n 2),.num (laneBits 32 n 3)⟩

def calculate (k : Nat) (arg : VectorArg) (args : List V) :
    Build fun r : Calc => ∀ ρ, V128.evaluate k arg (args.map (V.eval ρ)) = some (r.value ρ) :=
  match k,arg,args with
  | 12,.raw bs,[] =>
    let q := constant (little bs)
    if h : little bs = q.raw.eval blank then
      some ⟨.exact ⟨.v128,q.raw⟩,fun _ => congrArg (some ∘ Calculation.exact) h⟩
    else none
  | 0x11,.plain,[⟨.i32,x⟩] | 0x13,.plain,[⟨.f32,x⟩] =>
    if h : x.hi < 2^32 then
      some ⟨.exact ⟨.v128,(Q.splat x).raw⟩,by
        intro ρ
        have ok : (Q.splat x).ok := decide_eq_true ⟨h,h,h,h⟩
        have eq := Q.build ρ ok (fun _ => x.eval ρ) (Q.four rfl rfl rfl rfl)
        change some (Calculation.exact (V128.build 32 (fun _ => x.eval ρ % 2^32))) = _
        rw [Nat.mod_eq_of_lt (E.small ρ h),eq]; rfl⟩
    else none
  | 0x1f,.lane i,[⟨.v128,v⟩] => do
    let q ← Q.parse v
    if hi : i < 4 then
      return ⟨.exact ⟨.f32,q.val.atLane i⟩,by
        intro ρ
        change some (Calculation.exact (laneBits 32 (v.eval ρ % 2^128) i)) = _
        simp only [← q.property.1,Nat.mod_eq_of_lt (Q.packed ρ q.property.2).2,
          Q.lane ρ q.property.2 i hi]; rfl⟩
    else none
  | k,.plain,[⟨.v128,b⟩,⟨.v128,a⟩] => do
    let x ← Q.parse a
    let y ← Q.parse b
    let r ← binary x.val y.val x.property.2 y.property.2 k
    return ⟨r.val,by
      intro ρ
      change some (V128.two k (a.eval ρ % 2^128) (b.eval ρ % 2^128)) = _
      simp only [← x.property.1,← y.property.1,Nat.mod_eq_of_lt (Q.packed ρ x.property.2).2,
        Nat.mod_eq_of_lt (Q.packed ρ y.property.2).2,r.property]⟩
  | _,_,_ => none

theorem Calc.correct (s : W) (ρ : Env) (args rest : List V) (eq : s.frame.stack = args ++ rest)
    (r : Calc) :
    (s.cursor ρ).calculate ⟨args.map V.ty,[r.ty]⟩ (rest.map (V.eval ρ)) (r.value ρ) =
      some (r.plan (s.stack rest) ρ) := by
  cases r with
  | produce => rfl
  | exact v =>
    exact N.correct s ρ args rest v.ty eq (n := .exact v.e)
      (c := .exact (v.e.eval ρ)) ⟨_,rfl,rfl⟩

def registerArg : VectorArg → Bool
  | .plain | .raw _ | .lane _ => true
  | _ => false

def vectorRule (s : W) (k : Nat) (arg : VectorArg) :
    Build fun r : W × Calc => ∀ ρ,
      (s.cursor ρ).execute (.simd k arg) = some (r.2.plan r.1 ρ) := do
  let e ← V128.effect k arg
  let args := s.frame.stack.take e.pop.length
  let rest := s.frame.stack.drop e.pop.length
  let r ← calculate k arg args
  if h : V128.effect k arg = some ⟨args.map V.ty,[r.val.ty]⟩ ∧ registerArg arg then
    return ⟨(s.stack rest,r.val),by
      intro ρ
      let c := s.cursor ρ
      have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.simd k arg) =
          some ⟨args.map V.ty,[r.val.ty]⟩ := h.1
      have eq : s.frame.stack = args ++ rest := (List.take_append_drop ..).symm
      have p : operands (args.map V.ty) c.frame.stack =
          some (args.map (V.eval ρ),rest.map (V.eval ρ)) := by
        change operands _ (s.frame.stack.map _) = _
        rw [eq]; exact pop ρ args rest
      change c.perform (.simd k arg) = _
      delta Cursor.perform
      rw [bind_at eff,bind_at p]
      have eval := r.property ρ
      have good := Calc.correct s ρ args rest eq r.val
      have plan := (bind_at eval (c.calculate ⟨args.map V.ty,[r.val.ty]⟩
        (rest.map (V.eval ρ)))).trans good
      have allowed := h.2
      cases arg <;> first | exact plan | contradiction⟩
  else none

end Oath.Wasm.LLVM.Optimized
