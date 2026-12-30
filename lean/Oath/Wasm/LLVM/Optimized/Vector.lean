import Oath.Wasm.LLVM.Optimized.Double
import Oath.Wasm.LLVM.Loops.Memory

namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP bits)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

inductive Calc where
  | exact (v : V)
  | produce (q : Q)
  | double (d : D)

def Calc.ty : Calc → Val | .exact v => v.ty | _ => .v128
def Calc.value (ρ : Env) : Calc → Calculation
  | .exact v => .exact (v.e.eval ρ)
  | .produce q => .arithmetic .f32 (q.raw.eval ρ)
  | .double d => .arithmetic .f64 (d.raw.eval ρ)

def Calc.plan (s : W) (ρ : Env) : Calc → Plan
  | .exact v => .tick ((s.push v).eval ρ)
  | .produce q => .produce (s.cursor ρ) .f32 .v128 (q.raw.eval ρ)
  | .double d => .produce (s.cursor ρ) .f64 .v128 (d.raw.eval ρ)

def arith (x y : Q) (k : Nat) := x.zip (E.bin (.fp .f32 k)) y
def masks (x y : Q) (k : Nat) := (arith x y k).map Q.mask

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

theorem masks_eval (ρ : Env) {x y : Q} (hx : x.ok) (hy : y.ok) (k : Nat) (h : 21 ≤ k) :
    V128.build 32 (fun i => if FP.f32.predicate k (laneBits 32 (x.raw.eval ρ) i)
      (laneBits 32 (y.raw.eval ρ) i) then 2^32-1 else 0) = (masks x y k).raw.eval ρ := by
  have ok : (masks x y k).ok := by
    simp only [masks,arith,Q.map,Q.zip,Q.ok,Q.mask,E.hi,Op.max]
    exact decide_eq_true ⟨Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide),
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)⟩
  apply Q.build ρ ok
  intro i hi
  rw [Q.lane ρ hx _ hi,Q.lane ρ hy _ hi]
  revert i
  exact Q.four (cmp_mask ρ .f32 k h _ _) (cmp_mask ρ .f32 k h _ _)
    (cmp_mask ρ .f32 k h _ _) (cmp_mask ρ .f32 k h _ _)

def binary (x y : Q) (hx : x.ok) (hy : y.ok) (k : Nat) :
    Build fun r : Calc => ∀ ρ, V128.two k (x.raw.eval ρ) (y.raw.eval ρ) = r.value ρ :=
  match k with
  | 0xe4 => some ⟨.produce (arith x y 16),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 16)⟩
  | 0xe5 => some ⟨.produce (arith x y 17),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 17)⟩
  | 0xe6 => some ⟨.produce (arith x y 18),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 18)⟩
  | 0xe7 => some ⟨.produce (arith x y 19),fun ρ => congrArg (Calculation.arithmetic .f32)
      (arith_eval ρ hx hy 19)⟩
  | 0x41 => some ⟨.exact ⟨.v128,(masks x y 21).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 21 (by decide))⟩
  | 0x42 => some ⟨.exact ⟨.v128,(masks x y 22).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 22 (by decide))⟩
  | 0x43 => some ⟨.exact ⟨.v128,(masks x y 23).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 23 (by decide))⟩
  | 0x44 => some ⟨.exact ⟨.v128,(masks x y 25).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 25 (by decide))⟩
  | 0x45 => some ⟨.exact ⟨.v128,(masks x y 24).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 24 (by decide))⟩
  | 0x46 => some ⟨.exact ⟨.v128,(masks x y 26).raw⟩,fun ρ =>
      congrArg Calculation.exact (masks_eval ρ hx hy 26 (by decide))⟩
  | 0x4e => some ⟨.exact ⟨.v128,(x.zip (E.bin (.band 32)) y).raw⟩,
      fun ρ => congrArg Calculation.exact (Q.band ρ hx hy)⟩
  | _ => none

def D.binary (x y : D) (hx : x.ok) (hy : y.ok) (k : Nat) :
    Build fun r : Calc => ∀ ρ, V128.two k (x.raw.eval ρ) (y.raw.eval ρ) = r.value ρ :=
  match k with
  | 0xf0 => some ⟨.double (x.arith y 16),fun ρ => congrArg (Calculation.arithmetic .f64)
      (D.arith_eval ρ hx hy 16)⟩
  | 0xf1 => some ⟨.double (x.arith y 17),fun ρ => congrArg (Calculation.arithmetic .f64)
      (D.arith_eval ρ hx hy 17)⟩
  | 0xf2 => some ⟨.double (x.arith y 18),fun ρ => congrArg (Calculation.arithmetic .f64)
      (D.arith_eval ρ hx hy 18)⟩
  | 0xf3 => some ⟨.double (x.arith y 19),fun ρ => congrArg (Calculation.arithmetic .f64)
      (D.arith_eval ρ hx hy 19)⟩
  | 0x47 => some ⟨.exact ⟨.v128,(x.arith y 21).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 21 (by decide))⟩
  | 0x48 => some ⟨.exact ⟨.v128,(x.arith y 22).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 22 (by decide))⟩
  | 0x49 => some ⟨.exact ⟨.v128,(x.arith y 23).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 23 (by decide))⟩
  | 0x4a => some ⟨.exact ⟨.v128,(x.arith y 25).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 25 (by decide))⟩
  | 0x4b => some ⟨.exact ⟨.v128,(x.arith y 24).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 24 (by decide))⟩
  | 0x4c => some ⟨.exact ⟨.v128,(x.arith y 26).masks.raw⟩,fun ρ =>
      congrArg Calculation.exact (D.cmp_eval ρ hx hy 26 (by decide))⟩
  | 0x4e => some ⟨.exact ⟨.v128,(x.andLanes y).raw⟩,
      fun ρ => congrArg Calculation.exact (D.band ρ hx hy)⟩
  | _ => none

def constant (n : Nat) : Q := ⟨.num (laneBits 32 n 0),.num (laneBits 32 n 1),
  .num (laneBits 32 n 2),.num (laneBits 32 n 3)⟩

def quad (e : E) : Build fun x : Q => x.ok ∧ ∀ ρ, e.eval ρ % 2^128 = x.raw.eval ρ :=
  match e with
  | .num n =>
    let q := constant n
    if h : q.ok ∧ n % 2^128 = q.raw.eval blank then some ⟨q,h.1,fun _ => h.2⟩ else none
  | v => do
    let q ← Q.parse v
    return ⟨q.val,q.property.2,by
      intro ρ; simp only [← q.property.1,Nat.mod_eq_of_lt (Q.packed ρ q.property.2).2]⟩

def calculate (k : Nat) (arg : VectorArg) (args : List V) :
    Build fun r : Calc => ∀ ρ, V128.evaluate k arg (args.map (V.eval ρ)) = some (r.value ρ) :=
  match k,arg,args with
  | 12,.raw bs,[] => some ⟨.exact ⟨.v128,.num (little bs)⟩,fun _ => rfl⟩
  | 0x11,.plain,[⟨.i32,x⟩] | 0x13,.plain,[⟨.f32,x⟩] =>
    if h : x.hi < 2^32 then
      some ⟨.exact ⟨.v128,(Q.splat x).raw⟩,by
        intro ρ
        have ok : (Q.splat x).ok := decide_eq_true ⟨h,h,h,h⟩
        have eq := Q.build ρ ok (fun _ => x.eval ρ) (Q.four rfl rfl rfl rfl)
        change some (Calculation.exact (V128.build 32 (fun _ => x.eval ρ % 2^32))) = _
        rw [Nat.mod_eq_of_lt (E.small ρ h),eq]; rfl⟩
    else none
  | 0x12,.plain,[⟨.i64,x⟩] | 0x14,.plain,[⟨.f64,x⟩] =>
    if h : x.hi < 2^64 then
      some ⟨.exact ⟨.v128,(D.splat x).raw⟩,by
        intro ρ
        have ok : (D.splat x).ok := decide_eq_true ⟨h,h⟩
        have eq := D.build ρ ok (fun _ => x.eval ρ) (D.two rfl rfl)
        change some (Calculation.exact (V128.build 64 (fun _ => x.eval ρ % 2^64))) = _
        rw [Nat.mod_eq_of_lt (E.small ρ h),eq]; rfl⟩
    else none
  | 0x1f,.lane i,[⟨.v128,v⟩] => do
    let q ← quad v
    if hi : i < 4 then
      return ⟨.exact ⟨.f32,q.val.atLane i⟩,by
        intro ρ
        change some (Calculation.exact (laneBits 32 (v.eval ρ % 2^128) i)) = _
        rw [q.property.2,Q.lane ρ q.property.1 i hi]; rfl⟩
    else none
  | 0x21,.lane i,[⟨.v128,v⟩] => do
    let d ← D.parse v
    if hi : i < 2 then
      return ⟨.exact ⟨.f64,d.val.atLane i⟩,by
        intro ρ
        change some (Calculation.exact (laneBits 64 (v.eval ρ % 2^128) i)) = _
        rw [d.property.2,D.lane ρ d.property.1 i hi]; rfl⟩
    else none
  | 0x52,.plain,[⟨.v128,m⟩,⟨.v128,b⟩,⟨.v128,a⟩] => do
    -- A raw constant can be parsed at either width. Commit to a lane
    -- layout only when every operand admits the same decomposition.
    match D.parse m,D.parse a,D.parse b with
    | some z,some x,some y =>
      return ⟨.exact ⟨.v128,(D.mix z.val x.val y.val).raw⟩,by
        intro ρ
        change some (Calculation.exact (bits (· && ·) 128 (a.eval ρ % 2^128) (m.eval ρ % 2^128) +
          bits (fun v t => v && !t) 128 (b.eval ρ % 2^128) (m.eval ρ % 2^128))) = _
        rw [z.property.2,x.property.2,y.property.2,D.mixed ρ x.property.1 y.property.1 z.property.1]
        rfl⟩
    | _,_,_ =>
      let z ← quad m
      let x ← quad a
      let y ← quad b
      return ⟨.exact ⟨.v128,(Q.mix z.val x.val y.val).raw⟩,by
        intro ρ
        change some (Calculation.exact (bits (· && ·) 128 (a.eval ρ % 2^128) (m.eval ρ % 2^128) +
          bits (fun v t => v && !t) 128 (b.eval ρ % 2^128) (m.eval ρ % 2^128))) = _
        rw [z.property.2,x.property.2,y.property.2,Q.mixed ρ x.property.1 y.property.1 z.property.1]
        rfl⟩
  | k,.plain,[⟨.v128,b⟩,⟨.v128,a⟩] => do
    let doubles := decide (k ≥ 0xf0 ∨ 0x47 ≤ k ∧ k ≤ 0x4c ∨ k = 0x4e)
    match doubles,D.parse a,D.parse b with
    | true,some x,some y =>
      let r ← D.binary x.val y.val x.property.1 y.property.1 k
      return ⟨r.val,by
        intro ρ
        change some (V128.two k (a.eval ρ % 2^128) (b.eval ρ % 2^128)) = _
        rw [x.property.2,y.property.2,r.property]⟩
    | _,_,_ =>
      let x ← quad a
      let y ← quad b
      let r ← binary x.val y.val x.property.1 y.property.1 k
      return ⟨r.val,by
        intro ρ
        change some (V128.two k (a.eval ρ % 2^128) (b.eval ρ % 2^128)) = _
        rw [x.property.2,y.property.2,r.property]⟩
  | _,_,_ => none

theorem Calc.correct (s : W) (ρ : Env) (args rest : List V) (eq : s.frame.stack = args ++ rest)
    (r : Calc) :
    (s.cursor ρ).calculate ⟨args.map V.ty,[r.ty]⟩ (rest.map (V.eval ρ)) (r.value ρ) =
      some (r.plan (s.stack rest) ρ) := by
  cases r with
  | produce | double => rfl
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
