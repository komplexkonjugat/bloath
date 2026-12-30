import Oath.Wasm.LLVM.Optimized.Registers

namespace Oath.Wasm.LLVM.Optimized.File
open BIR (Loc)
open BIR.Generic (FP Simd Datum Paired Produced)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def f2 : Simd := ⟨.f64,2⟩

def doubles (s : File) (j : Loc) :
    Build fun d : D => d.ok ∧ ∀ ρ, f2.read (s.eval ρ) j = some (d.eval ρ) :=
  match h : s.get j with
  | some (.doubles d) =>
    if ok : d.ok then some ⟨d,ok,by
      intro ρ
      have get : (s.eval ρ).frame.get j = some (.lanes .f64 (d.eval ρ)) := by
        simp only [eval,h]; rfl
      delta Simd.read
      rw [bind_at get]
      change (guard ((d.eval ρ).all (· < 2^64)) >>= fun _ => some (d.eval ρ)) = _
      rw [D.fit ρ ok]; rfl⟩
    else none
  | _ => none

def pair (s : File) (j : Nat) :
    Build fun d : D => ∀ ρ, f2.arrayWords (s.eval ρ) j = some (d.eval ρ) :=
  match h : s.get (.reg j) with
  | some (.pair d) =>
    if ok : d.ok then some ⟨d,by
      intro ρ
      have get : (s.eval ρ).frame.get (.reg j) = some ((Data.pair d).eval ρ) := by
        simp only [eval,h]; rfl
      delta Simd.arrayWords
      rw [bind_at get]
      change (guard ((d.eval ρ).all (· < 2^64)) >>= fun _ => some (d.eval ρ)) = _
      rw [D.fit ρ ok]; rfl⟩
    else none
  | _ => none

def bits (s : File) (j : Nat) :
    Build fun d : D => ∀ ρ, Simd.readMask 2 (s.eval ρ) j = some (d.eval ρ) ∧
      (d.eval ρ).all (· < 2) :=
  match h : s.get (.reg j) with
  | some (.bits d) =>
    if b : comparison d.a ∧ comparison d.b then some ⟨d,by
      intro ρ
      have ok : (d.eval ρ).all (· < 2) := by simp [D.eval,bit ρ b.1,bit ρ b.2]
      have get : (s.eval ρ).frame.get (.reg j) = some (Simd.mask (d.eval ρ)) := by
        simp [eval,h,Data.eval]
      have rebuilt : Simd.maskWords 2 (Simd.mask (d.eval ρ)) = some (d.eval ρ) := rfl
      exact ⟨by simp only [Simd.readMask,get,rebuilt,bind,Option.bind,guard,ok,ite_true]; rfl,ok⟩⟩
    else none
  | _ => none

theorem choosePair (ρ : Env) (m x y : D) (ok : (m.eval ρ).all (· < 2)) (hx : x.ok) (hy : y.ok) :
    Simd.select (m.eval ρ) (x.eval ρ) (y.eval ρ) = (D.mix m.masks x y).eval ρ := by
  simp only [D.eval,List.all_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨a,b⟩ := D.small ρ hx
  obtain ⟨c,d⟩ := D.small ρ hy
  simp only [D.mix,D.masks,D.eval,blend_eval ρ _ ok.1 a c,blend_eval ρ _ ok.2.1 b d]
  rfl

def paired (g : Groups) (k : Nat) (x y : D) :
    Build fun r : D × Groups => ∀ ρ, Holds g ρ →
      Paired (Produced .f64) ((x.eval ρ).zipWith (FP.f64.binary k) (y.eval ρ)) (r.1.eval ρ) ∧
        Holds r.2 ρ :=
  match g with
  | [a,b]::rs => do
    let u ← sample .f64 k x.a y.a a
    let v ← sample .f64 k x.b y.b b
    return ⟨(⟨u.val,v.val⟩,rs),by
      intro ρ ok
      obtain ⟨t,tail⟩ := split ok
      exact ⟨.cons (u.property ρ (t _ (.head _))) (.cons (v.property ρ (t _ (.tail _ (.head _))))
        .nil),tail⟩⟩
  | _ => none

def simd64 (s : File) (g : Groups) (op : Simd.Op) :
    Build fun z : Data × Groups => ∀ ρ, Holds g ρ →
      ∃ v, f2.eval (s.eval ρ) op = some v ∧ f2.Choice op v (z.1.eval ρ) ∧ Holds z.2 ρ :=
  match op with
  | .move j take => do
    let x ← s.doubles j
    return ⟨(.doubles x.val,g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      have yes : f2.valid (.move j take) = true := rfl
      simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2]; rfl⟩
  | .splat j => do
    let x ← s.operand j 64
    return ⟨(.doubles (D.splat x.val),g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      change (BIR.Generic.operand (s.eval ρ) 64 j >>= fun n =>
        some (Datum.lanes .f64 (List.replicate 2 n))) = _
      rw [x.property]; rfl⟩
  | .fromArray j => do
    let x ← s.pair j
    return ⟨(.doubles x.val,g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      change (f2.arrayWords (s.eval ρ) j >>= fun ns => some (Datum.lanes .f64 ns)) = _
      rw [x.property]; rfl⟩
  | .binary k i j => do
    let x ← s.doubles (.reg i)
    let y ← s.doubles (.reg j)
    if cmp : 21 ≤ k ∧ k ≤ 26 then
      return ⟨(.bits (x.val.arith y.val k),g),by
        intro ρ h
        refine ⟨_,?_,.same,h⟩
        have yes : f2.valid (.binary k i j) = true :=
          Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true (Or.inr cmp)⟩
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2,y.property.2,cmp.1]
        rfl⟩
    else if range : 16 ≤ k ∧ k ≤ 19 then
      let r ← paired g k x.val y.val
      return ⟨(.doubles r.val.1,r.val.2),by
        intro ρ ok
        obtain ⟨pairs,tail⟩ := r.property ρ ok
        refine ⟨_,?_,.binary rfl range pairs,tail⟩
        have yes : f2.valid (.binary k i j) = true :=
          Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true (Or.inl range)⟩
        have lt : ¬21 ≤ k := Nat.not_le_of_lt (Nat.lt_of_le_of_lt range.2 (by decide))
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2,y.property.2,
          ite_eq_right lt]; rfl⟩
    else none
  | .select i j k => do
    let m ← s.bits i
    let x ← s.doubles (.reg j)
    let y ← s.doubles (.reg k)
    let result := if y.val = D.splat (.num 0) then m.val.masks.andLanes x.val
      else D.mix m.val.masks x.val y.val
    return ⟨(.doubles result,g),by
      intro ρ ok
      refine ⟨_,?_,.same,ok⟩
      have yes : f2.valid (.select i j k) = true := rfl
      obtain ⟨read,valid⟩ := m.property ρ
      have count : f2.count = 2 := rfl
      have same : Simd.select (m.val.eval ρ) (x.val.eval ρ) (y.val.eval ρ) = result.eval ρ := by
        unfold result
        split
        · next zero =>
          simp only [D.eval,List.all_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
          obtain ⟨a,b⟩ := D.small ρ x.property.1
          simp only [zero,D.splat,D.eval,D.andLanes,D.masks,D.choose_eval ρ valid.1 a,
            D.choose_eval ρ valid.2.1 b]; rfl
        · exact choosePair ρ _ _ _ valid x.property.1 y.property.1
      simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,count,read,x.property.2,y.property.2,
        same]; rfl⟩
  | .reduceAdd j => do
    let x ← s.doubles (.reg j)
    let r ← scalar g .f64 16 x.val.a x.val.b
    return ⟨(.word r.val.1,r.val.2),by
      intro ρ ok
      obtain ⟨choice,tail⟩ := r.property ρ ok
      refine ⟨_,?_,.sum rfl (by decide) choice,tail⟩
      have yes : f2.valid (.reduceAdd j) = true := rfl
      simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2]; rfl⟩

end Oath.Wasm.LLVM.Optimized.File
