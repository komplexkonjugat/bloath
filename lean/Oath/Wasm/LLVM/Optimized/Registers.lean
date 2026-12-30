import Oath.Wasm.LLVM.Optimized.Replies

/- Reconstruct the linked register file at every BIR PC. The cell kinds
   are distinct even though Wasm transports all of them as bits.
   No arithmetic reply is available for a move, bitcast or select. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR (Loc)
open BIR.Generic (FP Simd Datum)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def f4 : Simd := ⟨.f32,4⟩

inductive Data where
  | word (e : E)
  | vec (q : Q)
  | array (q : Q)
  | mask (q : Q)
  | doubles (d : D)
  | pair (d : D)
  | bits (d : D)

def Data.eval (ρ : Env) : Data → Datum
  | .word e => .word (e.eval ρ)
  | .vec q => .lanes .f32 (q.eval ρ)
  | .array q => .owned 32 4 (BIR.Generic.sliceWord (q.eval ρ))
  | .mask q => Simd.mask (q.eval ρ)
  | .doubles d => .lanes .f64 (d.eval ρ)
  | .pair d => .owned 64 2 (BIR.Generic.sliceWord (d.eval ρ))
  | .bits d => Simd.mask (d.eval ρ)

structure File where
  id : Nat
  pc : Nat
  get : Loc → Option Data

namespace File

def eval (s : File) (ρ : Env) : BIR.Generic.State :=
  ⟨s.id,⟨0,s.pc,fun j => (s.get j).map (Data.eval ρ)⟩,[]⟩

def write (s : File) (d : Loc) (v : Data) (kill : Option Loc := none) : File :=
  {s with pc := s.pc+1,get := fun j =>
    if j = d then some v else if some j = kill then none else s.get j}

theorem write_eval (ρ : Env) (s : File) (d : Loc) (v : Data) (kill : Option Loc) :
    (s.write d v kill).eval ρ = (s.eval ρ).write d (v.eval ρ) kill := by
  unfold write eval BIR.Stack.write BIR.Frame.write
  simp only
  congr 2
  funext j
  split <;> first | rfl | split <;> rfl

def read (s : File) (j : Loc) :
    Build fun v : Data => ∀ ρ, (s.eval ρ).frame.get j = some (v.eval ρ) :=
  match h : s.get j with
  | some v => some ⟨v,fun _ => congrArg (Option.map _) h⟩
  | none => none

def word (s : File) (j : Loc) (w : Nat) :
    Build fun e : E => e.hi < 2^w ∧ ∀ ρ, (s.eval ρ).frame.get j = some (.word (e.eval ρ)) :=
  match h : s.get j with
  | some (.word e) =>
    if ok : e.hi < 2^w then some ⟨e,ok,by intro ρ; simp [eval,h,Data.eval]⟩ else none
  | _ => none

def operand (s : File) (j w : Nat) :
    Build fun e : E => ∀ ρ, BIR.Generic.operand (s.eval ρ) w j = some (e.eval ρ) := do
  let e ← s.word (.reg j) w
  return ⟨e.val,by
    intro ρ
    simp [BIR.Generic.operand,BIR.Generic.word,e.property.2,Datum.asWord,guard,E.small ρ e.property.1]⟩

def lanes (s : File) (j : Loc) :
    Build fun q : Q => q.ok ∧ ∀ ρ, f4.read (s.eval ρ) j = some (q.eval ρ) :=
  match h : s.get j with
  | some (.vec q) =>
    if ok : q.ok then some ⟨q,ok,by
      intro ρ
      have get : (s.eval ρ).frame.get j = some (.lanes .f32 (q.eval ρ)) := by
        simp only [eval,h]; rfl
      delta Simd.read
      rw [bind_at get]
      change (guard ((q.eval ρ).all (· < 2^32)) >>= fun _ => some (q.eval ρ)) = _
      rw [Q.fit ρ ok]; rfl⟩
    else none
  | _ => none

def array (s : File) (j : Nat) :
    Build fun q : Q => ∀ ρ, f4.arrayWords (s.eval ρ) j = some (q.eval ρ) :=
  match h : s.get (.reg j) with
  | some (.array q) =>
    if ok : q.ok then some ⟨q,by
      intro ρ
      have get : (s.eval ρ).frame.get (.reg j) = some ((Data.array q).eval ρ) := by
        simp only [eval,h]; rfl
      delta Simd.arrayWords
      rw [bind_at get]
      change (guard ((q.eval ρ).all (· < 2^32)) >>= fun _ => some (q.eval ρ)) = _
      rw [Q.fit ρ ok]; rfl⟩
    else none
  | _ => none

def comparison : E → Bool
  | .bin (.fp _ k) _ _ => decide (21 ≤ k)
  | _ => false

theorem bit (ρ : Env) {x : E} (h : comparison x) : x.eval ρ < 2 := by
  unfold comparison at h
  split at h
  · exact cmp_bit ρ _ _ (of_decide_eq_true h) _ _
  · contradiction

def mask (s : File) (j : Nat) :
    Build fun q : Q => ∀ ρ, Simd.readMask 4 (s.eval ρ) j = some (q.eval ρ) ∧
      (q.eval ρ).all (· < 2) :=
  match h : s.get (.reg j) with
  | some (.mask q) =>
    if b : comparison q.a ∧ comparison q.b ∧ comparison q.c ∧ comparison q.d then some ⟨q,by
      intro ρ
      have ok : (q.eval ρ).all (· < 2) := by
        simp [Q.eval,bit ρ b.1,bit ρ b.2.1,bit ρ b.2.2.1,bit ρ b.2.2.2]
      have get : (s.eval ρ).frame.get (.reg j) = some (Simd.mask (q.eval ρ)) := by
        simp [eval,h,Data.eval]
      have rebuilt : Simd.maskWords 4 (Simd.mask (q.eval ρ)) = some (q.eval ρ) := rfl
      exact ⟨by simp only [Simd.readMask,get,rebuilt,bind,Option.bind,guard,ok,ite_true]; rfl,ok⟩⟩
    else none
  | _ => none

theorem select (ρ : Env) (m x : Q) (ok : (m.eval ρ).all (· < 2)) (raw : x.ok) :
    Simd.select (m.eval ρ) (x.eval ρ) [0,0,0,0] = (m.zip Q.choose x).eval ρ := by
  simp only [Q.eval,List.all_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d⟩ := Q.small ρ raw
  simp only [Q.zip,Q.eval,Q.choose_eval ρ ok.1 a,Q.choose_eval ρ ok.2.1 b,
    Q.choose_eval ρ ok.2.2.1 c,Q.choose_eval ρ ok.2.2.2.1 d]
  rfl

theorem choose (ρ : Env) (m x y : Q) (ok : (m.eval ρ).all (· < 2)) (hx : x.ok) (hy : y.ok) :
    Simd.select (m.eval ρ) (x.eval ρ) (y.eval ρ) = (Q.mix (m.map Q.mask) x y).eval ρ := by
  simp only [Q.eval,List.all_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d⟩ := Q.small ρ hx
  obtain ⟨e,f,g,h⟩ := Q.small ρ hy
  simp only [Q.mix,Q.map,Q.eval,show Q.mask = expand 32 from rfl,blend_eval ρ _ ok.1 a e,
    blend_eval ρ _ ok.2.1 b f,blend_eval ρ _ ok.2.2.1 c g,blend_eval ρ _ ok.2.2.2.1 d h]
  rfl

def simd (s : File) (g : Groups) (op : Simd.Op) :
    Build fun z : Data × Groups => ∀ ρ, Holds g ρ →
      ∃ v, f4.eval (s.eval ρ) op = some v ∧ f4.Choice op v (z.1.eval ρ) ∧ Holds z.2 ρ :=
  match op with
  | .move j take => do
    let x ← s.lanes j
    return ⟨(.vec x.val,g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      have yes : f4.valid (.move j take) = true := rfl
      simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2]; rfl⟩
  | .splat j => do
    let x ← s.operand j 32
    return ⟨(.vec (Q.splat x.val),g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      change (BIR.Generic.operand (s.eval ρ) 32 j >>= fun n =>
        some (Datum.lanes .f32 (List.replicate 4 n))) = _
      rw [x.property]; rfl⟩
  | .fromArray j => do
    let x ← s.array j
    return ⟨(.vec x.val,g),by
      intro ρ h
      refine ⟨_,?_,.same,h⟩
      change (f4.arrayWords (s.eval ρ) j >>= fun ns => some (Datum.lanes .f32 ns)) = _
      rw [x.property]; rfl⟩
  | .binary k i j => do
    let x ← s.lanes (.reg i)
    let y ← s.lanes (.reg j)
    if cmp : 21 ≤ k ∧ k ≤ 26 then
      return ⟨(.mask (arith x.val y.val k),g),by
        intro ρ h
        refine ⟨_,?_,.same,h⟩
        have yes : f4.valid (.binary k i j) = true :=
          Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true (Or.inr cmp)⟩
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2,y.property.2,cmp.1]
        rfl⟩
    else if range : 16 ≤ k ∧ k ≤ 19 then
      let r ← vector g k x.val y.val
      return ⟨(.vec r.val.1,r.val.2),by
        intro ρ ok
        obtain ⟨pairs,tail⟩ := r.property ρ ok
        refine ⟨_,?_,.binary rfl range pairs,tail⟩
        have yes : f4.valid (.binary k i j) = true :=
          Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true (Or.inl range)⟩
        have lt : ¬21 ≤ k := Nat.not_le_of_lt (Nat.lt_of_le_of_lt range.2 (by decide))
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,x.property.2,y.property.2,
          ite_eq_right lt]; rfl⟩
    else none
  | .select i j k => do
    let m ← s.mask i
    let x ← s.lanes (.reg j)
    let y ← s.lanes (.reg k)
    if zero : y.val = Q.splat (.num 0) then
      return ⟨(.vec (m.val.zip Q.choose x.val),g),by
        intro ρ ok
        refine ⟨_,?_,.same,ok⟩
        have yes : f4.valid (.select i j k) = true := rfl
        obtain ⟨read,valid⟩ := m.property ρ
        have count : f4.count = 4 := rfl
        have ys : f4.read (s.eval ρ) (.reg k) = some [0,0,0,0] := by rw [y.property.2,zero]; rfl
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,count,read,x.property.2,ys,
          select ρ _ _ valid x.property.1]; rfl⟩
    else
      return ⟨(.vec (Q.mix (m.val.map Q.mask) x.val y.val),g),by
        intro ρ ok
        refine ⟨_,?_,.same,ok⟩
        have yes : f4.valid (.select i j k) = true := rfl
        obtain ⟨read,valid⟩ := m.property ρ
        have count : f4.count = 4 := rfl
        simp only [Simd.eval,yes,guard,ite_true,bind,Option.bind,count,read,x.property.2,y.property.2,
          choose ρ _ _ _ valid x.property.1 y.property.1]; rfl⟩
  | .reduceAdd j => do
    let x ← s.lanes (.reg j)
    let r ← reduce g x.val
    return ⟨(.word r.val.1,r.val.2),by
      intro ρ ok
      obtain ⟨_,sum,choice,tail⟩ := r.property ρ ok
      refine ⟨_,?_,.sum rfl (by decide) choice,tail⟩
      have yes : f4.valid (.reduceAdd j) = true := rfl
      have fmt : f4.format = .f32 := rfl
      simp [Simd.eval,yes,guard,x.property.2,fmt,sum]⟩

end File
end Oath.Wasm.LLVM.Optimized
