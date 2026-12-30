import Oath.X64.LLVM.Calls.Values

namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic
set_option backward.match.sparseCases false
variable {s : Stack} {l : Log} {ρ : Inputs} {f : FP} {t : Simd}

def scalar (s : Stack) (l : Log) : FP.Op → Option Expr
  | .move f src _ => load s f.width src
  | .bitcast f r => load s f.width (.reg r)
  | .neg f r => do return Expr.binary .add f.width (← load s f.width (.reg r)) (.lit f.signBit)
  | .math f k r => do
    let a ← load s f.width (.reg r)
    if k = 1 then return a.low (f.width-1)
    guard (k < 5)
    l.get (.unary k) f a a
  | .toInt f t r => do
    guard (t.signed = true)
    let a ← load s f.width (.reg r)
    l.get (.signed t.bits) f a a
  | .binary f k r u => do
    let a ← load s f.width (.reg r)
    let b ← load s f.width (.reg u)
    if k = 25 ∨ k = 23 then l.get (.compare k) f a b else
      guard (16 ≤ k ∧ k ≤ 19)
      l.get (.arithmetic k 0) f a b
  | _ => none

theorem scalar_ok {op : FP.Op} (env : l.Valid ρ) (ok : scalar s l op = some z) :
    ∃ a, op.eval (state ρ s) = some a ∧ op.Choice a (z.eval ρ) := by
  unfold scalar at ok
  split at ok
  · obtain ⟨hit,lt⟩ := loaded ok ρ
    exact ⟨_,by simp [FP.Op.eval,hit,lt,guard],rfl⟩
  · exact ⟨_,(number ok ρ).2.2,rfl⟩
  · obtain ⟨x,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,lt,get⟩ := number hit ρ
    exact ⟨_,by rw [FP.Op.eval,get]; rfl,(Expr.flipped _ lt).symm⟩
  · next f k r =>
    obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next eq =>
      subst k
      cases rest
      exact ⟨f.mag (x.eval ρ),by simp [FP.Op.eval,(number hit ρ).2.2,FP.math,guard],(Expr.lower ρ).symm⟩
    · next ne =>
      simp only [guard] at rest
      split at rest <;> try contradiction
      rename_i lt
      obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp rest
      refine ⟨f.math k (x.eval ρ),by simp [FP.Op.eval,(number hit ρ).2.2,lt,guard],?_⟩
      have op : (FP.Op.math f k r).arithmetic = some f := ite_eq_left ne
      rw [FP.Op.Choice,op]
      exact Log.read env read
  · next f t r =>
    simp only [guard] at ok
    split at ok <;> try contradiction
    rename_i sign
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,hit,read⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨f.toInt t.bits true (x.eval ρ),by simp [FP.Op.eval,(number hit ρ).2.2,sign],Log.read env read⟩
  · next f k r u =>
    obtain ⟨x,hx,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp more
    split at rest
    · next eq =>
      rcases eq with rfl|rfl <;> exact ⟨f.binary _ (x.eval ρ) (y.eval ρ),by
        simp [FP.Op.eval,FP.binaryTag,(number hx ρ).2.2,(number hy ρ).2.2,guard],Log.read env rest⟩
    · simp only [guard] at rest
      split at rest <;> try contradiction
      rename_i range
      obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp rest
      have tag : FP.binaryTag k = true := decide_eq_true (.inl range)
      refine ⟨f.binary k (x.eval ρ) (y.eval ρ),by
        simp [FP.Op.eval,tag,(number hx ρ).2.2,(number hy ρ).2.2,guard],?_⟩
      have op : (FP.Op.binary f k r u).arithmetic = some f := ite_eq_left range
      rw [FP.Op.Choice,op]
      exact Log.read env read
  · contradiction

def vector (s : Stack) (t : Simd) (src : BIR.Loc) : Option (List Expr) := do
  let .vector f xs ← s.frame.get src | none
  Option.guard (fun ys => decide (f = t.format ∧ ys.length = t.count) && small f.width ys) xs

theorem vector_ok (hit : vector s t src = some xs) (ρ : Inputs) :
    t.read (state ρ s) src = some (values ρ xs) := by
  obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp hit
  cases v <;> try contradiction
  obtain ⟨rfl,valid⟩ := Option.guard_eq_some_iff.mp rest
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨rfl,n⟩ := of_decide_eq_true a
  exact Simd.read_iff.mpr ⟨by simp [state,frame,h,Data.eval],by rw [values,List.length_map,n],limits b ρ⟩

def lanes (l : Log) (f : FP) (op : Nat → Operation) :
    Nat → List Expr → List Expr → Option (List Expr)
  | _,[],[] => some []
  | i,x::xs,y::ys => do return (← l.get (op i) f x y)::(← lanes l f op (i+1) xs ys)
  | _,_,_ => none

theorem arithmetic (env : l.Valid ρ)
    (hit : lanes l f (.arithmetic k) i xs ys = some zs) :
    Paired (Produced f) ((values ρ xs).zipWith (f.binary k) (values ρ ys)) (values ρ zs) := by
  induction xs generalizing i ys zs with
  | nil => cases ys <;> cases hit; exact .nil
  | cons x xs ih =>
    cases ys <;> try contradiction
    obtain ⟨z,h,t⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨us,u,eq⟩ := Option.bind_eq_some_iff.mp t
    cases eq
    exact .cons (Log.read env h) (ih u)

def order (maximum : Bool) : Nat := if maximum then 25 else 23

theorem extreme (f : FP) (maximum : Bool) (x y : Nat) :
    (if f.binary (order maximum) x y = 1 then x else y) = GroundVector.extremum f maximum x y := by
  have lt : 21 ≤ order maximum := by cases maximum <;> decide
  simp only [FP.binary,ite_eq_left lt,Bool.toNat_eq_one,GroundVector.extremum]
  by_cases tie : GroundVector.tie f x y = true
  · rw [ite_eq_left tie]
    rcases Bool.or_eq_true_iff.mp tie with u|z
    · have h := of_decide_eq_true u
      cases maximum <;> simp only [order,FP.predicate,ite_eq_left h] <;> rfl
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp z
      have zero : f.infinity < f.mag x ∨ f.infinity < f.mag y → False := by
        rw [Nat.eq_of_beq_eq_true a,Nat.eq_of_beq_eq_true b]
        exact fun h => h.elim (Nat.not_lt_zero _) (Nat.not_lt_zero _)
      cases maximum <;> simp only [order,FP.predicate,ite_eq_right zero,a,b,Bool.and_true,Bool.or_true,
        Bool.not_true,Bool.false_and] <;> rfl
  · rw [ite_eq_right tie]; rfl

theorem selected (env : l.Valid ρ)
    (hit : lanes l f (.extreme b) i xs ys = some zs) :
    Simd.select ((values ρ xs).zipWith (f.binary (order b)) (values ρ ys))
      (values ρ xs) (values ρ ys) = values ρ zs := by
  induction xs generalizing i ys zs with
  | nil => cases ys <;> cases hit; rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨z,h,t⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨us,u,eq⟩ := Option.bind_eq_some_iff.mp t
      cases eq
      have same := congr (congrArg List.cons ((extreme ..).trans (Log.read env h))) (ih u)
      exact same

def evalVec (s : Stack) (l : Log) (t : Simd) : Simd.Op → Option Data
  | .move src _ => do return .vector t.format (← vector s t src)
  | .fromArray r => do
    let .array w xs ← s.frame.get (.reg r) | none
    guard (w = t.format.width ∧ xs.length = t.count ∧ small w xs = true)
    return .vector t.format xs
  | .splat r => do return .vector t.format (List.replicate t.count (← load s t.format.width (.reg r)))
  | .binary k x y => do
    let xs ← vector s t (.reg x)
    let ys ← vector s t (.reg y)
    if 21 ≤ k then return .mask t.format k xs ys
    return .vector t.format (← lanes l t.format (.arithmetic k) 0 xs ys)
  | .select m x y => do
    let xs ← vector s t (.reg x)
    let ys ← vector s t (.reg y)
    let .mask f k a b ← s.frame.get (.reg m) | none
    guard (f = t.format ∧ k = order (k == 25) ∧ a = xs ∧ b = ys)
    return .vector t.format (← lanes l t.format (.extreme (k == 25)) 0 xs ys)
  | .reduceAdd r => do
    let x::xs ← vector s t (.reg r) | none
    return .bits (← l.sum t.format x xs)

theorem vector_step {op : Simd.Op} (env : l.Valid ρ) (valid : t.valid op)
    (ok : evalVec s l t op = some z) :
    ∃ a, t.eval (state ρ s) op = some a ∧ t.Choice op a (z.eval ρ) := by
  cases op with
  | move =>
    obtain ⟨xs,he,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨get,ws⟩ := Simd.read_iff.mp (vector_ok he ρ)
    exact ⟨_,Simd.move_iff.mpr ⟨valid,_,get,ws,rfl⟩,.same⟩
  | splat =>
    obtain ⟨x,he,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨_,Simd.splat_iff.mpr ⟨valid,_,(number he ρ).2.2,?_⟩,.same⟩
    have copies (n : Nat) : values ρ (List.replicate n x) = List.replicate n (x.eval ρ) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,List.replicate_succ,values,List.map_cons]
        exact congrArg (List.cons _) ih
    rw [Data.eval,copies]
  | fromArray r =>
    obtain ⟨v,he,h⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    rename_i w xs
    simp only [guard] at h
    split at h <;> try contradiction
    rename_i good
    obtain ⟨rfl,n,sm⟩ := good
    cases h
    have len : (values ρ xs).length = t.count := by rw [values,List.length_map,n]
    have eq : (List.range t.count).map (sliceWord (values ρ xs)) = values ρ xs := by
      rw [← len,Safety.tabulate]
    refine ⟨_,Simd.fromArray_iff.mpr ⟨valid,sliceWord (values ρ xs),?_,?_,?_⟩,.same⟩
    · simp [state,frame,he,Data.eval,n]
    · rw [eq]; exact ⟨len,limits sm ρ⟩
    · rw [eq]; rfl
  | binary k x y =>
    obtain ⟨xs,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,b,h⟩ := Option.bind_eq_some_iff.mp h
    have left := vector_ok a ρ
    have right := vector_ok b ρ
    split at h
    · next hi =>
      cases h
      exact ⟨_,Simd.binary_iff.mpr ⟨valid,_,_,left,right,(ite_eq_left hi).symm⟩,.same⟩
    · next lo =>
      obtain ⟨zs,run,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      have tag : FP.binaryTag k = true := (Bool.and_eq_true_iff.mp valid).2
      have range := (of_decide_eq_true tag).resolve_right (fun v => lo v.1)
      exact ⟨_,Simd.binary_iff.mpr ⟨valid,_,_,left,right,(ite_eq_right lo).symm⟩,
        .binary rfl range (arithmetic env run)⟩
  | select m x y =>
    obtain ⟨xs,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,b,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,he,h⟩ := Option.bind_eq_some_iff.mp h
    cases v <;> try contradiction
    rename_i f k us vs
    simp only [guard] at h
    split at h <;> try contradiction
    rename_i good
    obtain ⟨rfl,tag,rfl,rfl⟩ := good
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,run,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    have left := vector_ok a ρ
    have right := vector_ok b ρ
    have hi : 21 ≤ k := by rw [tag]; cases k == 25 <;> decide
    have wm := Simd.binary_words t.format k (Simd.read_iff.mp left).2.1 (Simd.read_iff.mp right).2.1
    rw [ite_eq_left hi] at wm
    refine ⟨_,Simd.select_iff.mpr ⟨valid,_,_,_,(Simd.mask_roundtrip wm ?_).1,left,right,?_⟩,.same⟩
    · simp [state,frame,he,Data.eval]
    · rw [tag,selected env run]; rfl
  | reduceAdd r =>
    obtain ⟨xs,a,h⟩ := Option.bind_eq_some_iff.mp ok
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨v,run,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      have read := vector_ok a ρ
      refine ⟨_,Simd.reduce_iff.mpr ⟨valid,_,_,read,rfl⟩,?_⟩
      have size := (Simd.read_iff.mp read).2.1
      have same : Simd.mk t.format ((values ρ xs).length+1) = t := by
        rw [show (values ρ xs).length+1 = t.count from size]
      have reply := Structural.Numeric.fold_choice (x := r) (Log.fold env run)
      rw [same] at reply
      exact reply

end Oath.X64.LLVM.Calls
