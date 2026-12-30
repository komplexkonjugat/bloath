import Oath.Wasm.LLVM.Optimized.DoubleSource

namespace Oath.Wasm.LLVM.Optimized.File
open BIR (Loc)
open BIR.Generic (FP Simd Datum Config Wide Code Instruction Action fetch)
open Ground (Path)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def floating (s : File) (g : Groups) (op : FP.Op) :
    Build fun z : E × Groups => ∀ ρ, Holds g ρ →
      ∃ v, op.eval (s.eval ρ) = some v ∧ op.Choice v (z.1.eval ρ) ∧ Holds z.2 ρ :=
  match op with
  | .bitcast f j => do
    let x ← s.operand j f.width
    return ⟨(x.val,g),fun ρ ok => ⟨_,x.property ρ,FP.Op.same ..,ok⟩⟩
  | .neg f j => do
    let a ← s.word (.reg j) f.width
    return ⟨(E.neg f a.val,g),by
      intro ρ ok
      refine ⟨_,?_,FP.Op.same ..,ok⟩
      have small := E.small ρ a.property.1
      simp [FP.Op.eval,BIR.Generic.operand,BIR.Generic.word,a.property.2,Datum.asWord,guard,
        small,E.neg_eval ρ f small]⟩
  | .math f 1 j => do
    let x ← s.operand j f.width
    return ⟨(E.abs f x.val,g),by
      intro ρ ok
      refine ⟨_,?_,FP.Op.same ..,ok⟩
      simp [FP.Op.eval,x.property,E.abs_eval,FP.math,guard]⟩
  | .move f j _ => do
    let x ← s.word j f.width
    return ⟨(x.val,g),by
      intro ρ ok
      refine ⟨_,?_,FP.Op.same ..,ok⟩
      simp [FP.Op.eval,x.property.2,Datum.asWord,guard,E.small ρ x.property.1]⟩
  | .binary f k i j => do
    if h : 16 ≤ k ∧ k ≤ 19 then
      let x ← s.operand i f.width
      let y ← s.operand j f.width
      let z ← scalar g f k x.val y.val
      return ⟨z.val,by
        intro ρ ok
        obtain ⟨choice,tail⟩ := z.property ρ ok
        refine ⟨f.binary k (x.val.eval ρ) (y.val.eval ρ),?_,?_,tail⟩
        · have valid := decide_eq_true (Or.inl h : (16 ≤ k ∧ k ≤ 19) ∨ (21 ≤ k ∧ k ≤ 26))
          simp [FP.Op.eval,guard,x.property,y.property,FP.binaryTag,valid]
        · have op : (FP.Op.binary f k i j).arithmetic = some f := ite_eq_left h
          rw [FP.Op.Choice,op]; exact choice⟩
    else none
  | _ => none

def input (s : File) (ρ : Env) (mode : BIR.Mode) : Config :=
  (.run (s.eval ρ),{memory := .empty,mode})

def output (s : File) (ρ : Env) (mode : BIR.Mode) (e : E) : Config :=
  (.stop (s.eval ρ) (.returned (.word (e.eval ρ))),{memory := BIR.Generic.Memory.empty.unwind,mode})

def Valid (s : File) (g : Groups) (a : Action) (r : File × Groups) :=
  r.1.id = s.id ∧ ∀ ρ, Holds g ρ → Holds r.2 ρ ∧ ∀ (mode : BIR.Mode) (p : Code) (i : Instruction),
    fetch p (BIR.Generic.point (s.eval ρ)) = some i → i.action = a →
    Wide p (s.input ρ mode) (r.1.input ρ mode)

theorem tick {s t : File} {ρ : Env} {mode : BIR.Mode} {p : Code} {i : Instruction}
    (hit : fetch p (BIR.Generic.point (s.eval ρ)) = some i)
    (ev : BIR.Generic.execute p mode (s.eval ρ) .empty i = .tick (.run (t.eval ρ)) .empty) :
    Wide p (s.input ρ mode) (t.input ρ mode) :=
  .canonical ((BIR.Generic.tick_iff hit {memory := .empty,mode} ev).mpr rfl)

def step (s : File) (g : Groups) (a : Action) : Build (s.Valid g a) :=
  match a with
  | .copy d j take => do
    let v ← s.read j
    return ⟨(s.write d v.val (if take then some j else none),g),rfl,by
      intro ρ ok
      refine ⟨ok,?_⟩
      intro mode p i hit act
      apply tick hit
      simp [BIR.Generic.execute,act,v.property,write_eval]⟩
  | .literal d n => some ⟨(s.write (.reg d) (.word (.num n)),g),rfl,by
    intro ρ ok
    refine ⟨ok,?_⟩
    intro mode p i hit act
    apply tick hit
    rw [BIR.Generic.execute,act,write_eval]; rfl⟩
  | .array d (some 64) [i,j] => do
    let x ← s.word (.reg i) 64
    let y ← s.word (.reg j) 64
    let q := D.mk x.val y.val
    return ⟨(s.write (.reg d) (.pair q),g),rfl,by
      intro ρ ok
      refine ⟨ok,?_⟩
      intro mode p inst hit act
      have gathered : BIR.Generic.gather (s.eval ρ) [i,j] =
          some ((q.eval ρ).map Datum.word) := by
        simp [BIR.Generic.gather,x.property.2,y.property.2,q,D.eval]
      have arr : BIR.Generic.arrayArgs (s.eval ρ) (some 64) [i,j] =
          some ((Data.pair q).eval ρ) := by
        rw [BIR.Generic.arrayArgs,gathered]
        change (guard ((q.eval ρ).all (· < 2^64)) >>= fun _ =>
          some ((Data.pair q).eval ρ)) = _
        have fit : q.ok := decide_eq_true ⟨x.property.1,y.property.1⟩
        rw [D.fit ρ fit]; rfl
      apply tick hit
      simp only [BIR.Generic.execute,act,arr,write_eval]⟩
  | .array d (some 32) [i,j,k,l] => do
    let x ← s.word (.reg i) 32
    let y ← s.word (.reg j) 32
    let z ← s.word (.reg k) 32
    let u ← s.word (.reg l) 32
    let q := Q.mk x.val y.val z.val u.val
    return ⟨(s.write (.reg d) (.array q),g),rfl,by
      intro ρ ok
      refine ⟨ok,?_⟩
      intro mode p inst hit act
      have gathered : BIR.Generic.gather (s.eval ρ) [i,j,k,l] =
          some ((q.eval ρ).map Datum.word) := by
        simp [BIR.Generic.gather,x.property.2,y.property.2,z.property.2,u.property.2,q,Q.eval]
      have arr : BIR.Generic.arrayArgs (s.eval ρ) (some 32) [i,j,k,l] =
          some ((Data.array q).eval ρ) := by
        rw [BIR.Generic.arrayArgs,gathered]
        change (guard ((q.eval ρ).all (· < 2^32)) >>= fun _ =>
          some ((Data.array q).eval ρ)) = _
        have fit : q.ok := decide_eq_true ⟨x.property.1,y.property.1,z.property.1,u.property.1⟩
        rw [Q.fit ρ fit]; rfl
      apply tick hit
      simp only [BIR.Generic.execute,act,arr,write_eval]⟩
  | .fp d op => do
    let z ← s.floating g op
    return ⟨(s.write d (.word z.val.1) op.kill,z.val.2),rfl,by
      intro ρ ok
      obtain ⟨_,ev,choice,tail⟩ := z.property ρ ok
      refine ⟨tail,?_⟩
      intro mode p i hit act
      simp only [input,write_eval]
      exact .scalar hit act ev choice⟩
  | .simd d ⟨.f32,4⟩ op _ => do
    let z ← s.simd g op
    return ⟨(s.write d z.val.1 op.kill,z.val.2),rfl,by
      intro ρ ok
      obtain ⟨_,ev,choice,tail⟩ := z.property ρ ok
      refine ⟨tail,?_⟩
      intro mode p i hit act
      simp only [input,write_eval]
      exact .lanes hit act ev choice⟩
  | .simd d ⟨.f64,2⟩ op _ => do
    let z ← s.simd64 g op
    return ⟨(s.write d z.val.1 op.kill,z.val.2),rfl,by
      intro ρ ok
      obtain ⟨_,ev,choice,tail⟩ := z.property ρ ok
      refine ⟨tail,?_⟩
      intro mode p i hit act
      simp only [input,write_eval]
      exact .lanes hit act ev choice⟩
  | _ => none

def Reaches (p : Code) (s : File) (g : Groups) (e : E) :=
  ∀ ρ, Holds g ρ → ∀ mode, ∃ t : File, t.id = s.id ∧
    ∃ n, Path (Wide p) (s.input ρ mode) (n+1) (t.output ρ mode e)

def replay (p : Code) : (fuel : Nat) → (s : File) → (g : Groups) → Build (Reaches p s g)
  | 0,_,_ => none
  | n+1,s,g => do
    match hit : fetch p ⟨s.id,0,s.pc⟩ with
    | none => none
    | some i =>
      match act : i.action with
      | .ret r =>
        guard g.isEmpty
        let e ← s.word (.reg r) 64
        return ⟨e.val,by
          intro ρ _ mode
          refine ⟨s,rfl,0,.more .nil (.canonical ?_)⟩
          have ev : BIR.Generic.execute p mode (s.eval ρ) .empty i =
              .tick (s.output ρ mode e.val).1 (s.output ρ mode e.val).2.memory := by
            simp only [BIR.Generic.execute,act,e.property.2]; rfl
          exact (BIR.Generic.tick_iff hit {memory := .empty,mode} ev).mpr rfl⟩
      | _ =>
        let z ← s.step g i.action
        let rest ← replay p n z.val.1 z.val.2
        return ⟨rest.val,by
          intro ρ ok mode
          obtain ⟨tail,edge⟩ := z.property.2 ρ ok
          obtain ⟨t,id,k,path⟩ := rest.property ρ tail mode
          have run := Ground.join (.more .nil (edge mode p i hit rfl)) path
          exact ⟨t,id.trans z.property.1,1+k,run⟩⟩

def ofB (s : B) : File := ⟨s.id,0,fun j => (s.get j).map Data.word⟩

theorem beginCall (a : ABI) (ρ : Env) (mode : BIR.Mode) :
    (ofB a.src).input ρ mode = a.src.start ρ mode := by
  simp only [input,ofB,eval,B.start,B.eval,Option.map_map]
  rfl

end Oath.Wasm.LLVM.Optimized.File
