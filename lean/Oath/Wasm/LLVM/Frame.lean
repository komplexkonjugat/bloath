import Oath.Wasm.LLVM.Integer
import Oath.BIR.Generic.Scalar

namespace Oath.Wasm.LLVM
open BIR (Loc)
open BIR.Generic (FP Datum)
set_option backward.match.sparseCases false

structure B where
  id : Nat
  block : Nat
  pc : Nat
  get : Loc → Option E

namespace B

def eval (s : B) (ρ : Env) : BIR.Generic.State :=
  ⟨s.id,⟨s.block,s.pc,fun x => (s.get x).map fun e => .word (e.eval ρ)⟩,[]⟩

def write (s : B) (d : Loc) (x : E) (kill : Option Loc := none) : B :=
  {s with pc := s.pc+1, get := fun j =>
    if j = d then some x else if some j = kill then none else s.get j}

def jump (s : B) (target : Nat) := {s with block := target, pc := 0}

theorem write_eval (s : B) (d : Loc) (x : E) (kill : Option Loc) (ρ : Env) :
    (s.write d x kill).eval ρ = (s.eval ρ).write d (.word (x.eval ρ)) kill := by
  unfold write eval BIR.Stack.write BIR.Frame.write
  simp only
  congr 2
  funext j
  split <;> first | rfl | split <;> rfl

def read (s : B) (d : Loc) :
    Build fun x : E => ∀ ρ, (s.eval ρ).frame.get d = some (.word (x.eval ρ)) :=
  match h : s.get d with
  | none => none
  | some x => some ⟨x,by intro ρ; simp [eval,h]⟩

def reg (s : B) (i : Nat) :
    Build fun x : E => ∀ ρ, BIR.Generic.word (s.eval ρ) i = some (x.eval ρ) := do
  let x ← s.read (.reg i)
  return ⟨x.val,by intro ρ; rw [BIR.Generic.word,x.property]; rfl⟩

def operand (s : B) (w i : Nat) :
    Build fun x : E => x.hi < 2^w ∧
      ∀ ρ, BIR.Generic.operand (s.eval ρ) w i = some (x.eval ρ) := do
  let x ← s.reg i
  if raw : x.val.hi < 2^w then
    return ⟨x.val,raw,by
      intro ρ; simp [BIR.Generic.operand,x.property,guard,E.small ρ raw]⟩
  else none

def floating (s : B) (Γ : Facts) (op : FP.Op) :
    Build fun z : E => ∀ ρ, TrueAt Γ ρ →
      ∃ a, op.eval (s.eval ρ) = some a ∧ op.Choice a (z.eval ρ) :=
  match op with
  | .move f src take => do
    let a ← s.read src
    if h : a.val.hi < 2^f.width then return ⟨a.val,by
      intro ρ _
      refine ⟨_,?_,FP.Op.same ..⟩
      simp [FP.Op.eval,a.property,Datum.asWord,guard,E.small ρ h]⟩
    else none
  | .bitcast f i => do
    let a ← s.operand f.width i
    return ⟨a.val,fun ρ _ => ⟨_,a.property.2 ρ,FP.Op.same ..⟩⟩
  | .neg f i => do
    let a ← s.operand f.width i
    return ⟨E.neg f a.val,by
      intro ρ _
      refine ⟨_,?_,FP.Op.same ..⟩
      simp [FP.Op.eval,a.property.2,E.neg_eval ρ f (E.small ρ a.property.1)]⟩
  | .math f 1 i => do
    let a ← s.operand f.width i
    return ⟨E.abs f a.val,by
      intro ρ _
      refine ⟨_,?_,FP.Op.same ..⟩
      simp [FP.Op.eval,a.property.2,E.abs_eval,FP.math,guard]⟩
  | .binary f k i j => do
    if h : 16 ≤ k ∧ k ≤ 19 then
      let a ← s.operand f.width i
      let b ← s.operand f.width j
      let z ← arithmetic Γ f k a.val b.val
      return ⟨z.val,by
        intro ρ ok
        refine ⟨f.binary k (a.val.eval ρ) (b.val.eval ρ),?_,?_⟩
        · have valid := decide_eq_true (Or.inl h : (16 ≤ k ∧ k ≤ 19) ∨ (21 ≤ k ∧ k ≤ 26))
          simp [FP.Op.eval,guard,a.property.2,b.property.2,FP.binaryTag,valid]
        · have op : (FP.Op.binary f k i j).arithmetic = some f :=
            ite_eq_left h
          rw [FP.Op.Choice,op]; exact z.property ρ ok⟩
    else none
  | _ => none

end B
end Oath.Wasm.LLVM
