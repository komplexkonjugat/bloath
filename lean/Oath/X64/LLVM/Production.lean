import Oath.X64.LLVM.Lanes

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File)
open BIR.Generic (FP)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

theorem arithmetic_value (fmt : FP) (k x y : Nat) :
    (SSE.arithmetic fmt k x y).value = fmt.binary k x y := by
  simp only [SSE.arithmetic,Id.run,pure]
  repeat' first | rfl | split

def arith (m : Machine) (vex : Bool) (fmt : FP) (k : Nat) (d a z : Operand) : Effect Plan := do
  let .vec i _ := d | throw .unsupported
  let keep ← m.read a
  let right ← m.read z
  let y := SSE.arithmetic fmt k (Lane.copy fmt.width keep) (Lane.copy fmt.width right)
  return .produce ⟨m.raise y.status,← State.index i,vex,128,fmt,true,keep,y.value⟩

theorem Rel.fp (r : Rel b c n f m) (hit : f.fp fmt k d a z = some u) :
    Plans b c n u (arith m vex fmt k d a z) := by
  obtain ⟨i,idx,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,l,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y,h,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,rfl⟩ := vecIndex idx
  have size : fmt.width ≤ 64 := by cases fmt <;> decide
  obtain ⟨keep,kl,left⟩ := r.readFP size l
  obtain ⟨raw,kr,right⟩ := r.readFP size h
  let v := SSE.arithmetic fmt k (Lane.copy fmt.width keep) (Lane.copy fmt.width raw)
  let p : Production := ⟨m.raise v.status,i,vex,128,fmt,true,keep,v.value⟩
  have val : p.usual = p.format.binary k (x.eval b.arg) (y.eval b.arg) := by
    change (SSE.arithmetic fmt k _ _).value % 2^fmt.width = fmt.binary _ _ _
    rw [arithmetic_value,left,right,Nat.mod_eq_of_lt (FP.binary_lt ..)]
  refine ⟨.produce p,?_,rfl,?_⟩
  · simp only [arith,kl,kr,State.index,dite_eq_left i.isLt,Fin.eta,bind,pure,Except.bind,Except.pure]
    rfl
  · have raised : Rel b c n f (m.raise v.status) :=
      {r with mx := (MXCSR.controls ..).trans r.mx}
    let payload := choose p.format p.usual (b.arg.reply f.serial)
    have lane := raised.lane i vex 128 (Ymm.merge fmt.width keep payload)
      (x := .fp fmt k f.serial x y) (w := fmt.width) (scalar_bits (p := p) rfl b.arg val f.serial)
    rw [← r.serial]
    exact {lane with serial := rfl}

-- This statement is independent of validation and of a particular tape.
-- In particular the backward direction includes every permitted NaN.
theorem scheduled {s : Machine} (issued : s.issue = .ok p) (scalar : Scalar p) :
    s.Step u ↔ ∃ reply, u = commit reply p := by
  cases p with
  | exact t =>
    exact ⟨fun h => ⟨0,(Machine.step_sound issued).2 u h⟩,
      fun ⟨_,eq⟩ => ⟨_,issued,eq⟩⟩
  | produce q => exact scalar_replies issued scalar

end Oath.X64.LLVM.Arch
