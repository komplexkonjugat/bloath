import Oath.X64.LLVM.Production

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine} {args : List Operand}

-- The two alternatives here are the actual dispatchers, with the PC
-- already advanced. A non-unsupported fault cannot delegate to SIMD.
def dispatched (m : Machine) (vex : Bool) (op : Mnemonic) (args : List Operand) : Effect Plan :=
  match m.core.dispatch op args with
  | .ok core => .ok (.exact {m with core})
  | .error .unsupported => m.vector vex op args
  | .error e => .error e

theorem integer (h : Core b c n m u (m.core.dispatch op args)) :
    Plans b c n u (dispatched m vex op args) := by
  obtain ⟨s,run,ok⟩ := h
  exact ⟨.exact {m with core := s},by rw [dispatched,run],trivial,ok⟩

theorem Rel.single (r : Rel b c n f m) (ok : f.single op a = some u) :
    Core b c n m u (m.core.single op a) := by
  cases op <;> try contradiction
  case mul => exact r.multiply (sign := false) ok
  case imul => exact r.multiply (sign := true) ok
  all_goals
    cases a <;> try contradiction
    unfold File.single at ok
    simp only [guard,Bool.false_eq_true,ite_true,ite_false] at ok
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨lt,rfl,rfl⟩ := valid
    first | exact r.push ⟨_,lt⟩ ok | exact r.pop ok

set_option maxHeartbeats 800000 in
theorem Rel.pair (r : Rel b c n f m) (ok : f.pair op d a = some u) :
    Plans b c n u (dispatched m vex op [d,a]) := by
  cases op <;> try contradiction
  case mov => exact integer (r.copy (zx := false) ok)
  case movzx => exact integer (r.copy (zx := true) ok)
  case lea =>
    cases a <;> try contradiction
    rename_i addr size
    exact integer (r.lea (size := size) ok)
  case cmp => exact integer (r.compare (test := false) ok)
  case test => exact integer (r.compare (test := true) ok)
  case add => exact integer (r.addSub (sub := false) ok)
  case sub => exact integer (r.addSub (sub := true) ok)
  case imul => exact integer (r.product (a := d) ok)
  case xor => exact integer (r.logical .xor ok)
  case and => exact integer (r.logical .band ok)
  case or => exact integer (r.logical .bor ok)
  case shr => cases a <;> first | contradiction | exact integer (r.shifted .shr ok)
  case shl => cases a <;> first | contradiction | exact integer (r.shifted .shl ok)
  case sar => cases a <;> first | contradiction | exact integer (r.shifted .sar ok)
  case movd => exact r.transport (by decide : 32 ≤ 64) (vex := vex) ok
  case movq => exact r.transport (by decide : 64 ≤ 64) (vex := vex) ok
  case movss => exact r.moveScalar (by decide : 32 ≤ 64) (a := d) (vex := vex) ok
  case movsd => exact r.moveScalar (by decide : 64 ≤ 64) (a := d) (vex := vex) ok
  all_goals
    unfold File.pair File.fpOp at ok
    exact r.fp (vex := vex) ok

set_option maxHeartbeats 800000 in
theorem Rel.triple (r : Rel b c n f m) (ok : f.compute op [d,a,z] = some u) :
    Plans b c n u (dispatched m vex op [d,a,z]) := by
  cases op <;> try contradiction
  case imul => exact integer (r.product ok)
  case movss => exact r.moveScalar (by decide : 32 ≤ 64) (vex := vex) ok
  case movsd => exact r.moveScalar (by decide : 64 ≤ 64) (vex := vex) ok
  all_goals
    unfold File.compute File.fpOp at ok
    exact r.fp (vex := vex) ok

theorem Rel.compute (r : Rel b c n f m) (ok : f.compute op args = some u) :
    Plans b c n u (dispatched m vex op args) := by
  match args with
  | [] =>
    cases op <;> try contradiction
    all_goals cases ok; exact ⟨.exact m,rfl,trivial,r⟩
  | [_] => exact integer (r.single ok)
  | [_,_] => exact r.pair ok
  | [_,_,_] => exact r.triple ok
  | _::_::_::_::_ => contradiction

end Oath.X64.LLVM.Arch
