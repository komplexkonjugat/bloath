import Oath.X64.LLVM.Conditions

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value location operands sameReg)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

inductive Logic where
  | band | bor | xor

def Logic.op : Logic → Op
  | .band => .band
  | .bor => .bor
  | .xor => .xor

def Logic.bit : Logic → Bool → Bool → Bool
  | .band => (· && ·)
  | .bor => (· || ·)
  | .xor => (· != ·)

def Logic.run (k : Logic) (s : State) (d a : Operand) : Effect State := do
  let z := Word.bits k.bit d.width (← s.read d) (← s.source d.width a)
  State.write {s with flags := Flags.logic d.width z} d z

theorem Logic.eq (k : Logic) (ρ : Inputs) (x y : Expr) (w : Nat) :
    Word.bits k.bit w (x.eval ρ) (y.eval ρ) =
      (if k.op = .band then mask w x y else Expr.binary k.op w x y).eval ρ := by
  rw [bitwise]
  cases k
  · exact (mask_eval ρ).symm
  · exact (Expr.binary_eval (op := .bor) ρ).symm
  · exact (Expr.binary_eval (op := .xor) ρ).symm

theorem logic_lt (k w x y) : Word.bits k w x y < 2^w := by
  rw [bitwise]; exact BIR.Generic.bits_range ..

theorem same_read (r : Rel b c n f m) (eq : sameReg d a = true) :
    ∃ x, m.core.read d = .ok x ∧ m.core.source d.width a = .ok x := by
  cases d <;> try contradiction
  cases a <;> try contradiction
  unfold sameReg at eq
  simp only [decide_eq_true_eq] at eq
  obtain ⟨rfl,rfl,rfl,lt⟩ := eq
  obtain ⟨x,hit,_⟩ := r.gp ⟨_,lt⟩
  unfold State.source State.read
  simp only [State.gp,State.index,dite_eq_left lt,bind,Except.bind,
    Regs.read,hit,Option.map_some,need]
  exact ⟨_,rfl,rfl⟩

theorem Rel.logical (r : Rel b c n f m) (k : Logic) (hit : f.logical k.op d a = some u) :
    Core b c n m u (k.run m.core d a) := by
  simp only [File.logical,guard] at hit
  split at hit <;> try contradiction
  rename_i valid
  obtain ⟨ld,src,_⟩ := args_ok valid
  obtain ⟨_,_,test⟩ := Option.bind_eq_some_iff.mp hit
  split at test
  · next self =>
    obtain ⟨x,left,right⟩ := same_read r self.2
    have eq : k = .xor := by cases k <;> first | rfl | exact False.elim (by cases self.1)
    subst k
    have zero : Word.bits Logic.xor.bit d.width x x = 0 :=
      Logic.eq .xor b.arg (.lit x) (.lit x) d.width |>.trans (by
        simp only [Logic.op,reduceCtorEq,ite_false,Expr.binary,ite_true]; rfl)
    simp only [Logic.run,left,right,bind,Except.bind,zero]
    exact (r.withFlags (zero_ok (x := .lit 0) (g := Flags.logic d.width 0) rfl)).write test
      (x := 0) (Nat.zero_mod _)
  · obtain ⟨x,left,rest⟩ := Option.bind_eq_some_iff.mp test
    obtain ⟨y,right,check⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨p,hp,xv,_⟩ := r.loc ld left
    obtain ⟨q,hq,yv,_⟩ := r.src src right
    simp only [Logic.run,hp,hq,bind,Except.bind]
    split at check
    · next special =>
      obtain ⟨bor,width,rfl,rfl⟩ := special
      have eq : k = .bor := by cases k <;> first | rfl | contradiction
      subst k
      let z := Word.bits Logic.bor.bit d.width p q
      refine (r.withFlags (unknown _ (Flags.logic d.width z))).write check (x := z) ?_
      unfold z
      rw [Nat.mod_eq_of_lt (logic_lt ..),width,show p = _ from (xv : p = _),show q = _ from (yv : q = _)]
      rfl
    · obtain ⟨xx,bx,tmp⟩ := Option.bind_eq_some_iff.mp check
      obtain ⟨yy,byy,put⟩ := Option.bind_eq_some_iff.mp tmp
      cases File.bits_eq bx
      cases File.bits_eq byy
      change p = xx.eval b.arg at xv
      change q = yy.eval b.arg at yv
      subst p q
      have eq := k.eq b.arg xx yy d.width
      let z := Word.bits k.bit d.width (xx.eval b.arg) (yy.eval b.arg)
      have flags : (Flags.logic d.width z).zf = some (z == 0) := rfl
      exact (r.withFlags (zero_ok (w := d.width) (flags.trans (congrArg (fun x => some (x == 0)) eq)))).write
        put (x := z) ((Nat.mod_eq_of_lt (logic_lt ..)).trans eq)

inductive Shift where
  | shl | shr | sar

def Shift.op : Shift → Op
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

def Shift.name : Shift → Mnemonic
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

theorem Shift.eq (k : Shift) (ρ : Inputs) (x : Expr) (lt : 0 < w) (small : x.eval ρ < 2^w)
    (nz : 0 < shiftCount w raw) (g : Flags) :
    let z := shift k.name g w (x.eval ρ) raw
    z.1 = (Expr.binary k.op w x (.lit (shiftCount w raw))).eval ρ ∧ z.1 < 2^w ∧
      z.2.zf = some (z.1 == 0) := by
  unfold shift
  cases k <;> simp only [Shift.name,Nat.beq_eq_true_eq,Nat.ne_of_gt nz,ite_false,Expr.binary_eval,Expr.eval]
  · exact ⟨by rw [Shift.op,Op.run,Nat.shiftLeft_eq]; rfl,Nat.mod_lt _ (Nat.two_pow_pos _),rfl⟩
  · refine ⟨rfl,?_,rfl⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (Nat.lt_of_lt_of_le small (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  · simp only [Shift.op,ite_true,Op.run,wrapped,signed_word lt]
    exact ⟨rfl,BIR.Generic.Integer.encode_range ..,rfl⟩

theorem Shift.run (k : Shift) (s : State) (read : s.read d = .ok p) (raw bits : Nat) :
    s.shiftOp k.name d (.imm raw bits) =
      let z := shift k.name s.flags d.width p raw
      State.write {s with flags := z.2} d z.1 := by
  unfold State.shiftOp
  rw [read]
  cases k <;> rfl

theorem Shift.upper (g : Flags) (width : w = 64) (count : shiftCount w raw = 32)
    (lt : x < 2^32) :
    (shift .shl g w x raw).1 % 2^w = x * 2^32 := by
  have less (a k : Nat) (h : a < 2^k) : a * 2^k < 2^(k+k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  have digit (y : Nat) (h : 0 < shiftCount w raw) :
      (shift .shl g w y raw).1 = y * 2^(shiftCount w raw)%2^w := by
    unfold shift
    rw [ite_eq_right (show ¬(shiftCount w raw == 0) = true by
      rw [Nat.beq_eq_true_eq]; exact Nat.ne_of_gt h)]
    rfl
  rw [digit x (by rw [count]; decide),count,width,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (less _ 32 lt)

theorem Rel.shifted (r : Rel b c n f m) (k : Shift) (hit : f.shift k.op d raw = some u) :
    Core b c n m u (m.core.shiftOp k.name d (.imm raw bits)) := by
  simp only [File.shift,guard] at hit
  split at hit <;> try contradiction
  rename_i valid
  obtain ⟨nz,loc,pos⟩ := valid
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,left,out⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨p,read,val,small⟩ := r.loc loc left
  rw [k.run _ read]
  dsimp only
  split at out
  · next yes =>
    obtain ⟨op,width,rfl,count⟩ := yes
    have eq : k = .shl := by cases k <;> first | rfl | contradiction
    subst k
    let z := shift Shift.shl.name m.core.flags d.width p raw
    refine (r.withFlags (unknown _ z.2)).write out (x := z.1) ?_
    change p = b.upper at val
    subst p
    exact Shift.upper _ width count r.layout.high
  · obtain ⟨x,word,put⟩ := Option.bind_eq_some_iff.mp out
    cases File.bits_eq word
    change p = x.eval b.arg at val
    subst p
    obtain ⟨eq,lt,flags⟩ := k.eq b.arg x pos small nz m.core.flags
    exact (r.withFlags (zero_ok (w := d.width) (flags.trans (congrArg (fun x => some (x == 0)) eq)))).write
      put ((Nat.mod_eq_of_lt lt).trans eq)

end Oath.X64.LLVM.Arch
