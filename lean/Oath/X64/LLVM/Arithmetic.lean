import Oath.X64.LLVM.Write

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image Jump Status location operands source)
open BIR.Generic (Integer)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

theorem unknown (ρ g) : FlagsOK ρ .unknown g := by intro i x h; contradiction

theorem args_ok (h : operands d a = true) :
    location d = true ∧ source d.width a = true ∧ 0 < d.width ∧ d.width ≤ 64 := by
  simp only [operands,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem Rel.src (r : Rel b c n f m) (ok : source w a = true) (h : f.read w a = some v) :
    ∃ x, m.core.source w a = .ok x ∧ Holds b x v ∧ x < 2^w := by
  obtain ⟨x,hit,den,small⟩ := r.read h (by rintro i k rfl; contradiction)
  refine ⟨x,hit,den,?_⟩
  cases a <;> try contradiction
  · unfold source location at ok
    simp only [Bool.true_and,Nat.beq_eq_true_eq] at ok; subst w; exact small
  · unfold source location at ok
    simp only [Bool.true_and,Nat.beq_eq_true_eq] at ok; subst w; exact small
  · exact small

theorem Rel.loc (r : Rel b c n f m) (ok : location a = true) (h : f.read w a = some v) :
    ∃ x, m.core.read a = .ok x ∧ Holds b x v ∧ x < 2^a.width := by
  obtain ⟨x,hit,den,small⟩ := r.read h (by rintro i k rfl; contradiction)
  cases a <;> first | contradiction | exact ⟨x,hit,den,small⟩

theorem Rel.num (r : Rel b c n f m) (ok : location a = true) (h : f.scalar w a = some v) :
    m.core.read a = .ok (v.eval b.arg) ∧ v.eval b.arg < 2^a.width := by
  obtain ⟨d,hit,h⟩ := Option.bind_eq_some_iff.mp h
  cases d <;> try contradiction
  cases h
  obtain ⟨x,read,den,small⟩ := r.loc ok hit
  cases (show x = _ from (den : x = _))
  exact ⟨read,small⟩

theorem Rel.rhs (r : Rel b c n f m) (ok : source w a = true) (h : f.scalar w a = some v) :
    m.core.source w a = .ok (v.eval b.arg) ∧ v.eval b.arg < 2^w := by
  obtain ⟨d,hit,h⟩ := Option.bind_eq_some_iff.mp h
  cases d <;> try contradiction
  cases h
  obtain ⟨x,read,den,small⟩ := r.src ok hit
  cases (show x = _ from (den : x = _))
  exact ⟨read,small⟩

theorem sum_ok (width : 0 < w) (ρ : Inputs) (x y : Expr) (small : x.eval ρ < 2^w)
    (sub : Bool) : FlagsOK ρ (.sum w sub x y)
      (Flags.arithmetic sub w (x.eval ρ) (y.eval ρ) false).2 := by
  intro i v h
  simp only [Status.predicate] at h
  split at h <;> try contradiction
  rename_i valid
  cases h
  rcases valid with rfl | rfl <;> cases sub
  · exact (sum_flags width ρ x y).2
  · exact (difference_flags width ρ x y small).2
  · exact (sum_flags width ρ x y).1
  · exact (difference_flags width ρ x y small).1

def bin (s : State) (sub : Bool) (d a : Operand) : Effect State := do
  let (z,g) := Flags.arithmetic sub d.width (← s.read d) (← s.source d.width a) false
  State.write {s with flags := g} d z

theorem Rel.sum (r : Rel b c n f m) (hit : f.sum sub d a = some u) :
    Core b c n m u (bin m.core sub d a) := by
  simp only [File.sum,guard] at hit
  split at hit <;> try contradiction
  rename_i ok
  obtain ⟨dst,src,pos,_⟩ := args_ok ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,left,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,right,put⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨read,lo⟩ := r.num dst left
  obtain ⟨read',hi⟩ := r.rhs src right
  have flag := sum_ok pos b.arg x y lo sub
  let val := (Flags.arithmetic sub d.width (x.eval b.arg) (y.eval b.arg) false).1
  have lt : val < 2^d.width := by
    change Word.wrap _ _ < _
    rw [wrapped]; exact Integer.encode_range ..
  simp only [bin,read,read',bind,Except.bind]
  exact (r.withFlags flag).write put (x := val) ((Nat.mod_eq_of_lt lt).trans (alu pos b.arg x y lo hi sub))

theorem signed_mod (x : Nat) (lt : x < 2^64) : Word.signed 64 x % 2^64 = x := by
  rw [signed_word (by decide : 0 < 64)]
  exact Integer.value_mod (t := signedType 64) lt

theorem adjust_value (p : Nat) (i j : Int) (sub : Bool) :
    (Flags.arithmetic sub 64 (ptr p i) (Word.wrap 64 j) false).1 =
      ptr p (i + if sub then -j else j) := by
  have lt : Word.wrap 64 j < 2^64 := by rw [wrapped]; exact Integer.encode_range ..
  have rhs : (Word.wrap 64 j : Int) = j % 2^64 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rw [← ptr_add]
  cases sub
  · simp only [Flags.arithmetic,Bool.false_eq_true,ite_false,Bool.toNat_false,Int.natCast_zero,
      Int.add_zero]
    rw [Word.wrap,Int.add_emod,signed_mod _ (ptr_lt ..),signed_mod _ lt,rhs,Int.add_emod_emod]
    rfl
  · simp only [Flags.arithmetic,ite_true,Bool.toNat_false,Int.natCast_zero,Int.sub_zero]
    rw [Word.wrap,Int.sub_emod,signed_mod _ (ptr_lt ..),signed_mod _ lt,rhs,Int.sub_emod_emod,
      Int.sub_eq_add_neg]
    rfl

theorem Rel.adjustBy (r : Rel b c n f m) (ok : f.adjustBy sub x w = some u) :
    Core b c n m u (bin m.core sub (.reg 4 64) (.imm x w)) := by
  have read : m.core.read (.reg 4 64) = .ok (ptr b.sp f.sp) := by
    change need .undefinedValue (m.core.regs.read GP.rsp) = _
    rw [r.sp]; rfl
  let t := Flags.arithmetic sub 64 (ptr b.sp f.sp) (Word.sext w 64 x) false
  have step := (r.withFlags (unknown b.arg t.2)).adjust ok (x := t.1) (by
    rw [show t.1 = _ from adjust_value b.sp f.sp (Word.signed w x) sub,Nat.mod_eq_of_lt (ptr_lt ..)])
  rw [bin,read]
  exact ⟨_,rfl,step⟩

theorem product_ok (width : 0 < w) (ρ : Inputs) (x y : Expr) (sign : Bool) :
    FlagsOK ρ (.product w sign x y) (State.product w (x.eval ρ) (y.eval ρ) sign).2 := by
  intro i v h
  simp only [Status.predicate] at h
  split at h <;> try contradiction
  rename_i valid
  cases h
  obtain ⟨same,ofl⟩ := product_flags width ρ x y sign
  rcases valid with rfl|rfl
  · exact ofl
  · exact (congrArg (Option.map Bool.toNat) same).trans ofl

theorem wrap_low (z : Int) (w : Nat) : Word.wrap (2*w) z % 2^w = Word.wrap w z := by
  have dvd := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (show w ≤ 2*w by
    rw [Nat.two_mul]; exact Nat.le_add_right ..))
  simp only [Int.natCast_pow] at dvd
  apply Int.natCast_inj.mp
  simp only [Word.wrap,Int.natCast_emod,Int.natCast_pow,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int) < 2))))]
  exact Int.emod_emod_of_dvd _ dvd

theorem product_low (width : 0 < w) (ρ : Inputs) (x y : Expr) (sign : Bool)
    (a : x.eval ρ < 2^w) (d : y.eval ρ < 2^w) :
    (State.product w (x.eval ρ) (y.eval ρ) sign).1 % 2^w =
      (Expr.binary .mul w x y).eval ρ := by
  rw [State.product,Expr.binary_eval,Op.run]
  dsimp only
  rw [wrap_low]
  cases sign
  · simp only [Bool.false_eq_true,ite_false,Word.wrap,← Int.natCast_mul]
    exact congrArg Int.toNat (Int.natCast_emod _ _ |>.trans (by rw [Int.natCast_pow]; rfl)).symm
  · rw [ite_eq_left rfl,signed_word width,signed_word width,wrapped]
    have raw : x.eval ρ < (signedType w).modulus ∧ y.eval ρ < (signedType w).modulus := ⟨a,d⟩
    have wrap := (BIR.Generic.wrapping_arithmetic raw.1 raw.2).2.2.1
    simp only [BIR.Generic.plain,guard,ite_eq_left raw,bind,pure,Option.bind,Option.some.injEq] at wrap
    exact wrap

theorem Rel.product (r : Rel b c n f m) (ok : f.product true d a z = some u) :
    Core b c n m u (m.core.imul d a z) := by
  simp only [File.product,guard,Bool.and_eq_true,Nat.beq_eq_true_eq] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨⟨lhs,eq⟩,pair⟩ := valid
  obtain ⟨_,src,pos,_⟩ := args_ok pair
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,left,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,right,put⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨read,lo⟩ := r.num lhs left
  obtain ⟨read',hi⟩ := r.rhs src right
  rw [eq] at lo
  simp only [State.imul,read,read',bind,Except.bind]
  exact (r.withFlags (product_ok pos b.arg x y true)).write put (product_low pos b.arg x y true lo hi)

theorem Rel.multiply (r : Rel b c n f m) (ok : f.multiply sign a = some u) :
    Core b c n m u (m.core.multiply sign a) := by
  simp only [File.multiply,guard] at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,product,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp only [File.product,guard] at product
  split at product <;> try contradiction
  obtain ⟨_,_,product⟩ := Option.bind_eq_some_iff.mp product
  obtain ⟨x,left,product⟩ := Option.bind_eq_some_iff.mp product
  obtain ⟨y,right,put⟩ := Option.bind_eq_some_iff.mp product
  obtain ⟨read,lo⟩ := r.num (a := .reg 0 a.width) rfl left
  obtain ⟨read',hi⟩ := r.num valid.1 right
  have pos : 0 < a.width := by rcases valid.2 with eq|eq <;> rw [eq] <;> decide
  let v := State.product a.width (x.eval b.arg) (y.eval b.arg) sign
  have first := (r.withFlags (product_ok pos b.arg x y sign)).put (i := 0) (w := a.width)
    (h := false) put (x := v.1%2^a.width) (by rw [Nat.mod_mod]; exact product_low pos b.arg x y sign lo hi)
  obtain ⟨s,write,h⟩ := first
  change Except.ok (ε := Fault) (State.put _ GP.rax _ a.width) = .ok s at write
  cases write
  have gp : m.core.gp GP.rax a.width = .ok (x.eval b.arg) := read
  simp only [State.multiply,gp,read',bind,Except.bind,pure,Except.pure,State.writePair,
    ite_eq_right (show ¬a.width = 8 by rcases valid.2 with eq|eq <;> rw [eq] <;> decide),
    Nat.beq_eq_true_eq]
  refine ⟨_,rfl,h.set GP.rdx (by decide) (x := v.1/2^a.width) (h := false) (w := a.width)
    (v := ((v.1/2^a.width)%2^a.width).toUInt64) ?_ trivial⟩
  rw [Regs.write,Regs.set_same,ite_eq_left (show a.width ≥ 32 by
    rcases valid.2 with eq|eq <;> rw [eq] <;> decide)]

end Oath.X64.LLVM.Arch
