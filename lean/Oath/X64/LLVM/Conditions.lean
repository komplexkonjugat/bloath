import Oath.X64.LLVM.Arithmetic

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image Jump Status location operands source)
open BIR.Generic (Integer)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

theorem zero_ok {ρ : Inputs} {g : Flags} (eq : g.zf = some (x.eval ρ == 0)) :
    FlagsOK ρ (.zero w x) g := by
  intro i v h
  simp only [Status.predicate] at h
  split at h <;> try contradiction
  rename_i e
  subst i
  cases h
  rw [Flags.test,eq,Option.map_some,Expr.binary_eval,Op.run,Expr.eval,
    show (x.eval ρ == 0) = decide (x.eval ρ = 0) by rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq]]

theorem cmp_zero (lt : 0 < w) (a : x < 2^w) (d : y < 2^w) :
    (Flags.arithmetic true w x y false).2.zf = some (decide (x = y)) := by
  have val := alu lt ⟨fun _ => 0,fun _ => 0⟩ (.lit x) (.lit y) a d true
  simp only [Expr.binary_eval,Expr.eval,ite_true,Op.run] at val
  change some ((Flags.arithmetic true w x y false).1 == 0) = _
  rw [val]
  apply congrArg some
  rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq,Integer.encode,Integer.modulus,
    ← Int.natCast_inj,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt
      (Int.ofNat_lt.mpr (Nat.two_pow_pos w)))),Int.natCast_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr d),Int.natCast_inj]

theorem cmp_ok (ρ : Inputs) (lt : 0 < w) (a : x.eval ρ < 2^w) (d : y.eval ρ < 2^w) :
    FlagsOK ρ (.compare w x y) (Flags.arithmetic true w (x.eval ρ) (y.eval ρ) false).2 := by
  intro i v h
  let g := (Flags.arithmetic true w (x.eval ρ) (y.eval ρ) false).2
  have carry : g.cf = some (decide (x.eval ρ < y.eval ρ)) := rfl
  have zero : g.zf = _ := cmp_zero lt a d
  change (g.test i).map _ = _
  match i with
  | 0 => contradiction
  | 1 =>
    cases h
    rw [Flags.test,carry,Expr.binary_eval,Op.run]
    simp only [Integer.value,Bool.false_and,Bool.false_eq_true,ite_false,Int.ofNat_lt,Option.map_some]
  | 2 => cases h; rw [Flags.test,zero,Expr.binary_eval,Op.run]; rfl
  | 3 =>
    cases h
    rw [Flags.test,carry,zero,Expr.binary_eval,Op.run]
    simp only [Flags.both,bind,pure,Option.bind,Option.map_some,Integer.value,Bool.false_and,
      Bool.false_eq_true,ite_false,Int.ofNat_le]
    congr 2
    rw [Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,
      Nat.le_iff_lt_or_eq]
  | _+4 => contradiction

theorem test_same (w x : Nat) : Word.bits (· && ·) w x x = x % 2^w := by
  induction w generalizing x with
  | zero => rw [Nat.pow_zero,Nat.mod_one]; rfl
  | succ w ih =>
    rw [Word.bits,ih,← split_low]
    rcases Nat.mod_two_eq_zero_or_one x with eq|eq <;> rw [eq] <;> rfl

def cmp (s : State) (test : Bool) (d a : Operand) : Effect State := do
  let x ← s.read d
  let y ← s.source d.width a
  let flags := if test then Flags.logic d.width (Word.bits (· && ·) d.width x y)
    else (Flags.arithmetic true d.width x y false).2
  return {s with flags}

theorem Rel.compare (r : Rel b c n f m) (hit : f.compare test d a = some u) :
    Core b c n m u (cmp m.core test d a) := by
  simp only [File.compare,guard] at hit
  split at hit <;> try contradiction
  rename_i ok
  obtain ⟨dst,src,pos,_⟩ := args_ok ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨x,left,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,right,check⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨p,read,hp,lo⟩ := r.loc dst left
  obtain ⟨q,read',hq,hi⟩ := r.src src right
  simp only [cmp,read,read',bind,Except.bind,pure,Except.pure]
  split at check
  · next valid =>
    obtain ⟨rfl,rfl,rfl⟩ := valid
    cases check
    have eq : q = 0 := hq
    refine ⟨_,rfl,r.withFlags ?_⟩
    intro i v h
    simp only [Status.predicate] at h
    split at h <;> try contradiction
    rename_i e
    subst i
    cases h
    rw [eq] at hi ⊢
    simp only [Bool.false_eq_true,ite_false,Flags.test,cmp_zero pos lo hi,decide_eq_false hp.2]
    rfl
  · obtain ⟨_,xv,next⟩ := Option.bind_eq_some_iff.mp check
    obtain ⟨_,yv,out⟩ := Option.bind_eq_some_iff.mp next
    cases File.bits_eq xv
    cases File.bits_eq yv
    change p = _ at hp
    change q = _ at hq
    subst p q
    split at out
    · next yes =>
      split at out <;> try contradiction
      rename_i same
      cases same
      cases out
      rw [ite_eq_left yes,test_same,Nat.mod_eq_of_lt lo]
      exact ⟨_,rfl,r.withFlags (zero_ok rfl)⟩
    · next no =>
      cases out
      rw [ite_eq_right no]
      exact ⟨_,rfl,r.withFlags (cmp_ok b.arg pos lo hi)⟩

theorem select_branch {f : Status} (ok : FlagsOK ρ f g) (hit : Target.branch f cc yes no = some t) :
    ∃ b, g.condition cc = some b ∧ t.move.pick ρ = .run (if b then yes else no) := by
  obtain ⟨x,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,test,eq⟩ := Option.map_eq_some_iff.mp (ok _ _ read)
  cases hit
  rw [Flags.condition,test,Option.map_some]
  refine ⟨_,rfl,?_⟩
  by_cases even : cc%2 = 0 <;>
    simp only [Nat.beq_eq_true_eq,even,ite_true,ite_false,Target.Transfer.move,branch_pick,← eq] <;>
    cases v <;> rfl

end Oath.X64.LLVM.Arch
