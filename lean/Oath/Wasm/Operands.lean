import Oath.Wasm.Checked

namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Datum Values Binding bindArgs projectField)
set_option backward.match.sparseCases false

variable {v : Values} {x : Expr} {a n : Nat} {s : BIR.Generic.State} {bs : List Binding}
  {p : Program} {l : Layout}

theorem Words.read (words : Words s.frame.get) (h : BIR.Generic.word s n = some a) :
    Eval s.frame.get (reg n) a := by
  obtain ⟨d,get,val⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,rfl,lt⟩ := words _ d get
  cases val; exact ⟨h,lt⟩

-- A suffix of the argument list never inherits caller registers. The
-- offset accounts for the arguments already consumed by bindArgs.
theorem bound_suffix (words : Words s.frame.get)
    (shape : arguments bs n = true) (bound : bindArgs s bs = some v) :
    ∃ ns, readArgs s.frame.get (bs.map Binding.src) = some ns ∧ ns.length = bs.length ∧
      (∀ j, v (.reg j) = none) ∧
      ∀ j, v (.slot (n+j)) = (lookup ns j).map Datum.word := by
  induction bs generalizing n v with
  | nil =>
    cases bound
    exact ⟨[],rfl,rfl,fun _ => rfl,fun j => by cases j <;> rfl⟩
  | cons b bs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨both,_⟩ := Bool.and_eq_true_iff.mp head
    have slot : b.slot = n := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp both).1
    have path : b.path = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).2
    obtain ⟨d,load,h⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨more,next,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    have src : s.frame.get b.src = some d := by
      rw [projectField,path] at load
      cases get : s.frame.get b.src with
      | none => rw [get] at load; contradiction
      | some a => rw [get] at load; exact load
    obtain ⟨a,rfl,_⟩ := words _ _ src
    obtain ⟨ns,reads,len,regs,slots⟩ := ih rest next
    refine ⟨a::ns,?_,congrArg Nat.succ len,?_,?_⟩
    · unfold readArgs at reads ⊢
      rw [List.map_cons,List.mapM_cons,src,reads]; rfl
    · intro j; simp only [reduceCtorEq,ite_false,regs]
    · intro j
      rw [slot]
      dsimp only
      cases j with
      | zero => rw [Nat.add_zero,ite_eq_left rfl]; rfl
      | succ j =>
        have ne : BIR.Loc.slot (n+(j+1)) ≠ .slot n :=
          fun eq => Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j)) (BIR.Loc.slot.inj eq)
        rw [ite_eq_right ne,← Nat.add_assoc,Nat.add_right_comm n j 1]
        exact slots j

theorem bound_inputs (words : Words s.frame.get) (shape : arguments bs 0 = true)
    (bound : bindArgs s bs = some v) :
    ∃ ns, readArgs s.frame.get (bs.map Binding.src) = some ns ∧ ns.length = bs.length ∧
      v = input ns := by
  obtain ⟨ns,reads,len,regs,slots⟩ := bound_suffix words shape bound
  refine ⟨ns,reads,len,?_⟩
  funext loc
  cases loc with
  | reg j => exact regs j
  | slot j => simpa only [Nat.zero_add,input] using slots j

theorem switch_select (hx : Eval v x a) {cases : List (Nat × Nat)} {fallback : Nat}
    (base : destination p l fallback = true)
    (valid : cases.all (fun (u,b) => u < 2^64 && destination p l b) = true) :
    let b := (cases.lookup a).getD fallback
    Eval v (cases.foldr (fun q rest =>
      Expr.choose (.bin 0x51 x (.lit q.1)) (.lit q.2) rest) (.lit fallback)) b ∧
      (p.blocks l).contains b = true := by
  induction cases with
  | nil =>
    obtain ⟨dest,small⟩ := Bool.and_eq_true_iff.mp base
    exact ⟨Eval.lit (of_decide_eq_true small),dest⟩
  | cons pair tail ih =>
    obtain ⟨u,b⟩ := pair
    simp only [List.all_cons,destination,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
    obtain ⟨⟨lt,dest,small⟩,rest⟩ := valid
    obtain ⟨value,ok⟩ := ih rest
    have choice := (hx.equal (Eval.lit lt)).choose (Eval.lit small) value
    rw [List.lookup_cons,List.foldr_cons]
    by_cases h : a = u
    · subst u; rw [beq_self_eq_true]; rw [decide_eq_true rfl] at choice
      exact ⟨choice,dest⟩
    · rw [beq_eq_false_iff_ne.mpr h]; rw [decide_eq_false h] at choice
      exact ⟨choice,ok⟩

end Oath.Wasm.Structural
