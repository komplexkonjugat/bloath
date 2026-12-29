import Oath.Wasm.Effects

namespace Oath.Wasm.Structural
open Oath.BIR.Generic (World Instruction execute Integer)
set_option backward.match.sparseCases false

variable {p : Program} {l : Layout} {s : BIR.Generic.State} {w : World} {row : Instruction}
  {stmt : Statement}

theorem guarded {α : Type} {test : Prop} [Decidable test] {x : α} {y : Option α}
    (h : (do guard test; y) = some x) : test ∧ y = some x := by
  obtain ⟨_,ok,done⟩ := Option.bind_eq_some_iff.mp h
  unfold guard at ok
  split at ok
  · exact ⟨by assumption,done⟩
  · contradiction

theorem branch_effect {c y n : Nat} (ok : Defined p s w row)
    (act : row.action = .branch c y n) (dest : links p l row.action = true) :
    EffectAt p l s w row (.jump (.choose (reg c) (.lit y) (.lit n))) := by
  delta links at dest
  simp only [act,destination,Bool.and_eq_true_iff,decide_eq_true_eq] at dest
  obtain ⟨⟨yes,small⟩,no,lt⟩ := dest
  have flag : ∃ b : Bool, BIR.Generic.word s c = some b.toNat := by
    cases h : BIR.Generic.word s c with
    | none => exact False.elim (ok.supported (by simp only [execute,act,h]))
    | some a =>
      by_cases one : a = 1
      · exact ⟨true,congrArg some one⟩
      by_cases zero : a = 0
      · exact ⟨false,congrArg some zero⟩
      exact False.elim (ok.supported (by simp only [execute,act,h,one,zero,ite_false]))
  obtain ⟨b,h⟩ := flag
  have cond : Eval s.frame.get (reg c) b.toNat := ⟨h,by cases b <;> decide⟩
  have val := cond.choose (Eval.lit small) (Eval.lit lt)
  refine ⟨_,.jump val.eq ?_,?_⟩
  · cases b <;> first | exact yes | exact no
  · simp only [execute,act,h]
    cases b <;> rfl

theorem lowered (ok : Defined p s w row) (words : Words s.frame.get)
    (dest : links p l row.action = true) (low : lower p.functions row.action = some stmt) :
    EffectAt p l s w row stmt := by
  cases act : row.action <;> rw [act] at low <;> try contradiction
  case guard c mode =>
    cases c <;> try contradiction
    case arithmetic d t op x y =>
      obtain ⟨test,eq⟩ := guarded low
      cases eq
      obtain ⟨size,allowed⟩ := Bool.and_eq_true_iff.mp test
      apply guard_effect ok words act (size_iff.mp size)
      cases mode <;> first | exact .inl rfl | exact .inr rfl | contradiction
  case literal d n =>
    obtain ⟨small,eq⟩ := guarded low
    cases eq
    exact put_effect (Eval.lit small) (by simp only [execute,act])
  case baked d init =>
    delta lower at low
    dsimp only at low
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp low
    cases v <;> try contradiction
    obtain ⟨small,eq⟩ := guarded rest
    cases eq
    exact put_effect (Eval.lit small) (by simp only [execute,act,h]; rfl)
  case copy dst src take =>
    cases low
    cases load : s.frame.get src with
    | none => exact False.elim (ok.supported (by simp only [execute,act,load]))
    | some datum =>
      obtain ⟨n,rfl,small⟩ := words _ _ load
      refine ⟨.write dst n (if take then some src else none),.write ?_ small,?_⟩
      · rw [Expr.eval,load]; rfl
      · simp only [execute,act,load]; rfl
  case drop slot =>
    cases low
    refine ⟨.forget slot,.forget,?_⟩
    simp only [execute,act]; rfl
  case cast d t u x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    obtain ⟨src,dst⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,h])
    exact put_effect (((words.read read).extend (size_iff.mp src) ha).cutInt
      ((size_iff (t := u)).mp dst)) (by simp only [execute,act,get])
  case complement d n x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    let t := Integer.mk n false
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,t,h])
    have val := Eval.complement ((size_iff (t := t)).mp test) (words.read read) ha
    change BIR.Generic.operand s n x = some a at get
    apply put_effect val
    simp only [execute,act,get]; rfl
  case negWrap d t x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,h])
    exact put_effect (Eval.negate (size_iff.mp test) (words.read read) ha)
      (by simp only [execute,act,get])
  case binary =>
    obtain ⟨test,rest⟩ := guarded low
    obtain ⟨e,op,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact binary_effect ok words act (size_iff.mp test) op
  case jump j =>
    cases low
    delta links at dest
    rw [act] at dest
    change destination p l j = true at dest
    obtain ⟨mem,small⟩ := Bool.and_eq_true_iff.mp dest
    exact ⟨_,.jump (Eval.lit (of_decide_eq_true small)).eq mem,by simp only [execute,act]; rfl⟩
  case branch => cases low; exact branch_effect ok act dest
  case switch x cases fallback =>
    cases low
    delta links at dest
    simp only [act] at dest
    obtain ⟨base,valid⟩ := Bool.and_eq_true_iff.mp dest
    cases read : BIR.Generic.word s x with
    | none => exact False.elim (ok.supported (by simp only [execute,act,read]))
    | some a =>
      obtain ⟨val,mem⟩ := switch_select (words.read read) base valid
      exact ⟨_,.jump val.eq mem,by simp only [execute,act,read]; rfl⟩
  case direct =>
    obtain ⟨test,rest⟩ := guarded low
    obtain ⟨i,num,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact direct_effect ok words act dest test num
  case ret r =>
    cases low
    cases read : s.frame.get (.reg r) with
    | none => exact False.elim (ok.supported (by simp only [execute,act,read]))
    | some datum =>
      obtain ⟨n,rfl,_⟩ := words _ _ read
      refine ⟨_,.ret read,?_⟩
      simp only [execute,act,read,Change.next]
      cases s.saved <;> rfl
  case trap k =>
    obtain ⟨_,eq⟩ := guarded low
    cases eq
    exact ⟨.trap k,.trap,by simp only [execute,act]; rfl⟩

end Oath.Wasm.Structural
