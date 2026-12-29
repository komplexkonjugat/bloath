import Oath.Wasm.Operands

/- The source boundary excludes exactly the failed checks and open
   requests that cannot occur on a total word or trap execution. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Datum Values World Instruction Action Binding execute calculate checked
  finish Integer Arithmetic)
set_option backward.match.sparseCases false

variable {p : Program} {l : Layout} {s : BIR.Generic.State} {w : World} {row : Instruction}
  {stmt : Statement} {δ : Change} {x y d a b : Nat} {t : Integer}

structure Defined (p : Program) (s : BIR.Generic.State) (w : World) (row : Instruction) : Prop where
  closed : ∀ bytes, execute p.code w.mode s w.memory row ≠ .request bytes
  supported : execute p.code w.mode s w.memory row ≠ finish s w.memory .unsupported
  proved : execute p.code w.mode s w.memory row ≠ finish s w.memory (.proofGap row.origin)

def EffectAt (p : Program) (l : Layout) (s : BIR.Generic.State) (w : World)
    (row : Instruction) (stmt : Statement) :=
  ∃ δ, Computes p l s.frame.get stmt δ ∧
    let j := δ.next p s w row.origin
    execute p.code w.mode s w.memory row = .tick j.1 j.2.memory

theorem effect_step (hit : BIR.Generic.fetch p.code (BIR.Generic.point s) = some row)
    (h : EffectAt p l s w row stmt) :
    ∃ δ, Computes p l s.frame.get stmt δ ∧ edge p.code (.run s,w) (δ.next p s w row.origin) := by
  obtain ⟨change,val,exec⟩ := h
  refine ⟨change,val,(BIR.Generic.tick_iff hit w exec).mpr ?_⟩
  cases change <;> first | rfl | (simp only [Change.next]; split <;> rfl)

theorem put_effect {e : Expr} (hx : Eval s.frame.get e a)
    (run : execute p.code w.mode s w.memory row = .tick (.run (BIR.Generic.write s d a)) w.memory) :
    EffectAt p l s w row (.put (.reg d) e) :=
  ⟨.write (.reg d) a none,.write hx.eq hx.lt,run⟩

theorem Defined.operand (ok : Defined p s w row)
    (miss : BIR.Generic.operand s t.bits x = none → execute p.code w.mode s w.memory row = .request []) :
    ∃ a, BIR.Generic.operand s t.bits x = some a ∧ BIR.Generic.word s x = some a ∧ a < t.modulus := by
  cases h : BIR.Generic.operand s t.bits x with
  | none => exact False.elim (ok.closed _ (miss h))
  | some a => exact ⟨a,rfl,BIR.Generic.operand_iff.mp h⟩

theorem guard_error {op : Arithmetic} {k : Nat} (h : calculate t op a b = .error k) : k ≠ 4 := by
  cases op <;> simp only [calculate] at h
  all_goals
    repeat' first | contradiction | split at h
  all_goals cases h <;> decide

theorem guard_effect {op : Arithmetic} {mode : BIR.Bounds}
    (ok : Defined p s w row) (words : Words s.frame.get)
    (act : row.action = .guard (.arithmetic d t op x y) mode)
    (size : Size t) (allowed : mode = .checked ∨ mode = .proved) :
    EffectAt p l s w row (arithmetic d t op (reg x) (reg y) (mode == .proved)) := by
  have run : execute p.code w.mode s w.memory row =
      BIR.Generic.checked s w.memory row.origin (.arithmetic d t op x y) mode := by
    simp only [execute,act]
  have args : ∃ a b, BIR.Generic.word s x = some a ∧ BIR.Generic.word s y = some b ∧
      a < t.modulus ∧ b < t.modulus := by
    have miss : (BIR.Generic.Check.arithmetic d t op x y).eval s w.memory ≠ none := by
      intro bad
      apply ok.closed []
      rcases allowed with rfl|rfl <;> simp only [run,BIR.Generic.checked,checked.resolve,bad]
    cases hx : BIR.Generic.word s x with
    | none => exact False.elim (miss (by simp [BIR.Generic.Check.eval,hx]))
    | some a =>
      cases hy : BIR.Generic.word s y with
      | none => exact False.elim (miss (by simp [BIR.Generic.Check.eval,hx,hy]))
      | some b =>
        by_cases bound : a < t.modulus ∧ b < t.modulus
        · exact ⟨a,b,rfl,rfl,bound⟩
        · exact False.elim (miss (by simp [BIR.Generic.Check.eval,hx,hy,guard,bound]))
  obtain ⟨a,b,hx,hy,ha,hb⟩ := args
  have val := arithmetic_value (p := p) (l := l) (d := d) (proved := mode == .proved)
    size (words.read hx) (words.read hy) ha hb op
  cases answer : calculate t op a b with
  | ok n =>
    rw [answer] at val
    obtain ⟨_,_,replace,tick⟩ := BIR.Generic.arithmetic_success hx hy ha hb answer w.memory d row.origin
    refine ⟨.write (.reg d) n none,val,?_⟩
    rcases allowed with rfl|rfl
    · exact run.trans tick
    · exact run.trans (replace.trans tick)
  | error k =>
    rw [answer] at val
    obtain ⟨_,trap,gap⟩ := BIR.Generic.arithmetic_failure hx hy ha hb answer w.memory d row.origin
    rcases allowed with rfl|rfl
    · refine ⟨.trap k,val rfl,?_⟩
      simp only [Change.next,BIR.Generic.terminalExit,guard_error answer,ite_false]
      exact run.trans trap
    · exact False.elim (ok.proved (run.trans gap))

theorem binary_effect {k : Nat} {e : Expr} (ok : Defined p s w row) (words : Words s.frame.get)
    (act : row.action = .binary d t k x y) (size : Size t)
    (op : binary t k (reg x) (reg y) = some e) : EffectAt p l s w row (.put (.reg d) e) := by
  let value := do BIR.Generic.plain t k (← BIR.Generic.word s x) (← BIR.Generic.word s y)
  cases h : value with
  | none =>
    refine False.elim (ok.closed [] ?_)
    unfold value at h
    simp only [execute,act,h]
  | some n =>
    obtain ⟨a,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hy,answer⟩ := Option.bind_eq_some_iff.mp rest
    apply put_effect (Eval.binary_value size (words.read hx) (words.read hy) answer op)
    unfold value at h
    simp only [execute,act,h]

theorem direct_effect {id index width : Nat} {bs : List Binding} {bytes : Bytes}
    (ok : Defined p s w row) (words : Words s.frame.get)
    (act : row.action = .direct d width id bs bytes)
    (dest : links p l row.action = true)
    (shape : arguments bs 0 = true) (num : number p.functions id = some index) :
    EffectAt p l s w row (.call d index (bs.map Binding.src)) := by
  cases bound : BIR.Generic.bindArgs s bs with
  | none => exact False.elim (ok.closed bytes (by simp only [execute,act,bound]))
  | some v =>
    obtain ⟨ns,reads,len,rfl⟩ := bound_inputs words shape bound
    delta links at dest
    simp only [act] at dest
    obtain ⟨g,mem,good⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp dest).2
    simp only [Bool.and_eq_true_iff,Nat.beq_eq_true_eq] at good
    obtain ⟨rfl,arity⟩ := good
    refine ⟨_,.call reads mem num (len.trans arity),?_⟩
    simp only [execute,act,bound]; rfl

end Oath.Wasm.Structural
