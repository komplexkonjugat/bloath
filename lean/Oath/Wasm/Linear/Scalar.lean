import Oath.Wasm.Linear.Effect

/- Only the arguments of a direct word call have to be scalar. Other
   caller locations may hold live objects or view descriptors. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR.Generic (Datum Values Binding bindArgs projectField World Instruction execute
  Integer Arithmetic calculate checked)
set_option backward.match.sparseCases false

variable {s : BIR.Generic.State} {bs : List BIR.Generic.Binding} {n : Nat} {v : Values}
  {p : Program} {l : Layout} {w : World} {row : Instruction} {t : Integer}
  {g : Image} {c : Site} {ls : Locals} {r : Ram} {stmt : Statement}

private theorem suffix (shape : arguments bs n) (bound : bindArgs s bs = some v) :
    ∃ ns, readArgs s.frame.get (bs.map Binding.src) = some ns ∧ ns.length = bs.length ∧
      (∀ j, v (.reg j) = none) ∧
      ∀ j, v (.slot (n+j)) = (lookup ns j).map Datum.word := by
  induction bs generalizing n v with
  | nil =>
    cases bound
    exact ⟨[],rfl,rfl,fun _ => rfl,fun j => by cases j <;> rfl⟩
  | cons b bs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨both,scalar⟩ := Bool.and_eq_true_iff.mp head
    have slot : b.slot = n := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp both).1
    have path : b.path = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp both).2
    obtain ⟨d,load,h⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨ok,h⟩ := guarded h
    obtain ⟨more,next,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    have src : s.frame.get b.src = some d := by
      rw [projectField,path] at load
      cases get : s.frame.get b.src with
      | none => rw [get] at load; contradiction
      | some a => rw [get] at load; exact load
    have word : ∃ a, d = .word a := by
      generalize b.type = ty at scalar ok
      cases ty <;> try contradiction
      next leaf =>
        cases leaf <;> try contradiction
        cases d <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨a,rfl⟩ := word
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

theorem call_effect {d width id index : Nat} {bytes : Bytes}
    (ok : Defined p s w row) (act : row.action = .direct d width id bs bytes)
    (dest : links p l row.action) (shape : arguments bs 0) (num : number p.functions id = some index) :
    EffectAt p l s w row (.call d index (bs.map Binding.src)) := by
  cases bound : bindArgs s bs with
  | none => exact False.elim (ok.closed bytes (by simp only [execute,act,bound]))
  | some v =>
    obtain ⟨ns,reads,len,regs,slots⟩ := suffix shape bound
    have eq : v = input ns := by
      funext loc
      cases loc with
      | reg j => exact regs j
      | slot j => simpa only [Nat.zero_add,input] using slots j
    subst v
    delta links at dest
    simp only [act] at dest
    obtain ⟨f,mem,good⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp dest).2
    simp only [Bool.and_eq_true_iff,Nat.beq_eq_true_eq] at good
    obtain ⟨rfl,arity⟩ := good
    refine ⟨_,.call reads mem num (len.trans arity),?_⟩
    simp only [execute,act,bound]; rfl

theorem arithmetic_effect {mode : BIR.Bounds} {op : Arithmetic} {x y d : Nat}
    (h : Row g l c r ls s w row) (act : row.action = .guard (.arithmetic d t op x y) mode)
    (size : Size t) (allowed : mode = .checked ∨ mode = .proved) :
    EffectAt g.p l s w row (arithmetic d t op (reg x) (reg y) (mode == .proved)) := by
  have run : execute g.p.code w.mode s w.memory row =
      BIR.Generic.checked s w.memory row.origin (.arithmetic d t op x y) mode := by simp only [execute,act]
  have args : ∃ a b, BIR.Generic.word s x = some a ∧ BIR.Generic.word s y = some b ∧
      a < t.modulus ∧ b < t.modulus := by
    have miss : (BIR.Generic.Check.arithmetic d t op x y).eval s w.memory ≠ none := by
      intro bad
      apply h.ok.closed []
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
  have val := arithmetic_value (p := g.p) (l := l) (d := d) (proved := mode == .proved)
    size (h.live.read hx) (h.live.read hy) ha hb op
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
    · exact False.elim (h.ok.proved (run.trans gap))

theorem word_effect (h : Row g l c r ls s w row)
    (shape : scalarRow (g.plan l) l row.action) (low : lower g.p.functions row.action = some stmt) :
    EffectAt g.p l s w row stmt := by
  have ok := h.ok
  have dest : links g.p l row.action = true := h.dest
  cases act : row.action <;> rw [act] at low <;> try contradiction
  case guard check mode =>
    cases check <;> try contradiction
    case arithmetic =>
      obtain ⟨test,eq⟩ := guarded low
      cases eq
      obtain ⟨size,allowed⟩ := Bool.and_eq_true_iff.mp test
      apply arithmetic_effect h act (size_iff.mp size)
      cases mode <;> first | exact .inl rfl | exact .inr rfl | contradiction
  case literal =>
    obtain ⟨small,eq⟩ := guarded low
    cases eq
    exact put_effect (Eval.lit small) (by simp only [execute,act])
  case baked =>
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
      rw [act] at shape
      obtain ⟨n,rfl,small,_⟩ := h.live.scalar load (of_decide_eq_true (Bool.and_eq_true_iff.mp shape).2)
      refine ⟨.write dst n (if take then some src else none),.write ?_ small,?_⟩
      · rw [Expr.eval,load]; rfl
      · simp only [execute,act,load]; rfl
  case drop slot =>
    cases low
    exact ⟨.forget slot,.forget,by simp only [execute,act]; rfl⟩
  case cast d t u x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    obtain ⟨src,dst⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,h])
    exact put_effect (((h.live.read read).extend (size_iff.mp src) ha).cutInt
      ((size_iff (t := u)).mp dst)) (by simp only [execute,act,get])
  case complement d n x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    let t := Integer.mk n false
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,t,h])
    have val := Eval.complement ((size_iff (t := t)).mp test) (h.live.read read) ha
    change BIR.Generic.operand s n x = some a at get
    apply put_effect val
    simp only [execute,act,get]; rfl
  case negWrap d t x =>
    obtain ⟨test,eq⟩ := guarded low
    cases eq
    obtain ⟨a,get,read,ha⟩ := ok.operand (t := t) (x := x) (by intro h; simp only [execute,act,h])
    exact put_effect (Eval.negate (size_iff.mp test) (h.live.read read) ha)
      (by simp only [execute,act,get])
  case binary d t k x y =>
    obtain ⟨test,rest⟩ := guarded low
    obtain ⟨e,op,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases value : (do BIR.Generic.plain t k (← BIR.Generic.word s x) (← BIR.Generic.word s y)) with
    | none => exact False.elim (ok.closed [] (by simp only [execute,act,value]))
    | some z =>
      obtain ⟨a,hx,rest⟩ := Option.bind_eq_some_iff.mp value
      obtain ⟨b,hy,answer⟩ := Option.bind_eq_some_iff.mp rest
      apply put_effect (Eval.binary_value (size_iff.mp test) (h.live.read hx) (h.live.read hy) answer op)
      simp only [execute,act,value]
  case jump j =>
    cases low
    delta links at dest
    rw [act] at dest
    change destination g.p l j = true at dest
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
      obtain ⟨val,mem⟩ := switch_select (h.live.read read) base valid
      exact ⟨_,.jump val.eq mem,by simp only [execute,act,read]; rfl⟩
  case direct =>
    obtain ⟨test,rest⟩ := guarded low
    obtain ⟨i,num,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq; exact call_effect ok act dest test num
  case ret i =>
    cases low
    cases read : s.frame.get (.reg i) with
    | none => exact False.elim (ok.supported (by simp only [execute,act,read]))
    | some datum =>
      rw [act] at shape
      obtain ⟨n,rfl,_⟩ := h.live.scalar read (of_decide_eq_true (Bool.and_eq_true_iff.mp shape).2)
      refine ⟨_,.ret read,?_⟩
      simp only [execute,act,read,Change.next]
      cases s.saved <;> rfl
  case trap k =>
    obtain ⟨_,eq⟩ := guarded low
    cases eq
    exact ⟨.trap k,.trap,by simp only [execute,act]; rfl⟩

end Oath.Wasm.Structural.Linear
