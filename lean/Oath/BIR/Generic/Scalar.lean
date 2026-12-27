import Oath.BIR.Generic.Arithmetic
import Oath.BIR.Generic.Bitwise
import Oath.BIR.Generic.Elimination
import Oath.BIR.Generic.Operations

/- Connect the word laws to packets. All positive step claims determine
   the complete successor, including memory, history and suspended calls. -/
namespace Oath.BIR.Generic

set_option backward.match.sparseCases false

theorem tick_iff (hit : fetch p (point s) = some i) (w : World)
    (run : execute p w.mode s w.memory i = .tick c m) :
    Step (dispatch p) (.run s,w) j ↔ j = (c,{w with memory := m}) := by
  have h : dispatch p (.run s,w) = Packets.Op.tick c m := by
    simp only [dispatch,hit,run]; rfl
  unfold Step
  rw [h]
  exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩

theorem write_frame (s : State) (d v : Nat) :
    word (write s d v) d = some v ∧ (write s d v).id = s.id ∧
    (write s d v).saved = s.saved ∧ (write s d v).frame.block = s.frame.block ∧
    (write s d v).frame.pc = s.frame.pc + 1 ∧
    ∀ x, x ≠ .reg d → (write s d v).frame.get x = s.frame.get x := by
  refine ⟨?_,rfl,rfl,rfl,rfl,fun x ne => (assign_frame s _ x _ ne).1⟩
  simp [word,write,Stack.write,Frame.write]

theorem operand_iff : operand s width x = some a ↔ word s x = some a ∧ a < 2^width := by
  simp [operand,guard,Option.bind_eq_some_iff]

theorem unary_steps {t : Integer} (read : word s x = some a) (raw : a < t.modulus)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) (dst : Integer) :
    execute p mode s m {action := .complement d t.bits x} =
      .tick (.run (write s d (t.modulus-1-a))) m ∧
    execute p mode s m {action := .negWrap d t x} =
      .tick (.run (write s d (t.encode (-t.value a)))) m ∧
    execute p mode s m {action := .cast d t dst x} =
      .tick (.run (write s d (dst.encode (t.value a)))) m ∧
    t.modulus-1-a < t.modulus ∧ t.encode (-t.value a) < t.modulus ∧
      dst.encode (t.value a) < dst.modulus := by
  have op : operand s t.bits x = some a := operand_iff.mpr ⟨read,raw⟩
  refine ⟨?_,?_,?_,(complement raw).1,t.encode_range _,dst.encode_range _⟩ <;>
    simp only [execute,op,Integer.modulus]

theorem binary_step (read : word s x = some a) (other : word s y = some b)
    (ok : plain t tag a b = some v) (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    execute p mode s m {action := .binary d t tag x y} = .tick (.run (write s d v)) m := by
  simp [execute,read,other,ok]

-- An out-of-range word is an open request, never a successful reduction
-- obtained by silently truncating the operand.
theorem unary_invalid {t : Integer} (read : word s x = some a) (bad : t.modulus ≤ a)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) (dst : Integer) :
    execute p mode s m {action := .complement d t.bits x} = .request [] ∧
    execute p mode s m {action := .negWrap d t x} = .request [] ∧
    execute p mode s m {action := .cast d t dst x} = .request [] := by
  have op : operand s t.bits x = none := by
    simp [operand,read,guard]; exact bad
  simp only [execute,op,and_self]

theorem binary_invalid {t : Integer} (read : word s x = some a) (other : word s y = some b)
    (bad : ¬ (a < t.modulus ∧ b < t.modulus)) (p : Code) (mode : Mode)
    (m : Memory) (d tag : Nat) (op : Arithmetic) (ann : Bounds) :
    execute p mode s m {action := .binary d t tag x y} = .request [] ∧
    execute p mode s m {action := .guard (.arithmetic d t op x y) ann} = .request [] ∧
    ¬ Precondition (.arithmetic d t op x y) s m := by
  have none : plain t tag a b = Option.none := by simp [plain,guard,bad]
  have miss : (Check.arithmetic d t op x y).eval s m = Option.none := by
    simp [Check.eval,read,other,guard,bad]
  have noIndex : (Check.arithmetic d t op x y).index s = Option.none := rfl
  cases ann <;> simp [execute,read,other,none,Precondition,checked,Check.rejectsMax,noIndex,checked.resolve,miss]

theorem arithmetic_iff :
    Precondition (.arithmetic d t op x y) s m ↔
      ∃ a b v, word s x = some a ∧ word s y = some b ∧
        a < t.modulus ∧ b < t.modulus ∧ calculate t op a b = .ok v := by
  constructor
  · rintro ⟨result,h⟩
    simp [Check.eval,Option.bind_eq_some_iff] at h
    obtain ⟨a,read,b,other,⟨_,hg⟩,ok⟩ := h
    unfold guard at hg
    split at hg
    · next valid =>
      cases h : calculate t op a b with
      | error => rw [h] at ok; contradiction
      | ok v => exact ⟨a,b,v,read,other,valid.1,valid.2,h⟩
    · contradiction
  · rintro ⟨a,b,v,read,other,ha,hb,ok⟩
    refine ⟨(write s d v,m),?_⟩
    simp [Check.eval,read,other,ha,hb,ok]; rfl

theorem arithmetic_success {t : Integer} (read : word s x = some a) (other : word s y = some b)
    (ha : a < t.modulus) (hb : b < t.modulus) (ok : calculate t op a b = .ok v)
    (m : Memory) (d : Nat) (o : Origin) :
    let c := Check.arithmetic d t op x y
    v < t.modulus ∧ Precondition c s m ∧
      checked s m o c .proved = checked s m o c .checked ∧
      checked s m o c .checked = .tick (.run (write s d v)) m := by
  intro c
  have pass : Precondition c s m := arithmetic_iff.mpr ⟨a,b,v,read,other,ha,hb,ok⟩
  refine ⟨calculate_range ok,pass,replacement pass o,?_⟩
  simp [c,checked,checked.resolve,Check.eval,guard,read,other,ha,hb,ok,Except.map]

theorem arithmetic_failure {t : Integer} (read : word s x = some a) (other : word s y = some b)
    (ha : a < t.modulus) (hb : b < t.modulus) (fail : calculate t op a b = .error k)
    (m : Memory) (d : Nat) (o : Origin) :
    let c := Check.arithmetic d t op x y
    ¬Precondition c s m ∧ checked s m o c .checked = finish s m (.trap k o) ∧
      checked s m o c .proved = finish s m (.proofGap o) := by
  simp [Precondition,checked,checked.resolve,Check.eval,guard,read,other,ha,hb,fail,Except.map]

theorem index_max {c : Check} (index : c.index s = some i) (m : Memory) (o : Origin) (n : Nat) :
    (n < i → checked s m o c (.indexMax n) = finish s m (.proofGap o)) ∧
    (i ≤ n → checked s m o c (.indexMax n) = checked s m o c .checked) := by
  have allowed : c.rejectsMax = false := by cases c <;> first | rfl | contradiction
  constructor
  · intro exceeds; simp [checked,allowed,index,exceeds]
  · intro within; simp [checked,allowed,index,Nat.not_lt.mpr within,checked.resolve]

theorem entry_denied (p : Code) (mode : Mode) (s : State) (k : Nat) (o : Origin) :
    terminalExit p mode s k o = .denied ↔ mode = .contract ∧ s.saved = [] ∧ k = 4 := by
  cases h : s.saved <;> cases mode <;> by_cases req : k = 4 <;> simp [terminalExit,h,req]

theorem caller_blame {s : State} (saved : s.saved = caller :: rest)
    (site : fetch p ⟨caller.id,caller.frame.block,caller.frame.pc⟩ = some call)
    (hit : fetch p (point s) = some i) (trap : i.action = .trap 4) (w : World) :
    blame p s 4 i.origin = (caller.id,call.origin) ∧
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.stop s (.trap 4 call.origin (some caller.id)),{w with memory := w.memory.unwind}) := by
  have atCall : blame p s 4 i.origin = (caller.id,call.origin) := by
    simp [blame,saved,site]
  refine ⟨atCall,fun _ => tick_iff hit w ?_⟩
  simp [execute,trap,terminalExit,atCall,saved,finish]

theorem own_blame (other : k ≠ 4) (hit : fetch p (point s) = some i)
    (trap : i.action = .trap k) (w : World) :
    blame p s k i.origin = (s.id,i.origin) ∧
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.stop s (.trap k i.origin),{w with memory := w.memory.unwind}) := by
  refine ⟨by simp [blame,other],fun _ => tick_iff hit w ?_⟩
  simp [execute,trap,terminalExit,other,finish]

namespace V31

theorem arithmetic_tags {op : Arithmetic} (binary : op ≠ .neg) :
    arithmeticTag op.tags.1 = some (op,.checked) ∧ arithmeticTag op.tags.2 = some (op,.proved) := by
  cases op <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem binary_tags {l : Layout} {op : Arithmetic} (binary : op ≠ .neg)
    (left : nth l.regs x = some ty) (right : nth l.regs y = some ty) (dst : nth l.regs d = some ty)
    (kind : nth l.types ty = some (.number t)) (span : Wire.Span) :
    binaryOp l d ty op.tags.1 x y span = some (.guard (.arithmetic d t op x y) .checked,[span]) ∧
    binaryOp l d ty op.tags.2 x y span = some (.guard (.arithmetic d t op x y) .proved,[span]) := by
  have ordinary : op.tags.1 ≠ 19 ∧ op.tags.2 ≠ 19 ∧ op.tags.1 < 21 ∧ 26 < op.tags.2 := by
    cases op <;> first | contradiction | decide
  obtain ⟨c,p,lo,hi⟩ := ordinary
  obtain ⟨checked,proved⟩ := arithmetic_tags binary
  delta binaryOp
  rw [left,right,dst,kind,checked,proved]
  simp [c,p,Nat.not_le.mpr lo,Nat.not_le.mpr hi]

theorem negation_tags {l : Layout} (src : nth l.regs x = some ty) (dst : nth l.regs d = some ty)
    (kind : nth l.types ty = some (.number t)) (sign : t.signed = true) (span : Wire.Span) :
    unaryOp l d ty 0 x span = some (.guard (.arithmetic d t .neg x x) .checked,[span]) ∧
    unaryOp l d ty 1 x span = some (.negWrap d t x,[]) ∧
    unaryOp l d ty 9 x span = some (.guard (.arithmetic d t .neg x x) .proved,[span]) := by
  -- Reduce the known type directly. Generating a splitter for every
  -- possible Kind here would import Lean's sparse matcher.
  have regs : ¬ (nth l.regs x ≠ some ty ∨ nth l.regs d ≠ some ty) := by simp [src,dst]
  obtain ⟨w,s⟩ := t
  change s = true at sign
  subst s
  delta unaryOp
  rw [kind,ite_eq_right regs,ite_eq_right regs,ite_eq_right regs]
  exact ⟨rfl,rfl,rfl⟩

theorem cast_tags {l : Layout} (fromReg : nth l.regs x = some a) (toReg : nth l.regs d = some b)
    (src : nth l.types a = some (.number t)) (dst : nth l.types b = some (.number u)) :
    castOp l d a b k x = some (.cast d t u x,[]) ↔
      (k = 0 ∧ t.signed = true ∧ t.bits < u.bits) ∨
      (k = 1 ∧ t.signed = false ∧ t.bits < u.bits) ∨
      (k = 2 ∧ u.bits < t.bits) ∨ (k = 9 ∧ t.bits = u.bits) := by
  by_cases float : k = 7
  · subst k
    simp [castOp,FloatOp.decode,FloatOp.typed,fromReg,toReg,src,dst]
  · have eq : castOp l d a b k x = castResult l d a b k x := by
      by_cases bits : k = 9 <;> simp [castOp,src,dst,float,bits]
    rw [eq,castResult,ite_eq_left ⟨fromReg,toReg⟩,src,dst]
    simp only [Bool.not_eq_true',plainOp]
    split <;> simp_all only [iff_self,reduceCtorEq]

end V31
end Oath.BIR.Generic
