import Oath.BIR.Generic.LoopFrame
import Oath.BIR.Generic.Constants

/- Scalar operands are interpreted by the same templates in both
   fragments. Indexed operations additionally bind the slot's current
   extent, its own index register and the annotation on this very row. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

inductive Element where
  | byte | flag

def Element.bits : Element → Nat
  | .byte => 8
  | .flag => 1

inductive Op where
  | scalar (op : Operation)
  | fill (d n src : Nat)
  | array (d : Nat) (regs : List Nat)
  | load (d slot r n : Nat) (elem : Element) (mode : Bounds)
  | store (slot r src n : Nat) (mode : Bounds)

def Op.project : Action → Option Op
  | .fill d n src 8 => some (.fill d n src)
  | .array d (some 1) regs => some (.array d regs)
  | .guard (.load d slot r ⟨8,.owned n⟩) b => some (.load d slot r n .byte b)
  | .guard (.load d slot r ⟨1,.owned n⟩) b => some (.load d slot r n .flag b)
  | .guard (.store slot r src ⟨8,.owned n⟩) b => some (.store slot r src n b)
  | a => (Scalar.project a).map scalar

def Op.action : Op → Action
  | .scalar op => op.action
  | .fill d n src => .fill d n src 8
  | .array d regs => .array d (some 1) regs
  | .load d slot r n elem b => .guard (.load d slot r ⟨elem.bits,.owned n⟩) b
  | .store slot r src n b => .guard (.store slot r src ⟨8,.owned n⟩) b

def num (f : Store) (t : Ty) (r : Nat) : Option Word := do
  let .num u a ← f.get (.reg r) | none
  if u = t then some a else none

def bit (f : Store) (r : Nat) : Option Cond := do
  let .bit c ← f.get (.reg r) | none
  return c

def bytes (f : Store) (slot n : Nat) : Option Bytes := do
  let .bytes size a ← f.get (.slot slot) | none
  if size = n then some a else none

-- Test the register contents, not register numbers or source names.
def flagArgs (f : Store) (i : Nat) : List Nat → Bool
  | [] => true
  | r::rs =>
    match f.get (.reg r) with
    | some (.num .bool (.input j)) => decide (i = j) && flagArgs f (i+1) rs
    | _ => false

def Element.data (f : Store) (slot n : Nat) : Element → Option Bytes
  | .byte => bytes f slot n
  | .flag =>
    match f.get (.slot slot) with
    | some (.flags size) => if size = n then some (inputWords 0 n) else none
    | _ => none

def Element.loaded (a : Word) : Element → Item
  | .byte => .num .u8 a
  | .flag => .bit (.scalar (.lt (.lit 0) (.input 0)) a (.lit 0))

theorem Element.loaded_word (e : Element) (small : a.eval x s < 2^e.bits) :
    (e.loaded a).Valid x s ∧ (e.loaded a).datum x s = .word (a.eval x s) := by
  cases e with
  | byte => exact ⟨small,rfl⟩
  | flag =>
    refine ⟨trivial,?_⟩
    change Datum.word (decide (0 < a.eval x s)).toNat = _
    cases h : a.eval x s with
    | zero => rfl
    | succ k =>
      rw [h] at small
      have zero : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ small))
      subst k; rfl

def passes (x : Inputs) (s : BIR.Values) (c : Option Cond) :=
  (c.map (Cond.eval x s)).getD true

inductive Next where
  | advance (f : Store) (guard : Option Cond := none)
  | jump (target : Nat)
  | fork (condition : Cond) (yes no : Nat)
  | returned (v : Output)
  | trap (kind : Nat)

def emit (f : Store) (d : Nat) (a b : Word) (v : Register × Option Pred) : Next :=
  .advance (f.write (.reg d) (Item.lift a b v.1)) (v.2.map fun op => .scalar op a b)

def literal (t : Ty) (v : Nat) : Item :=
  if t = .bool then .bit (.scalar (.lit (v == 1)) (.lit 0) (.lit 0)) else .num t (.lit v)

def applyScalar (l : Layout) (f : Store) : Operation → Option Next
  | .literal d v _ => do
    let t ← V31.nth l.regs d
    if v < 2^t.bits then return .advance (f.write (.reg d) (literal t v)) else none
  | .copy d r take => do
    return .advance (f.write d (← f.get r) (if take then some r else none))
  | .drop i => some (.advance (dropSlot f i))
  | .invert d r => do return .advance (f.write (.reg d) (.bit (← bit f r).invert))
  | .cast d t u r => do
    let a ← num f t r
    return emit f d a (.lit 0) (cast t u (.input 0))
  | .binary d t _ i j op => do
    if !allowed t op then none else
    let a ← num f t i
    let b ← num f t j
    return emit f d a b (binary t (.input 0) b.rhs op)
  | .jump j => some (.jump j)
  | .branch c y n => do return .fork (← bit f c) y n
  | .ret r => do
    if l.result = .bool then return .returned (.bit (← bit f r))
    return .returned (.num (← num f l.result r))
  | .trap k => some (.trap k)

def applyOp (l : Layout) (f : Store) : Op → Option Next
  | .scalar op => applyScalar l f op
  | .fill d n src => do
    if n ≤ 1048576 then
      return .advance (f.write (.reg d) (.bytes n (.fill (← num f .u8 src))))
    else none
  | .array d regs =>
    if 0 < regs.length ∧ regs.length ≤ 8 ∧ flagArgs f 0 regs then
      some (.advance (f.write (.reg d) (.flags regs.length)))
    else none
  | .load d slot r n elem b => do
    let data ← elem.data f slot n
    let i ← num f .u64 r
    return .advance (f.write (.reg d) (elem.loaded (.load data i))) (some (indexGuard i n b))
  | .store slot r src n b => do
    let data ← bytes f slot n
    let i ← num f .u64 r
    let v ← num f .u8 src
    return .advance (f.write (.slot slot) (.bytes n (.put data i v))) (some (indexGuard i n b))

def step (p : Code) (l : Layout) (f : Store) : Option (Next × Origin) := do
  let i ← fetch p (site l f)
  let op ← Op.project i.action
  if op.action = i.action then return (← applyOp l f op,i.origin) else none

theorem Agrees.num (h : Agrees l x s f u) (read : num f t r = some a) :
    a.eval x s < 2^t.bits ∧ word u r = some (a.eval x s) := by
  obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp read
  cases v with
  | bit | bytes | flags => contradiction
  | num ty b =>
    change (if ty = t then some b else none) = some a at eq
    split at eq
    · cases eq; subst ty
      obtain ⟨valid,live⟩ := h.live _ _ hv
      exact ⟨valid,by rw [word,live]; rfl⟩
    · contradiction

theorem Agrees.bit (h : Agrees l x s f u) (read : bit f r = some b) :
    word u r = some (b.eval x s).toNat := by
  obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp read
  cases v <;> cases eq
  rw [word,(h.live _ _ hv).2]; rfl

theorem Agrees.bytes (h : Agrees l x s f u) (read : bytes f slot n = some a) :
    (n < 2^64 ∧ ∀ i, i < n → a.eval x s i < 2^8) ∧
      u.frame.get (.slot slot) = some (.owned 8 n (a.eval x s)) := by
  obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp read
  cases v with
  | num | bit | flags => contradiction
  | bytes size data =>
    change (if size = n then some data else none) = some a at eq
    split at eq
    · cases eq; subst size; exact h.live _ _ hv
    · contradiction

theorem Agrees.data {e : Element} (h : Agrees l x s f u) (read : e.data f slot n = some a) :
    (n < 2^64 ∧ ∀ i, i < n → a.eval x s i < 2^e.bits) ∧
      u.frame.get (.slot slot) = some (.owned e.bits n (a.eval x s)) := by
  cases e with
  | byte => exact h.bytes read
  | flag =>
    simp only [Element.data] at read
    split at read
    · next size get =>
      split at read
      · cases read; subst size
        obtain ⟨⟨bound,small⟩,live⟩ := h.live _ _ get
        rw [inputWords_eval]
        refine ⟨⟨bound,?_⟩,live⟩
        intro i inside
        rw [words_read inside,Nat.zero_add]
        exact small i inside
      · contradiction
    · contradiction

theorem Agrees.flagArgs (h : Agrees l x s f u) (ok : flagArgs f i rs = true) :
    Generic.gather u rs = some ((words x i rs.length).map Datum.word) ∧
    (words x i rs.length).all (· < 2^1) = true ∧
    ∀ j, j < rs.length → x (i+j) < 2^1 := by
  induction rs generalizing i with
  | nil => exact ⟨rfl,rfl,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
  | cons r rs ih =>
    rw [Loops.flagArgs] at ok
    split at ok
    · next j get =>
      obtain ⟨same,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases of_decide_eq_true same
      obtain ⟨small,live⟩ := h.live _ _ get
      obtain ⟨ready,valid,bounds⟩ := ih tail
      refine ⟨?_,?_,?_⟩
      · unfold Generic.gather at ready ⊢
        rw [List.mapM_cons,live,ready]; rfl
      · rw [List.length_cons,words,List.all_cons,valid,Bool.and_true]
        exact decide_eq_true small
      · intro j inside
        cases j with
        | zero => exact small
        | succ k =>
          rw [← Nat.add_assoc,Nat.add_right_comm]
          exact bounds k (Nat.lt_of_succ_lt_succ inside)
    · contradiction

theorem words_length (n : Nat) : (words x i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,ih]

-- Expose the frame fact for callers which also carry immutable slots
-- outside the scalar/owned store. A take invalidates its source.
def keeps (j : Nat) : Action → Bool
  | .copy d r take => decide (d ≠ .slot j ∧ (take = true → r ≠ .slot j))
  | .drop i | .guard (.store i ..) _ => decide (j ≠ i)
  | _ => true

def Stable (op : Action) (u v : State) :=
  ∀ j, keeps j op = true → v.frame.get (.slot j) = u.frame.get (.slot j)

theorem stable_reg (u : State) (d : Nat) (v : Datum) (op : Action) :
    Stable op u (u.write (.reg d) v) := by
  intro j _
  exact (assign_frame u _ _ v (by nofun)).1

def Next.Sound (p : Code) (l : Layout) (x : Inputs) (s : BIR.Values) (u : State) (op : Action)
    (w : World) (o : Origin) (packet : Packets.Op (.run u)) : Next → Prop
  | .advance f g => passes x s g → ∃ v, Agrees l x s f v ∧ Stable op u v ∧ packet = .tick (.run v) w.memory
  | .jump j => packet = .tick (.run (u.goto j)) w.memory
  | .fork c y n => packet = .tick (.run (u.goto (if c.eval x s then y else n))) w.memory
  | .returned a => packet = finish u w.memory (.returned (.word (a.eval x s)))
  | .trap k => packet = finish u w.memory (terminalExit p w.mode u k o)

theorem emit_sound {v : Register × Option Pred} (h : Agrees l x s f u)
    (law : Scalar.passes (args (a.eval x s) (b.eval x s)) v.2 →
      v.1.Valid (args (a.eval x s) (b.eval x s)) ∧
      packet = Packets.Op.tick (.run (write u d (v.1.eval (args (a.eval x s) (b.eval x s))))) w.memory) :
    Next.Sound p l x s u op w o packet (emit f d a b v) := by
  intro pass
  obtain ⟨valid,eq⟩ := law (by cases v with | mk _ g => cases g <;> exact pass)
  refine ⟨_,h.write (Item.lift_valid _ valid) _ _,stable_reg _ _ _ _,?_⟩
  rw [Item.lift_datum]; exact eq

theorem scalar_sound {op : Operation} (ok : applyScalar l f op = some next) (h : Agrees l x s f u)
    (p : Code) (w : World) (o : Origin) :
    Next.Sound p l x s u op.action w o (execute p w.mode u w.memory {action := op.action,origin := o}) next := by
  cases op with
  | literal d v src =>
    rw [Operation.action,src.execute_eq]
    obtain ⟨t,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · next bound =>
      cases eq
      intro _
      refine ⟨_,h.write (v := literal t v) ?_ _ _,stable_reg _ _ _ _,?_⟩
      · unfold literal; split
        · exact trivial
        · exact bound
      · unfold literal; split
        · subst t
          cases v with
          | zero => rfl
          | succ v =>
            have one : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ bound))
            subst v; rfl
        · rfl
    · contradiction
  | copy d r take =>
    obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    obtain ⟨valid,live⟩ := h.live _ _ read
    refine ⟨_,h.write valid _ _,?_,by simp [execute,Operation.action,live]⟩
    intro j keep
    obtain ⟨dst,src⟩ := of_decide_eq_true keep
    cases take <;> simp [Stack.write,Frame.write,Ne.symm dst]
    exact fun eq => False.elim (src rfl eq.symm)
  | drop i =>
    cases ok
    refine fun _ => ⟨_,h.drop _,?_,rfl⟩
    intro j keep
    simp [release,show j ≠ i from of_decide_eq_true keep]
  | invert d r =>
    obtain ⟨b,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    have small : (b.eval x s).toNat < 2^1 := by cases b.eval x s <;> decide
    have src := operand_iff.mpr ⟨h.bit read,small⟩
    refine ⟨_,h.write (v := .bit b.invert) trivial _ _,stable_reg _ _ _ _,?_⟩
    simp only [Operation.action,execute,src,Item.datum,Cond.invert_eval]
    cases b.eval x s <;> rfl
  | cast d t v r =>
    obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨small,src⟩ := h.num read
    apply emit_sound h
    intro pass
    obtain ⟨valid,val⟩ := cast_pass (a := .input 0) (t := t) (u := v)
      (x := args (a.eval x s) 0) small pass
    refine ⟨valid,?_⟩
    rw [Word.eval,val]
    exact (Legacy.cast (u := v) small src p w.mode w.memory d).1
  | binary d t inf i j op =>
    simp only [applyScalar] at ok
    split at ok
    · contradiction
    · next allowedOp =>
      obtain ⟨a,ra,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b,rb,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨ha,src⟩ := h.num ra
      obtain ⟨hb,rhs⟩ := h.num rb
      apply emit_sound h
      intro pass
      exact Scalar.binary_step (a := .input 0) (b := b.rhs) (x := args (a.eval x s) (b.eval x s))
        (t := t) (op := op) ha (by rw [Word.rhs_eval]; exact hb) src
        (by rw [Word.rhs_eval]; exact rhs) (by simpa using allowedOp) pass p w.mode w.memory d o inf
  | jump => cases ok; rfl
  | branch c y n =>
    obtain ⟨b,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [Next.Sound,execute,Operation.action,h.bit read]
    cases b.eval x s <;> rfl
  | ret r =>
    have finishWord (a : Output) (src : word u r = some (a.eval x s)) :
        Next.Sound p l x s u (.ret r) w o
          (execute p w.mode u w.memory {action := .ret r,origin := o}) (.returned a) := by
      unfold word at src
      obtain ⟨v,live,eq⟩ := Option.bind_eq_some_iff.mp src
      cases v <;> cases eq
      simp only [Next.Sound,execute,h.top,live]
    rw [applyScalar] at ok
    split at ok
    · obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact finishWord (.bit a) (h.bit read)
    · obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact finishWord (.num a) (h.num read).2
  | trap => cases ok; rfl

theorem apply_sound {op : Op} (ok : applyOp l f op = some next) (h : Agrees l x s f u)
    (p : Code) (w : World) (o : Origin) :
    Next.Sound p l x s u op.action w o (execute p w.mode u w.memory {action := op.action,origin := o}) next := by
  cases op with
  | scalar a => exact scalar_sound (op := a) ok h p w o
  | fill d n r =>
    simp only [applyOp] at ok
    split at ok
    · next size =>
      obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      intro _
      obtain ⟨small,src⟩ := h.num read
      have cap : n < 2^64 := Nat.lt_of_le_of_lt size (by decide)
      refine ⟨_,h.write (v := .bytes n (.fill a)) ⟨cap,fun _ _ => small⟩ _ _,stable_reg _ _ _ _,?_⟩
      exact (fill_step (operand_iff.mpr ⟨src,small⟩) cap p w.mode w.memory d).1
    · contradiction
  | array d regs =>
    simp only [applyOp] at ok
    split at ok
    · next good =>
      cases ok
      intro _
      obtain ⟨ready,valid,small⟩ := h.flagArgs good.2.2
      have cap : regs.length < 2^64 := Nat.lt_of_le_of_lt good.2.1 (by decide)
      refine ⟨_,h.write (v := .flags regs.length) ⟨cap,?_⟩ _ _,stable_reg _ _ _ _,?_⟩
      · intro j inside; simpa only [Nat.zero_add] using small j inside
      · have law := (array_words ready valid d p w.mode w.memory).1
        rw [words_length] at law
        exact law
    · contradiction
  | load d slot r n elem b =>
    obtain ⟨data,arr,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨i,idx,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro pass
    obtain ⟨permit,inside⟩ := (indexGuard_iff (x := x) (s := s) i n b).mp pass
    obtain ⟨⟨size,small⟩,live⟩ := h.data arr
    obtain ⟨bound,index⟩ := h.num idx
    obtain ⟨valid,eq⟩ := elem.loaded_word (a := .load data i) (x := x) (s := s) (small _ inside)
    refine ⟨_,h.write valid _ _,stable_reg _ _ _ _,?_⟩
    rw [eq]
    have law := load_step (owned_view live size w.memory) (operand_iff.mpr ⟨index,bound⟩)
      (small _) d o b
    rw [accessResult,indexCase,ite_eq_left permit] at law
    exact law.trans (ite_eq_left inside)
  | store slot r src n b =>
    obtain ⟨data,arr,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨i,idx,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,value,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro pass
    obtain ⟨permit,inside⟩ := (indexGuard_iff (x := x) (s := s) i n b).mp pass
    obtain ⟨⟨size,small⟩,live⟩ := h.bytes arr
    obtain ⟨bound,index⟩ := h.num idx
    obtain ⟨byte,source⟩ := h.num value
    refine ⟨_,h.write (v := .bytes n (.put data i v)) ⟨size,?_⟩ _ _,?_,?_⟩
    · intro j range
      simp only [Bytes.eval,storeByte]
      split
      · exact byte
      · exact small j range
    · intro j keep
      simp [Stack.write,Frame.write,show j ≠ slot from of_decide_eq_true keep]
    · have law := (store_step live size (operand_iff.mpr ⟨index,bound⟩)
        (operand_iff.mpr ⟨source,byte⟩) w.memory o b).2
      rw [accessResult,indexCase,ite_eq_left permit,ite_eq_left inside] at law
      exact law

theorem step_sound (ok : step p l f = some (next,o)) (h : Agrees l x s f u) (w : World) :
    ∃ i, fetch p (point u) = some i ∧
      Next.Sound p l x s u i.action w o (execute p w.mode u w.memory i) next := by
  obtain ⟨i,hit,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    refine ⟨i,h.here.symm ▸ hit,?_⟩
    have law := apply_sound run h p w i.origin
    rw [same] at law
    exact law
  · contradiction

end Oath.BIR.Generic.Loops
