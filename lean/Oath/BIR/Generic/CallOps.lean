import Oath.BIR.Generic.CallFrame

/- Direct calls are available only after v33 linking has checked the two
   signatures. Keep the actual bindings and destination from that row.
   Scalar instructions use the same operations, casts, guards and machine
   arithmetic lemmas as a closed scalar certificate. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

inductive Op where
  | scalar (op : Operation)
  | tuple (dst i j : Nat)
  | field (dst slot : Nat) (high : Bool)
  | direct (dst width target : Nat) (args : List Binding) (bytes : List Nat)

def Op.project : Action → Option Op
  | .make d .tuple [i,j] => some (.tuple d i j)
  | .extract d (.slot i) [(.tuple,j)] => some (.field d i (j == 1))
  | .direct d w g args bytes => some (.direct d w g args bytes)
  | a => (Scalar.project a).map scalar

def Op.action : Op → Action
  | .scalar op => op.action
  | .tuple d i j => .make d .tuple [i,j]
  | .field d i high => .extract d (.slot i) [(.tuple,high.toNat)]
  | .direct d w g args bytes => .direct d w g args bytes

def num (s : Store) (t : Ty) (j : Loc) : Option Num := do
  let .scalar (.num u a) ← s.frame.get j | none
  if u = t then some a else none

def bit (s : Store) (i : Nat) : Option Pred := do
  let .scalar (.bit c) ← s.frame.get (.reg i) | none
  return c

theorem num_read {s : Store} (get : num s t j = some a) :
    s.frame.get j = some (.scalar (.num t a)) := by
  obtain ⟨v,h,eq⟩ := Option.bind_eq_some_iff.mp get
  cases v with
  | pair => contradiction
  | scalar r =>
    cases r with
    | bit => contradiction
    | num u b =>
      change (if u = t then some b else none) = some a at eq
      split at eq
      · cases eq; subst u; exact h
      · contradiction

theorem Valid.num (h : Valid x s) (get : num s t (.reg i) = some a) (tail : Tail) :
    a.eval x < 2^t.bits ∧ word (realize x tail s) i = some (a.eval x) :=
  ⟨h.frame _ _ (num_read get),by rw [word,read (num_read get)]; rfl⟩

theorem bit_read {s : Store} (get : bit s i = some c) (x tail) :
    word (realize x tail s) i = some (c.eval x).toNat := by
  obtain ⟨v,h,eq⟩ := Option.bind_eq_some_iff.mp get
  cases v with
  | pair => contradiction
  | scalar r =>
    cases r <;> cases eq
    rw [word,read h]; rfl

inductive Next where
  | advance (s : Store) (guard : Option Pred := none)
  | fork (c : Pred) (yes no : Nat)
  | ret (v : Item)
  | trap (kind : Nat)
  | direct (dst width target : Nat) (args : List Binding)

def applyScalar (s : Store) (regs : List Ty) : Operation → Option Next
  | .literal d v _ => do
    let t ← V31.nth regs d
    if v < 2^t.bits then
      return .advance (s.write (.reg d) (.scalar (if t = .bool then .bit (.lit (v == 1)) else .num t (.lit v))))
    else none
  | .copy d r take => do
    return .advance (s.write d (← s.frame.get r) (if take then some r else none))
  | .drop i => some (.advance (drop s i))
  | .invert d r => do return .advance (s.write (.reg d) (.scalar (.bit (← bit s r).invert)))
  | .cast d t u r => do
    let (v,g) := cast t u (← num s t (.reg r))
    return .advance (s.write (.reg d) (.scalar v)) g
  | .binary d t _ i j op => do
    if !allowed t op then none else
    let a ← num s t (.reg i)
    let b ← num s t (.reg j)
    guard (!((op matches .div | .rem) && (b matches .lit 0)))
    let (v,g) := binary t a b op
    return .advance (s.write (.reg d) (.scalar v)) g
  | .jump j => some (.advance (s.goto j))
  | .branch c y n => do return .fork (← bit s c) y n
  | .ret r => do return .ret (← s.frame.get (.reg r))
  | .trap k => some (.trap k)

def applyOp (s : Store) (regs : List Ty) : Op → Option Next
  | .scalar op => applyScalar s regs op
  | .tuple d i j => do
    let a ← num s .i64 (.reg i)
    let b ← num s .i64 (.reg j)
    return .advance (s.write (.reg d) (.pair a b))
  | .field d i high => do
    let .pair a b ← s.frame.get (.slot i) | none
    return .advance (s.write (.reg d) (.scalar (.num .i64 (if high then b else a))))
  | .direct d w g args _ => some (.direct d w g args)

abbrev Tables := List (Nat × Layout)

def step (p : Code) (ls : Tables) (s : Store) : Option (Next × Origin) := do
  let i ← fetch p (site s)
  let l ← ls.lookup s.id
  let op ← Op.project i.action
  if op.action = i.action then return (← applyOp s l.regs op,i.origin) else none

def Next.Sound (p : Code) (x : Inputs) (s : Store) (tail : Tail) (w : World) (o : Origin)
    (packet : Packets.Op (.run (realize x tail s))) : Next → Prop
  | .advance u g => passes x g → Valid x u ∧ active w u = active w s ∧
      packet = .tick (.run (realize x tail u)) (active w s).memory
  | .fork c y n =>
    packet = .tick (.run ((realize x tail s).goto (if c.eval x then y else n))) (active w s).memory
  | .ret v => v.Valid x ∧
    packet = match (realize x tail s).saved with
      | [] => Generic.finish (realize x tail s) (active w s).memory (.returned (v.datum x))
      | f::rest => .tick (.run (f.resume rest (v.datum x))) (active w s).memory.leave
  | .trap k => packet = Generic.finish (realize x tail s) (active w s).memory
      (terminalExit p w.mode (realize x tail s) k o)
  | .direct d _ g args => ∀ values, bindArgs (realize x tail s) args = some values →
      packet = .tick (.run (Generic.enter (realize x tail s) d g values)) (active w s).memory.enter

theorem scalar_sound {op : Operation} (ok : applyScalar s regs op = some next) (h : Valid x s)
    (p : Code) (tail : Tail) (w : World) (o : Origin) :
    Next.Sound p x s tail w o
      (execute p w.mode (realize x tail s) (active w s).memory {action := op.action,origin := o}) next := by
  cases op with
  | literal d v src =>
    rw [Operation.action,src.execute_eq]
    obtain ⟨t,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · next bound =>
      cases eq
      intro _
      refine ⟨h.write ?_ _ _,rfl,?_⟩
      · split
        · exact trivial
        · exact bound
      · rw [realize_write]
        split
        · next bit =>
          subst t
          cases v with
          | zero => rfl
          | succ v =>
            have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ bound))
            subst v; rfl
        · rfl
    · contradiction
  | copy d r take =>
    obtain ⟨v,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    exact ⟨h.write (h.frame _ _ get) _ _,rfl,by rw [realize_write]; simp only [execute,Operation.action,read get]⟩
  | drop i =>
    cases ok
    exact fun _ => ⟨h.drop _,rfl,by rw [realize_drop]; rfl⟩
  | invert d i =>
    obtain ⟨b,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    have small : (b.eval x).toNat < 2^1 := by cases b.eval x <;> decide
    have src := operand_iff.mpr ⟨bit_read get x tail,small⟩
    refine ⟨h.write (v := .scalar (.bit b.invert)) trivial _ _,rfl,?_⟩
    rw [realize_write]
    simp only [Operation.action,execute,src,Item.datum,Register.eval,Pred.invert_eval]
    cases b.eval x <;> rfl
  | cast d t u r =>
    obtain ⟨a,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro pass
    obtain ⟨ha,src⟩ := h.num get tail
    obtain ⟨small,value⟩ := cast_pass ha pass
    refine ⟨h.write (v := .scalar (cast t u a).1) small _ _,rfl,?_⟩
    simp only [Scalar.cast] at value
    rw [realize_write,Item.datum,value]
    exact (Legacy.cast (u := u) ha src p w.mode (active w s).memory d).1
  | binary d t inf i j op =>
    simp only [applyScalar] at ok
    split at ok
    · contradiction
    · next allowedOp =>
      obtain ⟨a,ra,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b,rb,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      intro pass
      obtain ⟨ha,src⟩ := h.num ra tail
      obtain ⟨hb,other⟩ := h.num rb tail
      obtain ⟨small,value⟩ := Scalar.binary_step ha hb src other (op := op) (by simpa using allowedOp)
        pass p w.mode (active w s).memory d o inf
      exact ⟨h.write (v := .scalar (binary t a b op).1) small _ _,rfl,by rw [realize_write]; exact value⟩
  | jump => cases ok; exact fun _ => ⟨⟨h.frame,h.saved⟩,rfl,rfl⟩
  | branch c y n =>
    obtain ⟨b,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [Next.Sound,execute,Operation.action,bit_read get]
    cases b.eval x <;> rfl
  | ret r =>
    obtain ⟨v,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨h.frame _ _ get,?_⟩
    simp only [execute,Operation.action,read get]
    cases (realize x tail s).saved <;> rfl
  | trap => cases ok; rfl

theorem apply_sound {op : Op} (ok : applyOp s regs op = some next) (h : Valid x s)
    (p : Code) (tail : Tail) (w : World) (o : Origin) :
    Next.Sound p x s tail w o
      (execute p w.mode (realize x tail s) (active w s).memory {action := op.action,origin := o}) next := by
  cases op with
  | scalar => exact scalar_sound ok h p tail w o
  | tuple d i j =>
    obtain ⟨a,ra,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,rb,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    intro _
    refine ⟨h.write (v := .pair a b) ⟨(h.num ra tail).1,(h.num rb tail).1⟩ _ _,rfl,?_⟩
    rw [realize_write]
    simp only [execute,Op.action,gather,List.mapM_cons,List.mapM_nil,read (num_read ra),read (num_read rb)]
    rfl
  | field d i high =>
    obtain ⟨v,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | scalar => contradiction
    | pair a b =>
      cases eq
      intro _
      obtain ⟨ha,hb⟩ := h.frame _ _ get
      refine ⟨h.write ?_ _ _,rfl,?_⟩
      · cases high
        · exact ha
        · exact hb
      · rw [realize_write]
        simp only [execute,Op.action,projectField,read get]
        cases high <;> rfl
  | direct =>
    cases ok
    intro vals bound
    simp only [Op.action,execute,bound]

theorem step_sound (ok : step p ls s = some (next,o)) (h : Valid x s) (tail : Tail) (w : World) :
    ∃ i, fetch p (point (realize x tail s)) = some i ∧
      Next.Sound p x s tail w o (execute p w.mode (realize x tail s) (active w s).memory i) next := by
  obtain ⟨i,hit,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    have law := apply_sound run h p tail w i.origin
    rw [same] at law
    exact ⟨i,hit,law⟩
  · contradiction

end Oath.BIR.Generic.Recursion
