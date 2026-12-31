import Oath.X64.LLVM.Paths
import Oath.X64.LLVM.Integer

namespace Oath.X64.LLVM.Source
open Oath.BIR (Loc Mode)
open Oath.BIR.Generic
set_option backward.match.sparseCases false

structure Cursor where
  frame : Store
  serial : Nat := 0

def Cursor.next (s : Cursor) (v : Store) : Node Cursor := .run {s with frame := v}

def row (c : Cursor) : Action → Option (Move Cursor)
  | .literal d v => some (.go (c.next (c.frame.write (.reg d) (.lit v))))
  | .copy d r take => do
    let v ← c.frame.get r
    return .go (c.next (c.frame.write d v (if take then some r else none)))
  | .binary d t k x y => do
    let v ← bin t k (← read c.frame t.bits x) (← read c.frame t.bits y)
    return .go (c.next (c.frame.write (.reg d) v))
  | .guard (.arithmetic d t k x y) b => do
    let z ← arith t k (← read c.frame t.bits x) (← read c.frame t.bits y)
    guard (b = .checked ∨ (b = .proved ∧ z.bad = .lit 0))
    return .branch z.bad (.stop (.fault 0)) (c.next (c.frame.write (.reg d) z.result))
  | .fp d op => do
    let x ← float c.frame c.serial op
    return .go (.run ⟨c.frame.write d x op.kill,c.serial+op.arithmetic.isSome.toNat⟩)
  | .jump j => some (.go (c.next (c.frame.goto j)))
  | .branch r y n => do
    let test ← read c.frame 1 r
    return .branch test (c.next (c.frame.goto y)) (c.next (c.frame.goto n))
  | .ret r => do return .go (.stop (.value (← c.frame.get (.reg r))))
  | .trap k => if k < 15 then some (.go (.stop (.fault k))) else none
  | _ => none

def issue (p : Code) (id : Nat) (c : Cursor) := do
  row c (← fetch p ⟨id,c.frame.block,c.frame.pc⟩).action

def sees (mode : Mode) : Config → Outcome → Prop
  | (.stop _ (.returned (.word v)),_),.normal x => v = x
  | (.stop _ (.trap k ..),_),.trap t => k = t ∧ (mode = .frozen ∨ k ≠ 4)
  | (.stop _ .denied,_),.trap t => t = 4 ∧ mode = .contract
  | _,_ => False

def start (id : Nat) (ρ : Inputs) (s : Store) (mode : Mode) : Config :=
  (.run (state id ρ s),{memory := .empty,mode})

def denotes (id : Nat) (ρ : Inputs) (mode : Mode) : Node Cursor → Config → Prop
  | .run c,x => x = start id ρ c.frame mode
  | .stop a,x => sees mode x (a.eval ρ)

theorem written (s : Store) (id ρ d v k) :
    state id ρ (s.write d v k) = (state id ρ s).write d (.word (v.eval ρ)) k := by
  unfold state BIR.Stack.write BIR.Frame.write
  congr 2
  funext j
  by_cases dest : j = d <;> by_cases kill : some j = k <;> simp [dest,kill]

variable {p : Code} {i : Instruction} {c : Cursor} {id : Nat} {ρ : Inputs} {mode : Mode}

theorem tick (hit : fetch p (point (state id ρ c.frame)) = some i)
    (step : execute p mode (state id ρ c.frame) .empty i = .tick next mem) :
    Wide p (start id ρ c.frame mode) (next,⟨mem,[],mode⟩) := by
  apply Wide.canonical
  have eq : dispatch p (.run (state id ρ c.frame),⟨.empty,[],mode⟩) =
      Packets.Op.tick (s := state id ρ c.frame) next mem := by
    rw [dispatch,hit]
    exact step
  unfold BIR.Generic.Step start
  rw [eq]
  exact ⟨(),rfl⟩

def Advances (p : Code) (id : Nat) (ρ : Inputs) (mode : Mode) (c : Cursor) (n : Node Cursor) :=
  ∃ x, Wide p (start id ρ c.frame mode) x ∧ denotes id ρ mode n x

theorem advance (hit : fetch p (point (state id ρ c.frame)) = some i)
    (step : execute p mode (state id ρ c.frame) .empty i = .tick (.run (state id ρ dst)) .empty) :
    Advances p id ρ mode c (c.next dst) := ⟨_,tick hit step,rfl⟩

theorem guard_step (hit : fetch p (point (state id ρ c.frame)) = some i)
    (act : i.action = .guard (.arithmetic d t k x y) b)
    (first : read c.frame t.bits x = some u) (second : read c.frame t.bits y = some v)
    (checkedOp : arith t k u v = some z)
    (admitGuard : b = .checked ∨ (b = .proved ∧ z.bad = .lit 0)) :
    Advances p id ρ mode c
      ((Move.branch z.bad (.stop (.fault 0)) (c.next (c.frame.write (.reg d) z.result))).pick ρ) := by
  obtain ⟨a,ha,_⟩ := small first id ρ
  obtain ⟨e,he,_⟩ := small second id ρ
  have result := arith_ok checkedOp ha he
  have eq : execute p mode (state id ρ c.frame) .empty i =
      if z.bad.eval ρ = 1 then finish (state id ρ c.frame) .empty (.trap 0 i.origin)
      else .tick (.run (state id ρ (c.frame.write (.reg d) z.result))) .empty := by
    have raw : u.eval ρ < t.modulus ∧ v.eval ρ < t.modulus := ⟨ha,he⟩
    rw [execute,act,written]
    rcases admitGuard with rfl | ⟨rfl,zero⟩
    · simp only [checked,checked.resolve,Check.eval,a,e,guard,ite_eq_left raw,bind,Option.bind,
        pure,result]
      by_cases fail : z.bad.eval ρ = 1 <;> simp only [fail,↓reduceIte] <;> rfl
    · rw [zero] at result ⊢
      simp only [checked,checked.resolve,Check.eval,a,e,guard,ite_eq_left raw,bind,Option.bind,
        pure,result,Expr.eval,Nat.zero_ne_one,ite_false]
      rfl
  rw [branch_pick]
  split
  · next bad =>
    rw [ite_eq_left bad] at eq
    exact ⟨_,tick hit eq,show (0:Nat) = 0 ∧ (mode = .frozen ∨ (0:Nat) ≠ 4) from
      ⟨rfl,.inr (by decide)⟩⟩
  · next good => exact advance hit (by rw [eq,ite_eq_right good])

theorem row_ok (hit : fetch p (point (state id ρ c.frame)) = some i)
    (ok : row c i.action = some move) (mode : Mode) :
    Advances p id ρ mode c (move.pick ρ) := by
  unfold row at ok
  split at ok
  · next d v h =>
    cases ok
    apply advance hit
    rw [written,execute,h]; rfl
  · next d r take h =>
    obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    apply advance hit
    have read : (state id ρ c.frame).frame.get r = some (.word (v.eval ρ)) := by simp [state,hv]
    rw [written,execute,h]; simp only [read]
  · next d t k x y h =>
    obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,second,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,op,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨a,ha,_⟩ := small first id ρ
    obtain ⟨b,hb,_⟩ := small second id ρ
    apply advance hit
    rw [written,execute,h]; simp only [a,b,bind,Option.bind,bin_ok op ha hb]; rfl
  · next d t k x y b h =>
    obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,second,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,op,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp only [guard] at ok
    split at ok
    · next valid => cases ok; exact guard_step hit h first second op valid
    · contradiction
  · next d op h =>
    obtain ⟨v,choice,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,eval,allow⟩ := float_ok choice id ρ
    refine ⟨_,Wide.scalar hit h eval allow,?_⟩
    change _ = start id ρ (c.frame.write d v op.kill) mode
    rw [start,written]
  · next j h => cases ok; apply advance hit; rw [execute,h]; rfl
  · next r y n h =>
    obtain ⟨v,rval,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨value,smallV,_⟩ := small rval id ρ
    rw [branch_pick]
    split
    · next yes =>
      apply advance hit
      rw [execute,h]; simp only [value,ite_eq_left yes]; rfl
    · next no =>
      have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ (show v.eval ρ < 2 from smallV)) no))
      apply advance hit
      rw [execute,h]; simp only [value,ite_eq_right no,ite_eq_left zero]; rfl
  · next r h =>
    obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have ret : execute p mode (state id ρ c.frame) .empty i =
        finish (state id ρ c.frame) .empty (.returned (.word (v.eval ρ))) := by
      rw [execute,h]; simp only [state,hv,Option.map_some]
    exact ⟨_,tick hit ret,rfl⟩
  · next k h =>
    split at ok <;> try contradiction
    cases ok
    have stop : execute p mode (state id ρ c.frame) .empty i =
        finish (state id ρ c.frame) .empty (terminalExit p mode (state id ρ c.frame) k i.origin) := by
      rw [execute,h]
    refine ⟨_,tick hit stop,?_⟩
    by_cases tag : k = 4
    · subst k; cases mode <;> exact ⟨rfl,by first | rfl | exact .inl rfl⟩
    · rw [terminalExit,ite_eq_right tag]; exact ⟨rfl,.inr tag⟩
  · contradiction

theorem runs (ok : explore (issue p id) k s = some t)
    (initial : denotes id ρ mode s i₀) :
    ∃ n j, Ground.Path (Wide p) i₀ n j ∧ sees mode j (t.eval ρ) := by
  induction k generalizing s i₀ t with
  | zero =>
    cases s with
    | stop => cases ok; exact ⟨_,_,.nil,initial⟩
    | run => contradiction
  | succ k ih =>
    cases s with
    | stop => cases ok; exact ⟨_,_,.nil,initial⟩
    | run c =>
      obtain ⟨move,u,h,tail,eq⟩ := explored ok ρ
      obtain ⟨ins,hit,row⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,edge,rel⟩ := row_ok (c := c) (ρ := ρ) (i := ins) hit row mode
      obtain ⟨_,_,path,out⟩ := ih tail rel
      rw [← eq,show i₀ = start id ρ c.frame mode from initial]
      exact ⟨_,_,Ground.join (.more .nil edge) path,out⟩

end Oath.X64.LLVM.Source
