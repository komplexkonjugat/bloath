import Oath.BIR.Generic.CallReference
import Oath.BIR.Generic.SafetyWire

/- A closed scalar path can represent an interval. Keep the input symbolic
   until a comparison is uniform on the interval, or specialize a singleton.
   Exhaustion, a split inside the interval or an unsupported action refuses.
   Each accepted step is a tick on the original linked code. -/
namespace OathKernel.BIR
open Oath.BIR Oath.BIR.Generic
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

abbrev Range := Reference.Interval
def Covers (d : Range) (x : Nat) := d.lo ≤ x ∧ x ≤ d.hi

inductive Symbol where
  | input
  | lit (n : Nat)
  deriving DecidableEq

def Symbol.eval (x : Nat) : Symbol → Nat
  | .input => x
  | .lit n => n

-- A symbolic comparison may only collapse when the whole represented
-- interval is on one side of the constant. Signed comparisons on singleton
-- intervals use plain, including the full two's complement representation.
def compare (d : Range) (t : Integer) (tag : Nat) (a b : Symbol) : Option Nat :=
  match a,b with
  | .lit l,.lit r => Generic.plain t tag l r
  | .input,.lit r =>
    if t.signed = false ∧ d.hi < t.modulus ∧ r < t.modulus then
      if tag = 23 then
        if d.hi < r then some 1 else if r ≤ d.lo then some 0 else none
      else if tag = 26 then
        if d.hi < r then some 0 else if r ≤ d.lo then some 1 else none
      else none
    else none
  | _,_ => none

variable {d : Range} {x : Nat}

theorem compare_sound (inRange : Covers d x) (ok : compare d t tag a b = some v) :
    Generic.plain t tag (a.eval x) (b.eval x) = some v := by
  cases a <;> cases b
  · contradiction
  · rename_i r
    simp only [compare] at ok
    split at ok
    next bounds =>
      have small := Nat.lt_of_le_of_lt inRange.2 bounds.2.1
      have lt : d.hi < r → (x : Int) < (r : Int) :=
        fun h => Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt inRange.2 h)
      have ge : r ≤ d.lo → (r : Int) ≤ (x : Int) :=
        fun h => Int.ofNat_le.mpr (Nat.le_trans h inRange.1)
      split at ok
      · subst tag
        split at ok
        next h =>
          cases ok
          simp [Generic.plain,guard,Symbol.eval,small,bounds.2.2,Integer.value,bounds.1,lt h]
        split at ok
        next h =>
          cases ok
          simp [Generic.plain,guard,Symbol.eval,small,bounds.2.2,Integer.value,bounds.1,Int.not_lt.mpr (ge h)]
        contradiction
      split at ok
      · subst tag
        split at ok
        next h =>
          cases ok
          simp [Generic.plain,guard,Symbol.eval,small,bounds.2.2,Integer.value,bounds.1,Int.not_le.mpr (lt h)]
        split at ok
        next h =>
          cases ok
          simp [Generic.plain,guard,Symbol.eval,small,bounds.2.2,Integer.value,bounds.1,ge h]
        contradiction
      contradiction
    contradiction
  · contradiction
  · exact ok

abbrev Store := Frame Symbol

def realize (entry x : Nat) (s : Store) : Generic.State :=
  ⟨entry,⟨s.block,s.pc,fun j => (s.get j).map fun v => .word (v.eval x)⟩,[]⟩

theorem realize_write (entry x s dst v k) :
    realize entry x (s.write dst v k) =
      (realize entry x s).write dst (.word (v.eval x)) k := by
  unfold realize Stack.write Frame.write
  congr 2
  funext j
  by_cases a : j = dst <;> by_cases b : some j = k <;> simp [a,b]

theorem read_word (h : s.get (.reg r) = some v) :
    word (realize entry x s) r = some (v.eval x) := by
  simp [word,realize,h]

-- Retain all of the original action, including operand order and bounds
-- annotations. The action equality is checked on every fetched instruction.
inductive Op where
  | lit (dst value : Nat)
  | baked (dst : Nat) (init : Initializer)
  | copy (dst src : Loc) (take : Bool)
  | binary (dst : Nat) (ty : Integer) (tag left right : Nat)
  | arithmetic (dst : Nat) (ty : Integer) (op : Arithmetic) (left right : Nat) (b : Bounds)
  | jump (target : Nat)
  | branch (test yes no : Nat)
  | ret (reg : Nat)

def Op.action : Op → Action
  | .lit r n => .literal r n
  | .baked r init => .baked r init
  | .copy dst src take => .copy dst src take
  | .binary r t tag a b => .binary r t tag a b
  | .arithmetic r t op a b k => .guard (.arithmetic r t op a b) k
  | .jump j => .jump j
  | .branch c y n => .branch c y n
  | .ret r => .ret r

def project : Action → Option Op
  | .literal r n => some (.lit r n)
  | .baked r init => some (.baked r init)
  | .copy dst src take => some (.copy dst src take)
  | .binary r t tag a b => some (.binary r t tag a b)
  | .guard (.arithmetic r t op a b) k => some (.arithmetic r t op a b k)
  | .jump j => some (.jump j)
  | .branch c y n => some (.branch c y n)
  | .ret r => some (.ret r)
  | _ => none

inductive Next where
  | step (store : Store)
  | returned (v : Symbol)

def constant (s : Store) (r : Nat) : Option Nat := do
  let .lit n ← s.get (.reg r) | none
  return n

theorem constant_read {s : Store} (h : constant s r = some n) :
    word (realize entry x s) r = some n := by
  obtain ⟨v,read,h⟩ := Option.bind_eq_some_iff.mp h
  cases v with
  | input => contradiction
  | lit a => cases h; exact read_word read

def Op.apply (d : Range) (s : Store) : Op → Option Next
  | .lit r n => some (.step (s.write (.reg r) (.lit n)))
  | .baked r init => do
    let .word n ← init.eval | none
    return .step (s.write (.reg r) (.lit n))
  | .copy dst src take => do
    return .step (s.write dst (← s.get src) (if take then some src else none))
  | .binary r t tag a b => do
    let v ← compare d t tag (← s.get (.reg a)) (← s.get (.reg b))
    return .step (s.write (.reg r) (.lit v))
  | .arithmetic r t op a b k => do
    let l ← constant s a
    let u ← constant s b
    if l < t.modulus ∧ u < t.modulus ∧ (k = .checked ∨ k = .proved) then
      match calculate t op l u with
      | .ok n => return .step (s.write (.reg r) (.lit n))
      | .error _ => none
    else none
  | .jump j => some (.step (s.goto j))
  | .branch c y n => do
    match ← constant s c with
    | 1 => return .step (s.goto y)
    | 0 => return .step (s.goto n)
    | _ => none
  | .ret r => do return .returned (← s.get (.reg r))

def Next.Sound (p : Code) (entry x : Nat) (s : Store) (w : World) (i : Instruction) :
    Next → Prop
  | .step u => execute p w.mode (realize entry x s) w.memory i =
      .tick (.run (realize entry x u)) w.memory
  | .returned v => execute p w.mode (realize entry x s) w.memory i =
      finish (realize entry x s) w.memory (.returned (.word (v.eval x)))

theorem Op.sound {op : Op} {i : Instruction} (inRange : Covers d x)
    (same : i.action = op.action) (ok : op.apply d s = some next) (p : Code) (entry : Nat) (w : World) :
    next.Sound p entry x s w i := by
  cases op with
  | lit =>
    cases ok
    simp only [Next.Sound,execute,same,action,realize_write]; rfl
  | baked r init =>
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    cases ok
    simp only [Next.Sound,execute,same,action,read,realize_write]; rfl
  | copy dst src take =>
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [Next.Sound,execute,same,action,realize_write]
    have val : (realize entry x s).frame.get src = some (.word (v.eval x)) := by
      simp [realize,read]
    rw [val]
  | binary r t tag a b =>
    obtain ⟨l,left,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,right,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,val,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [Next.Sound,execute,same,action,realize_write]
    simp [read_word left,read_word right,compare_sound inRange val,write]
    rfl
  | arithmetic r t op a b k =>
    obtain ⟨l,left,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,right,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next good =>
      cases val : calculate t op l u with
      | error => rw [val] at ok; contradiction
      | ok v =>
        rw [val] at ok
        cases ok
        obtain ⟨_,_,replace,step⟩ := arithmetic_success (s := realize entry x s)
          (constant_read left) (constant_read right) good.1 good.2.1 val w.memory r i.origin
        simp only [Next.Sound,execute,same,action,realize_write]
        rcases good.2.2 with rfl|rfl
        · exact step
        exact replace.trans step
    contradiction
  | jump => cases ok; simp only [Next.Sound,execute,same,action]; rfl
  | branch c y n =>
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    match v with
    | 0 | 1 =>
      cases ok
      simp only [Next.Sound,execute,same,action,constant_read read]
      rfl
    | _+2 => contradiction
  | ret r =>
    obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [Next.Sound,execute,same,action,realize,read]

def walk (p : Code) (entry : Nat) (d : Range) : Nat → Store → Option Symbol
  | 0,_ => none
  | n+1,s => do
    let i ← fetch p ⟨entry,s.block,s.pc⟩
    let op ← project i.action
    if i.action = op.action then
      match ← op.apply d s with
      | .step u => walk p entry d n u
      | .returned v => return v
    else none

theorem walk_sound (inRange : Covers d x) (ok : walk p entry d n s = some v) (w : World) :
    Execution p (.run (realize entry x s),w) (.returned (.word (v.eval x))) := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    obtain ⟨i,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨op,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next same =>
      obtain ⟨next,step,ok⟩ := Option.bind_eq_some_iff.mp ok
      have law := Op.sound inRange same step p entry w
      cases next with
      | step u => exact .prepend hit w law (ih ok)
      | returned a => cases ok; exact .prepend hit w law .done
    contradiction

def first (slot : Nat) (d : Range) : Store :=
  let seed := if d.lo = d.hi then Symbol.lit d.lo else .input
  ⟨0,0,fun | .slot j => if slot = j then some seed else none | _ => none⟩

def start (l : Scalar.Layout) (x : Nat) (mode : Mode) := Scalar.start l (Scalar.Bounded.inputs x) mode

theorem first_exact {l : Scalar.Layout} (params : l.params = [(slot,t)]) (mem : Covers d x) :
    start l x mode = (.run (realize l.entry x (first slot d)),⟨.empty,[],mode⟩) := by
  unfold start Scalar.start Scalar.state realize
  congr 4
  funext j
  cases j with
  | reg => rfl
  | slot i =>
    by_cases h : d.lo = d.hi
    · have eq := Nat.le_antisymm mem.2 (Nat.le_trans (Nat.le_of_eq h.symm) mem.1)
      by_cases pos : slot = i <;>
        simp [Scalar.initial,Scalar.slots,params,first,pos,h,Scalar.Register.eval,
          Scalar.Num.eval,Scalar.Bounded.inputs,Symbol.eval,eq]
    by_cases pos : slot = i <;>
      simp [Scalar.initial,Scalar.slots,params,first,pos,h,Scalar.Register.eval,
        Scalar.Num.eval,Scalar.Bounded.inputs,Symbol.eval]

-- A successful return rules out any failed reachable guard. This quantifies
-- over visits, including the compiler's Proved annotations, independently
-- of the symbolic arithmetic used to obtain the run.
theorem return_guards {p : Safety.FrameCode}
    (run : Execution p.code entry (.returned v)) (sites : List Site) :
    Safety.Guards p sites entry := by
  intro k _ s w atSite i c b hit act
  obtain ⟨visit,rfl⟩ := atSite
  obtain ⟨ctl,mem,tick⟩ := run.closed visit
  have step : checked s w.memory i.origin c b = .tick ctl mem := by
    change (match fetch p.code (point s) with
      | some ins => execute p.code w.mode s w.memory ins
      | none => finish s w.memory .unsupported) = _ at tick
    rw [hit] at tick
    simpa only [execute,act] using tick
  have normal : ∀ fault, checked s w.memory i.origin c b = finish s w.memory fault →
      fault = .returned v := by
    intro fault eq
    exact run.first_fault visit hit (by simp only [execute,act,eq])
  have resolve : checked.resolve s w.memory i.origin c b = .tick ctl mem := by
    have actual := step
    cases b with
    | checked | proved => exact step
    | indexMax n =>
      simp only [checked] at step
      split at step
      · cases step
        have err := normal .unsupported actual
        contradiction
      split at step
      · cases step
        have err := normal (.proofGap i.origin) actual
        contradiction
      exact step
  unfold checked.resolve at resolve
  cases eval : c.eval s w.memory with
  | none =>
    rw [eval] at resolve
    cases c <;> first | contradiction | (cases resolve; have bad := normal .unsupported step; contradiction)
  | some a =>
    cases a with
    | ok u => exact ⟨u,eval⟩
    | error t =>
      rw [eval] at resolve
      cases resolve
      have bad := normal _ step
      split at bad <;> contradiction

end OathKernel.BIR
