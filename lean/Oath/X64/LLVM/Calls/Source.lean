import Oath.X64.LLVM.Calls.Numbers

/- Reconstruct the entire linked call stack. Only scalar by-value bindings
   are admitted. The snapshots are additional checks at ABI boundaries:
   execution always uses the caller's BIR values, never those snapshots. -/
namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic
open Oath.Ground (Path)
open Oath.X64.LLVM.Target (File)
set_option backward.match.sparseCases false

abbrev Slots := BIR.Loc → Option Data

def bindSlots (s : Stack) : List BIR.Generic.Binding → Option Slots
  | [] => some fun _ => none
  | a::as => do
    let .leaf (.word w) := a.type | none
    guard (a.path = [])
    let x ← load s w a.src
    let rest ← bindSlots s as
    guard (rest (.slot a.slot)).isNone
    return fun i => if i = .slot a.slot then some (.bits x) else rest i

theorem bound (ok : bindSlots s as = some xs) (ρ : Inputs) :
    bindArgs (state ρ s) as = some (fun i => (xs i).map (Data.eval ρ)) := by
  induction as generalizing xs with
  | nil => cases ok; rfl
  | cons a as ih =>
    unfold bindSlots at ok
    split at ok <;> try contradiction
    rename_i w ty
    obtain ⟨_,empty,t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,hx,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨rest,hr,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,free,eq⟩ := Option.bind_eq_some_iff.mp t
    cases eq
    simp only [guard] at empty free
    split at empty <;> try contradiction
    split at free <;> try contradiction
    rename_i path unused
    obtain ⟨hit,lt⟩ := loaded hx ρ
    have accept : a.type.accepts (.word (x.eval ρ)) = true := by rw [ty]; exact decide_eq_true lt
    simp only [bindArgs,projectField,path,hit,Datum.readPath,accept,
      guard,ih hr,Option.isNone_iff_eq_none.mp unused,Option.map_none,
      Option.isNone_none,ite_true,bind,pure,Option.bind]
    congr 1
    funext j
    split <;> rfl

inductive Boundary
  | enter (file : File)
  | leave (file : File)

def abiAt (m : V31.Module) (id : Nat) : Option ABI := do
  let g ← m.frames.find? (·.fn.id == id)
  let sig ← Structural.Numeric.signature m g.fn
  return ⟨sig.params,← result m g.fn sig,sig.result.isSome⟩

def incoming (g : ABI) (f : File) (xs : Slots) : Bool :=
  g.inputs.all fun p =>
    let src := match p.channel with
      | .integer i => f.gp i.val
      | .vector _ i => f.xmm i.val
      | .stack _ => .unknown
    match xs (.slot p.slot),src.narrow p.width with
    | some (.bits x),some (.word y) => decide (x = y)
    | _,_ => false

def outgoing (g : ABI) (f : File) (x : Expr) :=
  decide ((if g.vector then f.xmm 0 else f.gp 0).narrow g.width = some (.word x))

structure Cursor where
  stack : Stack
  calls : List Boundary

def Cursor.next (c : Cursor) (s : Stack) : Node Cursor := .run {c with stack := s}

def edge (l : Log) (x : Expr) : Option Bool := do
  match x with
  | .bin (.lt false) w a (.lit (n+1)) =>
    Loops.select l.facts (.bin (.le false) w a (.lit n))
  | _ => Loops.select l.facts x

theorem edge_ok {l : Log} (env : l.Valid ρ) (hit : edge l x = some b) :
    decide (x.eval ρ = 1) = b := by
  unfold edge at hit
  split at hit
  · have le := Loops.selected hit env.1
    simp only [Expr.eval,Op.run,Integer.value,Bool.false_and,Bool.false_eq_true,ite_false,
      Int.ofNat_lt,Int.ofNat_le,Bool.toNat_eq_one,Nat.lt_succ_iff] at le ⊢
    exact le
  · exact Loops.selected hit env.1

def row (m : V31.Module) (l : Log) (c : Cursor) (action : Action) : Option (Node Cursor) := do
  let s := c.stack
  match action with
  | .literal d v => return c.next (s.write (.reg d) (.bits (.lit v)))
  | .copy d r take => return c.next (s.write d (← s.frame.get r) (if take then some r else none))
  | .array d (some w) rs => return c.next (s.write (.reg d) (.array w (← collect s w rs)))
  | .binary d t k x y =>
    let v ← Source.bin t k (← load s t.bits (.reg x)) (← load s t.bits (.reg y))
    return c.next (s.write (.reg d) (.bits v))
  | .guard (.arithmetic d t k x y) b =>
    let v ← Source.arith t k (← load s t.bits (.reg x)) (← load s t.bits (.reg y))
    guard ((b = .checked ∨ b = .proved) ∧ v.bad = .lit 0)
    return c.next (s.write (.reg d) (.bits v.result))
  | .fp d op => return c.next (s.write d (.bits (← scalar s l op)) op.kill)
  | .simd d t op _ =>
    guard (t.valid op)
    return c.next (s.write d (← evalVec s l t op) op.kill)
  | .jump j => return c.next (s.goto j)
  | .branch r y n =>
    let test ← load s 1 (.reg r)
    return c.next (s.goto (if ← edge l test then y else n))
  | .direct d w g args _ =>
    let .enter f::fs := c.calls | none
    let xs ← bindSlots s args
    let a ← abiAt m g
    guard (w == a.width && args.length == a.inputs.length && incoming a f xs)
    return .run ⟨⟨g,⟨0,0,xs⟩,⟨s.id,s.frame,d⟩::s.saved⟩,fs⟩
  | .ret r =>
    let .bits x ← s.frame.get (.reg r) | none
    match s.saved with
    | [] =>
      guard c.calls.isEmpty
      return .stop (.value x)
    | caller::rest =>
      let .leave f::fs := c.calls | none
      guard (outgoing (← abiAt m s.id) f x)
      return .run ⟨caller.resume rest (.bits x),fs⟩
  | .trap k => guard (k < 15); return .stop (.fault k)
  | _ => none

def site (s : Stack) : Site := ⟨s.id,s.frame.block,s.frame.pc⟩
def issue (m : V31.Module) (l : Log) (c : Cursor) := do
  row m l c (← fetch m.image.code (site c.stack)).action

-- A failed nested requirement keeps the physical stopping state but
-- reports the suspended caller and the origin of its call instruction.
def Sees (p : Code) (mode : BIR.Mode) (j : Config) : Outcome → Prop
  | .normal x => ∃ s w, j = (.stop s (.returned (.word x)),w)
  | .trap k => ∃ s o w, j = (.stop s (terminalExit p mode s k o),w)

theorem caller_blame {s : BIR.Generic.State} (stack : s.saved = c::cs)
    (seen : Sees p mode (.stop s reason,w) (.trap 4)) :
    reason = .trap 4 ((fetch p ⟨c.id,c.frame.block,c.frame.pc⟩).bind Instruction.origin)
      (some c.id) := by
  obtain ⟨_,o,_,eq⟩ := seen
  cases eq
  simp only [terminalExit,blame,stack,ite_true]
  rfl

def live (s : Stack) (ρ : Inputs) (mode : BIR.Mode) (mem : Memory) : Config :=
  (.run (state ρ s),⟨mem,[],mode⟩)

def Denotes (p : Code) (ρ : Inputs) (mode : BIR.Mode) (i : Config) : Node Cursor → Prop
  | .run c => ∃ mem, i = live c.stack ρ mode mem
  | .stop a => Sees p mode i (a.eval ρ)

variable {p : Code} {i : Instruction} {s : Stack} {c : Cursor} {ρ : Inputs} {mode : BIR.Mode}
  {mem : Memory} {l : Log} {m : V31.Module}

theorem tick (hit : fetch p (site s) = some i)
    (step : execute p mode (state ρ s) mem i = .tick next u) :
    Wide p (live s ρ mode mem) (next,⟨u,[],mode⟩) := by
  apply Wide.canonical
  change fetch p (point (state ρ s)) = some i at hit
  have eq : dispatch p (live s ρ mode mem) = Packets.Op.tick (s := state ρ s) next u := by
    unfold live
    rw [dispatch,hit]
    exact step
  unfold BIR.Generic.Step
  rw [eq]
  exact ⟨(),rfl⟩

def Advances (p : Code) (ρ : Inputs) (mode : BIR.Mode) (mem : Memory) (s : Stack) (u : Node Cursor) :=
  ∃ j, Wide p (live s ρ mode mem) j ∧ Denotes p ρ mode j u

theorem go {d : Cursor} (hit : fetch p (site s) = some i)
    (step : execute p mode (state ρ s) mem i = .tick (.run (state ρ d.stack)) u) :
    Advances p ρ mode mem s (.run d) := ⟨_,tick hit step,u,rfl⟩

theorem row_ok (env : l.Valid ρ) (hit : fetch m.image.code (site c.stack) = some i)
    (ok : row m l c i.action = some u) (mode : BIR.Mode) (mem : Memory) :
    Advances m.image.code ρ mode mem c.stack u := by
  unfold row at ok
  dsimp only at ok
  split at ok <;> try contradiction
  · next d v h =>
    cases ok
    apply go (u := mem) hit
    rw [execute,h,written]; rfl
  · next d r take h =>
    obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    apply go (u := mem) hit
    have read : (state ρ c.stack).frame.get r = some (v.eval ρ) := by simp [state,frame,hv]
    rw [execute,h,written]
    simp only [read]
  · next d w rs h =>
    obtain ⟨xs,he,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    apply go (u := mem) hit
    rw [execute,h,written]
    simp only [collected he ρ]
  · next d t k x y h =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,op,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨va,sa,_⟩ := number ha ρ
    obtain ⟨vb,sb,_⟩ := number hb ρ
    apply go (u := mem) hit
    rw [execute,h,written]
    simp only [va,vb,bind,Option.bind,Source.bin_ok op sa sb]; rfl
  · next d t k x y bound h =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,op,rest⟩ := Option.bind_eq_some_iff.mp rest
    simp only [guard] at rest
    split at rest <;> try contradiction
    rename_i good
    cases rest
    obtain ⟨va,sa,_⟩ := number ha ρ
    obtain ⟨vb,sb,_⟩ := number hb ρ
    have result := Source.arith_ok op sa sb
    have fit : a.eval ρ < t.modulus ∧ b.eval ρ < t.modulus := ⟨sa,sb⟩
    rw [good.2] at result
    apply go (u := mem) hit
    rw [execute,h,written]
    rcases good.1 with rfl|rfl <;>
      simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,Check.eval,va,vb,guard,ite_eq_left fit,bind,
        Option.bind,pure,result,Expr.eval,Nat.zero_ne_one,ite_false] <;> rfl
  · next d op h =>
    obtain ⟨z,he,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,read,choice⟩ := scalar_ok env he
    refine ⟨_,Wide.scalar (s := state ρ c.stack) hit h read choice,mem,?_⟩
    rw [live,written]; rfl
  · next d t op bytes h =>
    simp only [guard] at ok
    split at ok <;> try contradiction
    rename_i valid
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨z,he,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,read,choice⟩ := vector_step env valid he
    refine ⟨_,Wide.lanes (s := state ρ c.stack) hit h read choice,mem,?_⟩
    rw [live,written]
  · next j h => cases ok; apply go (u := mem) hit; rw [execute,h]; rfl
  · next r y n h =>
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,test,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨value,smallV,_⟩ := number hx ρ
    have same := edge_ok env test
    apply go (u := mem) hit
    rw [execute,h]
    simp only [value]
    cases b
    · have ne := of_decide_eq_false same
      have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ (show x.eval ρ < 2 from smallV)) ne))
      simp only [ite_eq_right ne,ite_eq_left zero]; rfl
    · simp only [ite_eq_left (of_decide_eq_true same)]; rfl
  · next d w g args bytes h =>
    split at ok <;> try contradiction
    obtain ⟨xs,he,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    apply go (u := mem.enter) hit
    rw [execute,h]; simp only [bound he ρ]; rfl
  · next r h =>
    obtain ⟨v,he,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> try contradiction
    rename_i x
    have read : (state ρ c.stack).frame.get (.reg r) = some (.word (x.eval ρ)) := by
      simp [state,frame,he,Data.eval]
    dsimp only at rest
    split at rest <;> try contradiction
    · next empty =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have done : execute m.image.code mode (state ρ c.stack) mem i =
          finish (state ρ c.stack) mem (.returned (.word (x.eval ρ))) := by
        rw [execute,h]; simp only [read]
        simp only [state,empty,List.map_nil]
      exact ⟨_,tick hit done,_,_,rfl⟩
    · next a as saved =>
      split at rest <;> try contradiction
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      apply go (u := mem.leave) hit
      rw [execute,h]; simp only [read]
      have stack : (state ρ c.stack).saved = suspended ρ a :: as.map (suspended ρ) := by
        simp [state,saved]
      rw [stack]
      exact congrArg (fun z => Packets.Op.tick (s := state ρ c.stack) (.run z) mem.leave)
        (written (⟨a.id,a.frame,as⟩ : Stack) ρ (.reg a.dst) (.bits x) none).symm
  · next k h =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have done : execute m.image.code mode (state ρ c.stack) mem i =
        finish (state ρ c.stack) mem (terminalExit m.image.code mode (state ρ c.stack) k i.origin) := by
      rw [execute,h]
    exact ⟨_,tick hit done,_,i.origin,_,rfl⟩

def eval (m : V31.Module) (l : Log) : Nat → Node Cursor → Option Answer
  | _,.stop a => some a
  | 0,.run _ => none
  | k+1,.run c => do eval m l k (← issue m l c)

theorem eval_ok (env : l.Valid ρ) (ok : eval m l fuel u = some a)
    (start : Denotes m.image.code ρ mode j u) :
    ∃ n k, Path (Wide m.image.code) j n k ∧ Sees m.image.code mode k (a.eval ρ) := by
  induction fuel generalizing u j with
  | zero =>
    cases u <;> cases ok
    exact ⟨_,_,.nil,start⟩
  | succ fuel ih =>
    cases u with
    | stop => cases ok; exact ⟨_,_,.nil,start⟩
    | run c =>
      obtain ⟨mem,rfl⟩ := start
      obtain ⟨_,op,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,hit,act⟩ := Option.bind_eq_some_iff.mp op
      obtain ⟨_,run,post⟩ := row_ok env hit act mode mem
      obtain ⟨_,_,path,out⟩ := ih more post
      exact ⟨_,_,Ground.join (.more .nil run) path,out⟩

def beginAt (id : Nat) (a : ABI) (calls : List Boundary) : Cursor :=
  ⟨⟨id,⟨0,0,fun j => ((Source.seed a.inputs).get j).map Data.bits⟩,[]⟩,calls⟩

theorem begins (id name a ρ mode calls) :
    (entry id name a).start (args ρ a.inputs) mode =
      live (beginAt id a calls).stack ρ mode .empty := by
  rw [seeded]
  unfold live Source.start Source.state state frame beginAt
  congr 4
  funext j
  dsimp only
  cases (Source.seed a.inputs).get j <;> rfl

end Oath.X64.LLVM.Calls
