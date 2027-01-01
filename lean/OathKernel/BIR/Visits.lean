import OathKernel.BIR.Inspect
import Oath.BIR.Generic.CallSide
import Oath.BIR.Generic.ImmutableLeaf
import Oath.BIR.Generic.ImmutableSimulation

/- Reconstruct the consumer's two programs from independent v33 links.
   The traversal allowance bounds decoding of the CFG. Visit fuel bounds
   the continuation at a backedge or direct self call. A failed operation,
   denial or exhausted continuation has no normal observation. -/
namespace OathKernel.BIR.Visits
open Oath.BIR Oath.BIR.Generic
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000

inductive Input where
  | word (ty : B) (value : Nat)
  | pair32 (x y : Nat)
  | views (args : Immutable.Inputs)
  deriving DecidableEq

inductive Method where
  | scalar | loop | recursive | readonly
  deriving DecidableEq

structure Source where
  link : Link
  method : Method
  helper : Option Bytes := none

def methodOf : Recursion.Side → Method
  | .scalar .. => .scalar
  | .loop .. => .loop
  | .calls .. => .recursive

def report (a : Recursion.Side) (mode : Mode) (args : Scalar.Inputs) (fuel : Nat) : Scalar.Answer :=
  match a with
  | .scalar _ t => Scalar.observe mode args t
  | .loop _ t => Loops.run mode args t fuel
  | .calls _ b => b.run mode args fuel

theorem report_sound {a : Recursion.Side} (link : a.Linked m name budget)
    (fits : Scalar.InBounds (a.signature.params.map Prod.snd) args)
    (ok : report a mode args fuel = .returned v) :
    Execution m.image.code (Scalar.start a.signature args mode) (.returned (.word v)) := by
  have ans : Scalar.Answers (report a mode args fuel) (.returned (.word v)) := by rw [ok]; rfl
  cases a with
  | scalar => exact Scalar.reconstruct_sound link.2 fits ans
  | loop => exact Loops.reconstruct_sound (fuel := fuel) link.2 fits ans
  | calls => exact Recursion.reconstruct_sound (k := fuel) link.2 fits ans

-- An immutable caller can suspend only at the linked two-word helper.
-- Its answer is computed by the helper's actual path at the two operands.
inductive Calls where
  | absent
  | linked (id : Nat) (path : Scalar.Path)

def Calls.target : Calls → Option Nat
  | .absent => none
  | .linked id _ => some id

def Calls.run : Calls → Immutable.Oracle
  | .absent => fun _ _ => .fault
  | .linked _ t => Immutable.leafRun t

def calls (p : Immutable.Image) (name : Option Bytes) : Option Calls :=
  match p.leaves,name with
  | [],none => some .absent
  | [(id,q)],some n =>
    if q.name = raw n then (Immutable.leaf p id q).map (.linked id ·) else none
  | _,_ => none

theorem calls_sound (ok : calls p name = some c) :
    Immutable.Implements p c.target c.run := by
  unfold calls at ok
  split at ok
  · cases ok; intro _ bad; contradiction
  · split at ok
    · obtain ⟨_,linked,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact Immutable.leaf_implements linked
    contradiction
  contradiction

inductive Program where
  | report (a : Recursion.Side)
  | library (p : Immutable.Image) (c : Calls) (b : Immutable.Body)

def traversal := 512

def recover (target : Bytes) (s : Source) (out : B) : Option Program := do
  let wire := raw s.link.bytes
  if s.method = .readonly then
    let (m,p) ← Immutable.source wire
    if m.target = raw target ∧ p.main.name = raw s.link.name ∧ p.main.result = out.ty then
      let c ← calls p s.helper
      return .library p c (← Immutable.recover p c.target)
    else none
  else
    let m ← V31.decodeModule wire
    let a ← Recursion.Side.select m (raw s.link.name) traversal
    if m.target = raw target ∧ s.helper = none ∧ methodOf a = s.method ∧
        a.signature.entry = m.entry ∧ a.signature.result = out.ty then return .report a
    else none

def Linked (target : Bytes) (s : Source) (out : B) (p : Program) (m : V31.Module) :=
  V31.decodeModule (raw s.link.bytes) = some m ∧ m.target = raw target ∧
  match p with
  | .report a =>
    s.helper = none ∧ methodOf a = s.method ∧ a.signature.entry = m.entry ∧
    a.signature.result = out.ty ∧ a.Linked m (raw s.link.name) traversal
  | .library i c b =>
    s.method = .readonly ∧ Immutable.layout m = some (i.main,i.leaves) ∧
    i.main.name = raw s.link.name ∧ i.main.result = out.ty ∧ i.code = m.image.code ∧
    calls i s.helper = some c ∧ Immutable.recover i c.target = some b

theorem recover_exact (ok : recover target s out = some p) :
    ∃ m, Linked target s out p m := by
  unfold recover at ok
  dsimp only at ok
  split at ok
  next ro =>
    obtain ⟨⟨m,i⟩,src,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next good =>
      obtain ⟨c,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,walk,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      unfold Immutable.source at src
      obtain ⟨_,_,src⟩ := Option.bind_eq_some_iff.mp src
      obtain ⟨_,dec,src⟩ := Option.bind_eq_some_iff.mp src
      obtain ⟨⟨_,_⟩,layout,src⟩ := Option.bind_eq_some_iff.mp src
      obtain ⟨_,_,src⟩ := Option.bind_eq_some_iff.mp src
      cases src
      exact ⟨_,dec,good.1,ro,layout,good.2.1,good.2.2,rfl,read,walk⟩
    contradiction
  obtain ⟨m,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,sel,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  next good =>
    cases ok
    exact ⟨m,read,good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2,
      Recursion.Side.selected sel⟩
  contradiction

def evaluate (p : Program) (x : Input) (fuel : Nat) : Scalar.Answer :=
  match p,x with
  | .report a,.word t n =>
    if a.signature.params.map Prod.snd = [t.ty] ∧ n < 2^t.ty.bits then
      report a .frozen (Scalar.Bounded.inputs n) fuel
    else .fault
  | .report a,.pair32 i j =>
    if a.signature.params.map Prod.snd = [.u32,.u32] ∧ i < 2^32 ∧ j < 2^32 then
      report a .contract (Immutable.pair i j 0) fuel
    else .fault
  | .library i c b,.views xs =>
    if xs.map Immutable.Arg.ty = i.main.params ∧ xs.all Immutable.Arg.valid then
      b.run (Immutable.views xs) c.run (Immutable.scalars xs) fuel
    else .fault
  | _,_ => .fault

-- The start and code are reconstructed from the public input and the
-- selected image. In particular a slice retains its actual length and data.
def Started (p : Program) (x : Input) (entry : Config) : Prop :=
  match p,x with
  | .report a,.word t n => a.signature.params.map Prod.snd = [t.ty] ∧
    n < 2^t.ty.bits ∧ entry = start a.signature n .frozen
  | .report a,.pair32 i j => a.signature.params.map Prod.snd = [.u32,.u32] ∧
    (i < 2^32 ∧ j < 2^32) ∧ entry = Scalar.start a.signature (Immutable.pair i j 0) .contract
  | .library i _ _,.views xs => xs.map Immutable.Arg.ty = i.main.params ∧
    xs.all Immutable.Arg.valid = true ∧ entry = Immutable.start xs
  | _,_ => False

def Normal (p : Program) (m : V31.Module) (x : Input) (v : Nat) :=
  ∃ entry, Started p x entry ∧ Execution m.image.code entry (.returned (.word v)) ∧
    ∀ f : Safety.FrameCode, f.code = m.image.code → ∀ sites, Safety.Guards f sites entry

theorem evaluate_sound (h : Linked target s out p m)
    (ok : evaluate p x fuel = .returned v) : Normal p m x v := by
  suffices ∃ entry, Started p x entry ∧ Execution m.image.code entry (.returned (.word v)) by
    obtain ⟨entry,init,run⟩ := this
    exact ⟨entry,init,run,fun f same sites => return_guards (by rw [same]; exact run) sites⟩
  cases p with
  | report a =>
    cases x with
    | views => contradiction
    | word t n =>
      simp only [evaluate] at ok
      split at ok
      next args =>
        refine ⟨_,⟨args.1,args.2,rfl⟩,report_sound h.2.2.2.2.2.2 ?_ ok⟩
        rw [args.1]
        intro i ty pos
        cases i with
        | zero => cases pos; exact args.2
        | succ => contradiction
      contradiction
    | pair32 i j =>
      simp only [evaluate] at ok
      split at ok
      next args =>
        refine ⟨_,⟨args.1,args.2,rfl⟩,report_sound h.2.2.2.2.2.2 ?_ ok⟩
        rw [args.1]
        exact (Immutable.pair_repr args.2.1 args.2.2).1
      contradiction
  | library i c b =>
    cases x with
    | word | pair32 => contradiction
    | views xs =>
      simp only [evaluate] at ok
      split at ok
      next args =>
        obtain ⟨_,_,_,_,same,callee,walk⟩ := h.2.2
        refine ⟨_,⟨args.1,args.2,rfl⟩,?_⟩
        rw [← same]
        exact Immutable.recover_sound walk (calls_sound callee) args.1 args.2 ok
      contradiction

end OathKernel.BIR.Visits
