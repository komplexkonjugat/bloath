import Oath.Wasm.LLVM.Sound

/- Small integral ABIs admit a second, exact decision procedure. Enumerate
   the complete wire domain, never a set of test inputs. Follow the actual
   call stack, including recursion and LLVM's tail-call loops. Check the
   effects of the baseline and replacement at each invocation. -/
namespace Oath.Wasm.LLVM.Optimized
open Ground (Path Eventually must)
open BIR.Generic (Config Wide Code)
open BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Window where
  low : Nat := 0
  top : Nat := 0

-- A reserved shadow stack is private. A store to the public trap record
-- is distinguished even when the value happens to be the previous value.
inductive Event where
  | call (caller callee depth : Nat) (args saved : Stack)
  | resume (caller depth : Nat) (values : Stack)
  | reserve (sp : Nat)
  | access (op addr : Nat) (value : Option Nat)
  | fill (dst byte len : Nat)
  | copy (dst src len : Nat)
  | report (addr value : Nat)
  deriving DecidableEq

def Event.public : Event → Option (Nat × Nat)
  | .report a v => some (a,v)
  | _ => none

def Window.live (w : Window) (s : Instance) (addr len : Nat) :=
  s.globals.head?.any fun sp => decide (sp.ty = .i32 ∧ w.low ≤ sp.bits ∧
    sp.bits ≤ addr ∧ addr+len ≤ w.top)

def Window.ready (w : Window) (p : Spec) (s : Instance) :=
  decide (w.low = w.top ∨ (w.low < w.top ∧ s.globals.head? = some (word .i32 w.top) ∧
    w.top < 2^32 ∧ (p.physical = 0 ∨ w.top ≤ p.base ∨ p.base+20 ≤ w.low)))

-- The exported frame alone owns the reservation. A callee may report a
-- trap, but may neither borrow the caller's bytes nor move its stack pointer.
def Window.owns (w : Window) (c : Cursor) (addr len : Nat) :=
  c.callers.isEmpty && w.live c.store addr len

def memoryEvents (w : Window) (p : Spec) (c : Cursor) : Instr → Stack → Option (List Event)
  | .memoryFill,[n,v,d] =>
    if w.owns c d.bits n.bits then some [.fill d.bits v.bits n.bits] else none
  | .memoryCopy,[n,a,d] =>
    if w.owns c d.bits n.bits ∧ w.owns c a.bits n.bits ∧
        (d.bits+n.bits ≤ a.bits ∨ a.bits+n.bits ≤ d.bits) then
      some [.copy d.bits a.bits n.bits] else none
  | .access k arg,[a] =>
    let addr := a.bits+arg.offset
    if k < 0x36 ∧ w.owns c addr (2^scalarAlign k) then some [.access k addr none] else none
  | .access k arg,[v,a] =>
    let addr := a.bits+arg.offset
    if k < 0x36 then none
    else if w.owns c addr (2^scalarAlign k) then some [.access k addr (some v.bits)]
    else if k = 0x36 ∧ p.physical ≠ 0 ∧ p.base ≤ addr ∧ addr+4 ≤ p.base+20 then
      some [.report addr v.bits]
    else none
  | _,_ => none

-- Save the full operand suffix across a call. Branches out of a function
-- would bypass the return observer, so only allow internal branch targets.
def inspectOp (w : Window) (p : Spec) (c : Cursor) (op : Instr) : Option (List Event) := do
  let f := c.frame
  let fs := c.callers
  match op with
  | .call i =>
    let sig ← c.store.module.signatureAt i
    let (vs,xs) ← operands sig.effect.pop f.stack
    return [.call f.fn.index i fs.length vs.reverse xs]
  | .ret | .finish =>
    if op = .ret ∨ f.labels.isEmpty then
      let (vs,_) ← operands f.fn.sig.effect.push f.stack
      return [.resume f.fn.index fs.length vs]
    return []
  | .br i | .brIf i => guard (i < f.labels.length); return []
  | .globalSet 0 =>
    let v::_ := f.stack | none
    guard (fs.isEmpty ∧ w.low < w.top ∧ w.low ≤ v.bits ∧ v.bits ≤ w.top ∧ v.bits%16 = 0)
    return [.reserve v.bits]
  | .memoryFill | .memoryCopy | .access .. =>
    let e ← effect c.store.module f.fn.sig f.fn.body op
    let (args,_) ← operands e.pop f.stack
    memoryEvents w p c op args
  | .unreachable | .nop | .block _ | .loop _ | .branchIf _
  | .drop | .select _ | .localGet _ | .localSet _ | .localTee _ | .globalGet 0
  | .int32 _ | .int64 _ | .numeric _ => return []
  | _ => none

def observe (w : Window) (p : Spec) (s : State) : Option (List Event) := do
  let .run f fs := s.control | none
  let op::ops := f.code | none
  inspectOp w p ⟨s.store,s.out,{f with code := ops},fs⟩ op

inductive Runs (w : Window) (p : Spec) : Trace → List Event → Trace → Prop
  | stop : x.state.stopped → Runs w p x [] x
  | tick : observe w p x.state = some events → issue x.state = some (.tick s) →
      Runs w p (x.resume s) rest y → Runs w p x (events ++ rest) y

theorem Runs.path (h : Runs w p x events y) : ∃ n, Path Trace.step x n y := by
  induction h with
  | stop => exact ⟨0,.nil⟩
  | tick _ hit _ ih =>
    obtain ⟨n,path⟩ := ih
    exact ⟨1+n,Ground.join (.more .nil ⟨⟨_,hit,.tick⟩,rfl⟩) path⟩

theorem Runs.total (h : Runs w p x events y) {goal : State → Prop} (ok : goal y.state) :
    Eventually (must Step) goal x.state := by
  induction h with
  | stop => exact .done _ ok
  | @tick _ s _ _ _ _ hit _ ih =>
    refine .step _ (· = s) ⟨⟨_,_,hit,.tick⟩,?_⟩ (by rintro _ rfl; exact ih ok)
    rintro u ⟨q,eq,next⟩
    cases Option.some.inj (eq.symm.trans hit)
    cases next
    rfl

theorem Runs.stopped (h : Runs w p x events y) : y.state.stopped := by
  induction h with
  | stop done => exact done
  | tick _ _ _ ih => exact ih

def follow (w : Window) (p : Spec) : (fuel : Nat) → (x : Trace) →
    Build fun r : List Event × Trace => Runs w p x r.1 r.2
  | 0,_ => none
  | n+1,x =>
    if done : x.state.stopped then some ⟨([],x),.stop done⟩ else
    match ev : observe w p x.state,hit : issue x.state with
    | some events,some (.tick s) => do
      let r ← follow w p n (x.resume s)
      return ⟨(events ++ r.val.1,r.val.2),.tick ev hit r.property⟩
    | _,_ => none

-- The packet dispatcher owns argument binding, kills, caller restoration
-- and blame. No open packet can be answered by this validator.
def source (p : Code) : (fuel : Nat) → (i : Config) →
    Build fun j : Config => ∃ n, Path (Wide p) i n j
  | 0,_ => none
  | _+1,(.stop s e,w) => some ⟨(.stop s e,w),0,.nil⟩
  | n+1,(.run s,w) =>
    match hit : (BIR.Generic.dispatch p (.run s,w) : BIR.Generic.Packets.Op (.run s)) with
    | .tick c m => do
      let rest ← source p n (c,{w with memory := m})
      return ⟨rest.val,by
        have edge : Wide p (.run s,w) (c,{w with memory := m}) := by
          apply Wide.canonical
          unfold BIR.Generic.Step
          rw [hit]
          exact ⟨(),rfl⟩
        obtain ⟨k,path⟩ := rest.property
        exact ⟨1+k,Ground.join (.more .nil edge) path⟩⟩
    | _ => none

def domain : List Lane → List (List Arg)
  | [] => [[]]
  | x::xs => (List.range (2^x.width)).flatMap fun i => (domain xs).map (Arg.word i :: ·)

theorem complete {xs : List Lane} {args : List Arg} (h : valid xs args) :
    args ∈ domain xs := by
  induction xs generalizing args with
  | nil => cases args with
    | nil => exact .head _
    | cons => contradiction
  | cons a xs ih =>
    cases args with
    | nil => contradiction
    | cons b args =>
      obtain ⟨word,tail⟩ := (valid_cons ..).mp h
      cases b with
      | view => contradiction
      | word n =>
        exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (of_decide_eq_true word),
          List.mem_map.mpr ⟨_,ih tail,rfl⟩⟩

end Oath.Wasm.LLVM.Optimized
