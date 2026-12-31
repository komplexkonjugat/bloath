import Oath.Wasm.LLVM.Optimized.Calls
import Oath.Wasm.LLVM.Optimized.Target

/- A path certificate for an integer leaf. Each validated tick is the
   only possible Step. All source and target splits retain the valuation
   of the original ABI, even across a return into a suspended caller. -/
namespace Oath.Wasm.LLVM.Optimized
open Ground (Path Eventually must)
open BIR.Generic (Config Wide)
open Structural.Linear (Patch)
open Loops (T Image)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

inductive Route : State → State → Prop where
  | done : t.stopped → Route t t
  | tick : issue s = some (.tick t) → Route t u → Route s u

theorem Route.path (r : Route s t) : (∃ n, Path Step s n t) ∧ t.stopped := by
  induction r with
  | done h => exact ⟨⟨0,.nil⟩,h⟩
  | tick e _ ih =>
    obtain ⟨⟨_,p⟩,h⟩ := ih
    exact ⟨⟨_,Ground.join (.more .nil ⟨_,e,.tick⟩) p⟩,h⟩

theorem Route.total (r : Route s t) : Eventually (must Step) (· = t) s := by
  induction r with
  | done => exact .done _ rfl
  | tick e _ ih =>
    exact .step _ (fun u => u = _) ⟨⟨_,_,e,.tick⟩,fun _ => (Structural.tick_exact e _).mp⟩
      fun _ h => h.symm ▸ ih

def Matches (p : Spec) (w : Policy) (init : Instance) (v : State) (i : Config) :=
  ∃ (s : BIR.Generic.State) (exit : BIR.Generic.Exit) (old mem : Memory),
    i.1 = .stop s exit ∧ init.memory = some old ∧ v.store.memory = some mem ∧
    ((∃ a, exit = .returned (.word a) ∧ s.id = p.id ∧ s.saved = [] ∧ a < 2^p.result.width ∧
      v.control = .returned [word p.result a] ∧ v.store.poisoned = false ∧
      v.store.globals = init.globals ∧ v.store.stores = [] ∧
      Patch old mem w.stack.low w.stack.size) ∨
    ∃ k o, let r := p.record k o
      exit = (if k = 4 ∧ i.2.mode = .contract then .denied else .trap k o) ∧
      (k = 4 → s.saved = [] ∧ ∃ inst, BIR.Generic.fetch p.code (BIR.Generic.point s) = some inst ∧
        inst.action = .trap 4 ∧ inst.origin = o) ∧
      s.id = w.owner ∧ k < 9 ∧ 0 < p.physical ∧ v.store.poisoned = true ∧
      v.control = .trapped .unreachable ∧ v.store.globals = w.onTrap init.globals ∧
      v.store.stores = retiredLog p.base r ∧ mem.record p.base = some r.words ∧
      mem.load (p.base+16) 4 = some 2 ∧
      ∃ shadow, Patch old shadow p.base 20 ∧ Patch shadow mem w.stack.low w.stack.size)

structure Exit where
  src : StackIR
  mem : BIR.Generic.Memory
  result : Result

def Exit.config (x : Exit) (ρ : Env) (mode : BIR.Mode) :=
  StackIR.after x.src x.mem ρ mode (.done x.result)

def Exit.post (x : Exit) (c : Context) (ρ : Env) (v : State) :=
  ∀ mode, Matches c.spec c.policy
    {c.image.inst with memory := some c.image.mem} v (x.config ρ mode)

def Exit.returned (x : Exit) (p : Spec) (v : V) :=
  decide (x.src.id = p.id ∧ x.src.saved.isEmpty ∧ x.result = .word v.e ∧
    v.ty = p.result ∧ v.e.hi < 2^v.ty.width)

theorem Exit.ret {x : Exit} {c : Context} {v : V} {s : State} {m : Memory} {ρ : Env}
    (h : x.returned c.spec v) (mem : s.store.memory = some m)
    (patch : Patch c.image.mem m c.w.low c.w.size) (out : s.control = .returned [v.eval ρ])
    (healthy : s.store.poisoned = false) (globals : s.store.globals = c.image.inst.globals)
    (stores : s.store.stores = []) : x.post c ρ s := by
  intro mode
  obtain ⟨id,empty,eq,ty,small⟩ := of_decide_eq_true h
  refine ⟨_,_,_,_,rfl,rfl,mem,.inl ⟨v.e.eval ρ,?_,id,?_,?_,?_,healthy,globals,stores,patch⟩⟩
  · rw [eq]; rfl
  · simp [StackIR.eval,List.isEmpty_iff.mp empty]
  · rw [← ty]; exact E.small ρ small
  · rw [← ty]; exact out

def denial (p : Spec) (s : StackIR) (k : Nat) (o : BIR.Origin) :
    Check (∀ ρ, k = 4 → (StackIR.eval s ρ).saved = [] ∧ ∃ inst,
      BIR.Generic.fetch p.code (BIR.Generic.point (StackIR.eval s ρ)) = some inst ∧
      inst.action = .trap 4 ∧ inst.origin = o) :=
  if h : k = 4 then
    match eq : BIR.Generic.fetch p.code ⟨s.id,s.frame.block,s.frame.pc⟩ with
    | none => none
    | some i =>
      if ok : s.saved.isEmpty ∧ i.action = .trap 4 ∧ i.origin = o then
        some ⟨fun _ _ => ⟨by simp [StackIR.eval,List.isEmpty_iff.mp ok.1],i,eq,ok.2⟩⟩
      else none
  else some ⟨fun _ e => False.elim (h e)⟩

namespace Context
def End (c : Context) (x : Exit) (s : T) (l : Layout) :=
  ∀ ρ, On c.cuts ρ → ∀ m, Live c.image c.w c.spec l ρ m →
    ∃ v, Route (s.state c.image m ρ) v ∧ x.post c ρ v

def close (c : Context) (x : Exit) (s : T) (l : Layout) : Check (c.End x s l) :=
  match stop : s.stop with
  | none => none
  | some (some v) =>
    if h : x.returned c.spec v ∧ s.globals = c.image.inst.globals ∧
        c.image.inst.poisoned = false ∧ l.reports = [] ∧ s.log = [] ∧ l.ceilings = [] then
      some ⟨by
        intro ρ _ m live
        rw [T.state,stop]
        have patch := live.bytes
        rw [live.clean h.2.2.2.1] at patch
        exact ⟨_,.done rfl,x.ret h.1 rfl patch rfl h.2.2.1 h.2.1 h.2.2.2.2.1⟩⟩
    else none
  | some none => do
    match eq : x.result with
    | .word _ => none
    | .trap k o =>
      let a := c.spec.base
      let r := c.spec.record k o
      let denied ← denial c.spec x.src k o
      if h : x.src.id = c.policy.owner ∧ k < 9 ∧ 0 < c.spec.physical ∧
          s.globals = c.policy.onTrap c.image.inst.globals ∧ s.log = retiredLog a r ∧
          l.reports.reverse = r.stores a ++ [(a+16,2)] ∧
          (c.w.low+c.w.size ≤ a ∨ a+20 ≤ c.w.low) ∧
          l.shadow.record a = some r.words ∧ l.shadow.load (a+16) 4 = some 2 then
        return ⟨by
          intro ρ _ m live
          rw [T.state,stop]
          obtain ⟨id,kind,pos,globals,stores,_,sep,bytes,flag⟩ := h
          obtain ⟨record,latch⟩ := live.transfer (r := r) sep bytes flag
          refine ⟨_,.done rfl,?_⟩
          intro mode
          refine ⟨_,_,_,_,rfl,rfl,rfl,.inr ⟨k,o,?_,denied.down ρ,id,kind,pos,rfl,rfl,
            globals,stores,record,latch,_,live.publicBytes,live.bytes⟩⟩
          rw [eq]; rfl⟩
      else none

def run (c : Context) (x : Exit) : (n : Nat) → (s : T) → (l : Layout) → Check (c.End x s l)
  | 0,_,_ => none
  | n+1,s,l =>
    if s.stop.isSome then c.close x s l
    else do
      let a ← c.issueAt s l
      let next ← run c x n a.val.1 a.val.2
      return ⟨by
        intro ρ ok m live
        obtain ⟨u,h,e⟩ := a.property ρ ok m live
        obtain ⟨v,tail,post⟩ := next.down ρ ok u h
        exact ⟨_,.tick e tail,post⟩⟩

end Context

end Oath.Wasm.LLVM.Optimized
