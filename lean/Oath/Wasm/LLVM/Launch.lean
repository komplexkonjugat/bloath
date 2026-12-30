import Oath.Wasm.LLVM.ABI

/- Bind the call to Wasm.start on these bytes. A compact trap identity
   belongs to the consumer's ABI for this export. The linked definition
   number is local to the BIR link and need not be the physical ID. -/
namespace Oath.Wasm.LLVM
open BIR.Opt.Release (Arg)
open GroundProgress (Cover)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Target where
  symbol : Bytes
  physical : Nat := 0
  pointer : Bytes := []
  base : Nat := 0
  deriving DecidableEq

-- Zero means no trap is authorized. Otherwise check the public pointer
-- export and the memory it names, in addition to the handler's stores.
def Target.ready (t : Target) (m : Module) : Bool :=
  if t.physical = 0 then true else
    (m.exported t.pointer).any fun i => (m.definition i).any fun f =>
      decide (t.physical < 2^31 ∧ f.sig = ⟨[],[.i32]⟩ ∧ f.body.locals = [] ∧
        f.body.ops = [.int32 t.base,.finish] ∧ t.base+16 ≤ 2^32) &&
      m.exports.any (fun x => decide (x.kind = .memory ∧ x.index = 0))

def registers : List Lane → List Arg → Stack
  | x::xs,.word n::ns => word x.ty n :: registers xs ns
  | _,_ => []

def ABI.invoke (a : ABI) (wasm : Bytes) (args : List Arg) : Option State :=
  if a.entry.valid .web args then Wasm.start wasm a.symbol (registers a.inputs args) else none

theorem ABI.invoked {a : ABI} {wasm : Bytes} {args : List Arg} {s : State} :
    a.invoke wasm args = some s ↔ a.entry.valid .web args ∧
      Wasm.start wasm a.symbol (registers a.inputs args) = some s := by
  unfold invoke
  split <;> simp_all

theorem registers_actual (xs : List Lane) (ρ : Env) (i : Nat) :
    registers xs (actual ρ xs i) = (vars xs i).map (V.eval ρ) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    change _ :: registers xs (actual ρ xs (i+1)) = _
    rw [ih]; rfl

def ABI.machine (a : ABI) (s : Instance) (f : Definition) : W :=
  ⟨{s with stores := []},[a.result],F.initial f a.args,[]⟩

def ABI.launch (a : ABI) (wasm : Bytes) (t : Target) :
    Build fun w : W => ∀ ρ, Wasm.start wasm a.symbol (a.args.map (V.eval ρ)) = some (w.eval ρ) := do
  match dec : decode wasm with
  | none => none
  | some m =>
    match create : Instance.create m with
    | none => none
    | some s =>
      match entry : s.module.entry a.symbol with
      | none => none
      | some e =>
        match hit : s.module.definition e.root with
        | none => none
        | some f =>
          let w := a.machine s f
          if h : s.poisoned = false ∧ e.valid s.module a.symbol ∧ s.module.start = none ∧
              a.args.map V.ty = f.sig.params ∧ f.sig.results = [a.result] ∧
              (w.eval blank).typed ∧ t.ready m then
            return ⟨w,by
              intro ρ
              obtain ⟨healthy,closed,noStart,ty,rs,typed,_⟩ := h
              simp only [Wasm.start,dec,create,Bind.bind,Option.bind,Instance.invoke,healthy,
                Bool.false_eq_true,ite_false]
              change Option.filter State.typed (do
                let e ← s.module.entry a.symbol
                guard (e.valid s.module a.symbol)
                let f ← Frame.make s.module e.root (a.args.map (V.eval ρ))
                let c ← match true,s.module.start with
                  | true,some i => do pure (Control.run (← Frame.make s.module i []) [f])
                  | _,_ => some (Control.run f [])
                return State.mk {s with stores := []} f.fn.sig.effect.push c) = _
              apply Option.filter_eq_some_iff.mpr
              refine ⟨?_,(w.uniform ρ blank).trans typed⟩
              simp only [entry,guard,Bind.bind,Option.bind,closed,ite_true,Option.pure_def,noStart,
                F.initial_eval hit ty ρ,Signature.effect,F.eval,F.initial,rs]
              rfl⟩
          else none

def specOf (t : Target) (a : ABI) (m : BIR.Generic.V31.Module) :=
  (a.root m.image.code t.physical t.base).spec

def Corresponds (wasm : Bytes) (a : ABI) (p : Spec) :=
  ∀ args, a.entry.valid .web args → ∀ mode, ∃ n s,
    start wasm a.symbol (registers a.inputs args) = some s ∧ s.stopped = false ∧
    Cover p (a.entry.start args mode) ⟨n,{},s⟩

def compare (t : Target) (wasm : Bytes) (a : ABI) (m : BIR.Generic.V31.Module) :
    Check (Corresponds wasm a (specOf t a m)) := do
  let w ← a.launch wasm t
  let root := a.root m.image.code t.physical t.base
  let ok ← root.walk wasm.length {} [] w.val
  return ⟨by
    intro args valid mode
    obtain ⟨ρ,rfl⟩ := represent (xs := a.inputs) valid 0
    rw [registers_actual,← a.start]
    exact ⟨_,_,w.property ρ,rfl,ok.down ρ (by intro _ h; contradiction) mode⟩⟩

theorem Corresponds.agree {wasm : Bytes} {a : ABI} {p : Spec} (h : Corresponds wasm a p)
    {args mode} (valid : a.entry.valid .web args) {s u : State} {n : Nat}
    (beginCall : start wasm a.symbol (registers a.inputs args) = some s)
    (path : Ground.Path Step s n u) (done : u.stopped) :
    ∃ fuel y m j, Ground.Path Trace.step ⟨fuel,{},s⟩ n y ∧ y.state = u ∧
      Ground.Path (BIR.Generic.Wide p.code) (a.entry.start args mode) m j ∧ p.matches mode y j := by
  obtain ⟨fuel,_,call,live,proof⟩ := h args valid mode
  cases Option.some.inj (beginCall.symm.trans call)
  exact ⟨fuel,GroundProgress.agree proof live path done⟩

theorem Corresponds.progress {wasm : Bytes} {a : ABI} {p : Spec} (h : Corresponds wasm a p)
    {args} (valid : a.entry.valid .web args) (mode : BIR.Mode) :
    ∃ s, start wasm a.symbol (registers a.inputs args) = some s ∧
      Ground.Eventually (Ground.must Step)
        (fun u => ∃ y, y.state = u ∧ GroundProgress.Goal p (a.entry.start args mode) y) s := by
  obtain ⟨_,s,call,_,proof⟩ := h args valid mode
  exact ⟨s,call,GroundProgress.total proof⟩

end Oath.Wasm.LLVM
