import Oath.Wasm.LLVM.Loops.Arguments

/- The consumer instantiates the serialized module, supplies an initial
   memory (possibly containing a slice), then invokes the actual export.
   The link applies to paths of arbitrary length from that exact state. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

abbrev Exported := BIR.Opt.Release.Export

def bindExport (m : BIR.Generic.V31.Module) (key : Bytes) : Option Exported := do
  guard (m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.web.name)
  let [f] := m.frames.filter (fun f => f.fn.id == m.entry) | none
  guard (f.fn.tail.exportName = some key)
  let t ← BIR.Generic.V31.nth m.types f.fn.result
  let .number z ← BIR.Generic.Entry.atom t | none
  guard (z.signed = false ∧ (z.bits = 8 ∨ z.bits = 32))
  BIR.Opt.Release.exportAt m (m.entry,key)

theorem boundExport {m key e} (s : bindExport m key = some e) :
    m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.web.name ∧
      BIR.Opt.Release.exportAt m (m.entry,key) = some e ∧
      ∃ f ∈ m.frames, f.fn.id = m.entry ∧ f.fn.tail.exportName = some key := by
  obtain ⟨_,pre,h⟩ := Option.bind_eq_some_iff.mp s
  split at h <;> try contradiction
  rename_i f eq
  obtain ⟨_,name,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases t <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  unfold guard at pre name
  split at pre <;> try contradiction
  split at name <;> try contradiction
  have hit := List.mem_filter.mp (show f ∈ m.frames.filter (fun f => f.fn.id == m.entry) by
    rw [eq]; exact .head _)
  exact ⟨(by assumption : m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.web.name).1,
    (by assumption : m.abi = .library ∧ m.target = BIR.Opt.Release.Platform.web.name).2,ok,
    f,hit.1,Nat.eq_of_beq_eq_true hit.2,by assumption⟩

def load (wasm : Bytes) : Option Instance := do Instance.create (← decode wasm)

def Geometry (wasm : Bytes) (mem : Memory) :=
  ∃ space, (load wasm).bind Instance.memory = some space ∧
    mem.pages = space.pages ∧ mem.limit = space.limit

def invoke (wasm : Bytes) (e : Exported) (args : List Arg) (mem : Memory) : Option State := do
  guard (e.valid .web args)
  let s ← load wasm
  let space ← s.memory
  guard (mem.pages = space.pages ∧ mem.limit = space.limit)
  {s with memory := some mem}.invoke e.symbol (actual args) true

def Corresponds (wasm : Bytes) (e : Exported) (spec : Spec) (area : Area) :=
  (∃ mem, Geometry wasm mem) ∧
  ∀ args, e.valid .web args → ∀ mem, Geometry wasm mem → Mapped mem args → ∀ mode,
    ∃ (s : State) (link : Simulation spec.code (Goal spec mode mem s.store.globals area)),
      invoke wasm e args mem = some s ∧ s.stopped = false ∧ link.cut s (e.start args mode)

theorem Segment.typed {s t : State} {n} (seg : Segment n s t) : s.typed := by
  cases seg with
  | last eq | more eq _ _ => exact (issued eq).1

theorem loaded_invoke {s : Instance} {e : Exported} {f : Definition} {args : List Arg}
    {mem : Memory} {entry : Entry} (ok : s.poisoned = false)
    (get : s.module.entry e.symbol = some entry) (closed : entry.valid s.module e.symbol)
    (noStart : s.module.start = none) (fn : s.module.definition entry.root = some f)
    (sig : types (actual args) = f.sig.params) (out : f.sig.results = [.i32])
    {space : Memory} {n : Nat} (typed : (initial ⟨s,space,n⟩ f mem args).typed) :
    ({s with memory := some mem} : Instance).invoke e.symbol (actual args) true =
      some (initial ⟨s,space,n⟩ f mem args) := by
  have make : Frame.make s.module entry.root (actual args) =
      some ⟨f,f.body.ops,(actual args).zipIdx.map Prod.swap,[],[]⟩ := by
    simp only [Frame.make,fn,bind,Option.bind,sig,beq_self_eq_true]; rfl
  rw [Instance.invoke,ite_eq_right (by change ¬s.poisoned = true; rw [ok]; decide)]
  change Option.filter State.typed (do
    let e' ← s.module.entry e.symbol
    guard (e'.valid s.module e.symbol)
    let fr ← Frame.make s.module e'.root (actual args)
    let ctl ← match true,s.module.start with
      | true,some i => do pure (Control.run (← Frame.make s.module i []) [fr])
      | _,_ => some (Control.run fr [])
    return State.mk {s with memory := some mem,stores := []} fr.fn.sig.effect.push ctl) = _
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_,typed⟩
  simp only [get,bind,Option.bind,closed,guard,ite_true,Option.pure_def,make,noStart,Signature.effect,out]
  rfl

def compare (wasm : Bytes) (t : Target) (e : Exported) (spec : Spec) (area : Area) :
    Check (Corresponds wasm e spec area) := do
  match made : load wasm with
  | none => none
  | some s =>
    match allocated : s.memory,entry : s.module.entry e.symbol with
    | some space,some root =>
      match fn : s.module.definition root.root with
      | none => none
      | some f =>
        if h : s.poisoned = false ∧ root.valid s.module e.symbol ∧ s.module.start = none ∧
            f.sig.results = [.i32] ∧ t.ready s.module ∧ e.id = spec.id ∧ e.symbol = t.symbol then
          let p : Image := ⟨s,space,wasm.length⟩
          let hit ← review p spec f e.params area
          return ⟨by
            refine ⟨⟨space,space,by rw [made]; exact allocated,rfl,rfl⟩,?_⟩
            rintro args valid mem ⟨m,eq,sz,lim⟩ mapped mode
            rw [made,Option.bind_some,allocated] at eq
            cases eq
            have fits : Fits p mem := ⟨sz,lim⟩
            have actualValid : (BIR.Opt.Release.Export.mk spec.id [] e.params).valid .web args := valid
            obtain ⟨sig,link,cut⟩ := hit.down args actualValid mem fits mapped mode
            have typed : (initial p f mem args).typed := by
              rcases link.next cut with ⟨bad,_⟩|⟨_,_,_,seg,_⟩
              · contradiction
              · exact seg.typed
            refine ⟨initial p f mem args,link,?_,rfl,?_⟩
            · have geom : mem.pages = space.pages ∧ mem.limit = space.limit := fits
              simp only [invoke,made,allocated,guard,valid,geom,ite_true,bind,Option.bind,Option.pure_def]
              exact loaded_invoke (e := e) h.1 entry h.2.1 h.2.2.1 fn sig h.2.2.2.1 typed
            · unfold BIR.Opt.Release.Export.start
              rw [h.2.2.2.2.2.1]
              exact cut⟩
        else none
    | _,_ => none

end Oath.Wasm.LLVM.Loops
