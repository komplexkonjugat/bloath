import Oath.Wasm.Complete.Link

/- The same raw ABI applies on both sides of the import boundary.
   Resolve against the final module on every invocation. An open root
   has no additional authority to call an arbitrary imported function. -/
namespace Oath.Wasm.Structural.Complete
open Wrappers (Sibling EntrySpec Table Arity consistent acceptsRaw startFrame FaultPath guards)
open Linear (Image Space Ram Context prefixOps)
set_option backward.match.sparseCases false

def invoke (s : Instance) (name : Bytes) (ns : List Nat) : Option State := do
  guard (!s.poisoned)
  let k ← s.module.exported name
  let f ← Frame.make s.module k (ns.map raw)
  let t := State.mk {s with stores := []} result (.run f [])
  guard t.typed
  return t

def startWith (bs name : Bytes) (mem : Memory) (ns : List Nat) : Option State := do
  let m ← decode bs
  guard (m.start = none ∧ (m.imports = [] ∨
    (m.imports = Heap.imports ∧ m.types.head? = some (signatureOf 3))))
  let s ← Instance.create m
  let blank ← s.memory
  guard (mem.pages == blank.pages && mem.limit == blank.limit)
  invoke {s with memory := some mem} name ns

def Bundle.module (p : Bundle) (d : Parts) := (p.file d).module
def Bundle.ram (p : Bundle) (mem : Memory) := Ram.mk mem p.cfg.space.top []

variable {p : Bundle} {d : Parts} {mem : Memory} {ns : List Nat} {e : EntrySpec}
  {f : Definition} {k : Nat} {m : Module} {r : Ram} {l : Layout}
  {plan : Linear.Plan} {rest : List Instr}

theorem poisoned {s : Instance} (bad : s.poisoned) (name : Bytes) (args : List Nat) :
    invoke s name args = none := by rw [invoke,bad]; rfl

theorem Supported.links (h : Supported p d) : Wrappers.linkedOK p.cfg p.table (p.module d) :=
  (Bool.and_eq_true_iff.mp h.linked).1

theorem Supported.space (h : Supported p d) :
    p.cfg.space.valid ∧ Wrappers.coldOK (p.module d) p.table.handler :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.links).1).1

theorem globals (p : Bundle) (d : Parts) : (p.module d).allGlobals = [⟨.i64,true⟩] := by
  unfold Bundle.module Bundle.file File.module File.imports
  dsimp only
  cases p.service <;> rfl

theorem healthy (size : Wrappers.Sized p.cfg mem) (sp : Nat) :
    ((Ram.mk mem sp []).install (p.module d)).typesOK := by
  suffices (true && (decide (p.cfg.space.pages ≤ mem.pages) &&
      (mem.limit == p.cfg.space.pages))) = true by
    unfold Bundle.module Bundle.file File.module File.imports
    dsimp only
    cases p.service <;> exact this
  rw [size.1,size.2,decide_eq_true (Nat.le_refl _),beq_self_eq_true]; rfl

theorem Supported.create (h : Supported p d) (size : Wrappers.Sized p.cfg mem) :
    ∃ blank, Instance.create (p.module d) = some ((p.ram blank).install (p.module d)) ∧
      blank.pages = mem.pages ∧ blank.limit = mem.limit := by
  obtain ⟨pages,limit⟩ := size
  have cap := Nat.le_trans (Nat.le_of_eq limit.symm) mem.capped
  let blank : Memory := ⟨p.cfg.space.pages,p.cfg.space.pages,Nat.le_refl _,cap,fun _ => 0⟩
  have alloc : Memory.allocate ⟨p.cfg.space.pages,some p.cfg.space.pages⟩ = some blank := by
    dsimp only [Memory.allocate,Option.elim,id]
    erw [dite_eq_left (And.intro (Nat.le_refl p.cfg.space.pages) cap)]
  have wordEq : intWord .i64 p.cfg.space.top = raw p.cfg.space.top := by
    rw [intWord,BIR.Generic.Integer.encode_nat]
    exact congrArg (word .i64) (Nat.mod_eq_of_lt (Linear.widen32 (Linear.mem_cap blank)))
  have valid : (p.module d).validated := h.valid
  refine ⟨blank,?_,pages.symm,limit.symm⟩
  rw [Instance.create,valid]
  suffices (do
    let m := p.module d
    guard (m.imports.all fun i => i.kind matches .func _)
    let mem ← some <$> Memory.allocate ⟨p.cfg.space.pages,some p.cfg.space.pages⟩
    return Instance.mk m mem [intWord .i64 p.cfg.space.top] [] [] false [] : Option Instance) = _ by
      exact this
  rw [alloc,wordEq]
  unfold Bundle.module Bundle.file File.module File.imports
  dsimp only
  cases p.service <;> rfl

theorem Supported.load (h : Supported p d) (size : Wrappers.Sized p.cfg mem) :
    startWith (p.file d).encode e.symbol mem ns =
      invoke ((p.ram mem).install (p.module d)) e.symbol ns := by
  obtain ⟨blank,created,a,b⟩ := h.create size
  have abi : (p.module d).start = none ∧ ((p.module d).imports = [] ∨
      ((p.module d).imports = Heap.imports ∧ (p.module d).types.head? = some (signatureOf 3))) := by
    refine ⟨rfl,?_⟩
    change (if p.service then Heap.imports else []) = [] ∨
      (if p.service then Heap.imports else []) = Heap.imports ∧ _
    cases p.service
    · exact .inl rfl
    · exact .inr ⟨rfl,rfl⟩
  have dec : decode (p.file d).encode = some (p.module d) := h.decoded
  simp only [startWith,dec,bind,Option.bind,guard,ite_eq_left abi,created,
    Ram.install,Bundle.ram,a,b,beq_self_eq_true]; rfl

theorem invoke_frame (exported : m.exported e.symbol = some k) (get : m.definition k = some f)
    (sig : f.sig = signatureOf ns.length) (fresh : r.writes = [])
    (ty : (startFrame m f ns r []).typed) :
    invoke (r.install m) e.symbol ns = some (startFrame m f ns r []) := by
  have args : types (ns.map raw) = f.sig.params := by rw [sig,Linear.param_types]
  have make : Frame.make m k (ns.map raw) = some (newFrame f ns) := by
    simp only [Frame.make,get,bind,Option.bind,args,beq_self_eq_true]; rfl
  have clear : {r.install m with stores := []} = r.install m := by
    unfold Ram.install; rw [fresh]
  change (do
    let i ← m.exported e.symbol
    let fr ← Frame.make m i (ns.map raw)
    let t := State.mk {r.install m with stores := []} result (.run fr [])
    guard t.typed
    return t : Option State) = _
  unfold startFrame at ty
  simp only [clear,exported,make,bind,Option.bind,ty,guard,ite_true]; rfl

structure Gate (p : Bundle) (d : Parts) (e : EntrySpec) (l : Layout) (plan : Linear.Plan)
    (f : Definition) (k : Nat) (rest : List Instr) : Prop where
  name : (p.module d).exported e.symbol = some k
  fn : (p.module d).definition k = some f
  valid : ((p.module d).definition f.index == some f) = true
  sig : (plan.physical l).matchesFn (top (p.module d) f).site
  fields : consistent plan l e
  first : (top (p.module d) f).site.ready f.body.ops []
  body : f.body.ops = prefixOps [Wrappers.latch] ++
    (guards p.cfg.space plan l p.table.handler e.params ++ rest)
  latch : Wrappers.latchOK (top (p.module d) f).site
    (guards p.cfg.space plan l p.table.handler e.params ++ rest)
  tests : Wrappers.guardsOK p.cfg.space plan l p.table.handler (top (p.module d) f).site rest e.params

theorem Gate.entry (g : Gate p d e l plan f k rest) (size : Wrappers.Sized p.cfg mem)
    (arity : Arity plan l ns) (sp : Nat) :
    let r := Ram.mk mem sp []
    let m := p.module d
    let c := (top m f).site
    invoke (r.install m) e.symbol ns = some (startFrame m f ns r []) ∧
      Context c r (params ns) [] ∧ Readable (plan.physical l) (input ns) c (params ns) := by
  let r := Ram.mk mem sp []
  let c := (top (p.module d) f).site
  obtain ⟨read,_,bindings,inputs⟩ := installed g.sig arity.1 arity.2
  have sig : f.sig = signatureOf (plan.physical l).arity := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g.sig).1).1).1
  have env : Context c r (params ns) [] :=
    ⟨healthy size sp,globals _ _,g.valid,bindings,inputs,by
      change Frame.callers (p.module d) result f.sig.effect.push [] = true; rw [sig]; rfl⟩
  rw [← arity.1] at sig
  exact ⟨invoke_frame g.name g.fn sig rfl (env.typed (xs := []) g.first),env,read⟩

theorem Gate.reentry (g : Gate p d e l plan f k rest) (size : Wrappers.Sized p.cfg mem)
    (arity : Arity plan l ns) :
    let r := Ram.mk mem 0 []
    ∃ t u, invoke (r.install (p.module d)) e.symbol ns = some t ∧
      Segment t u ∧ u.control = .trapped .unreachable ∧ u.store.poisoned ∧ u.store.memory = some mem := by
  obtain ⟨start,env,_⟩ := g.entry size arity 0
  obtain ⟨u,path,done⟩ := Wrappers.latched env rfl g.latch
  refine ⟨_,u,start,?_,done⟩
  change Segment (Ram.run ⟨mem,0,[]⟩ (top (p.module d) f).site (params ns) [] f.body.ops []) u
  rw [g.body]; exact path

theorem Gate.launch (h : Supported p d) (g : Gate p d e l plan f k rest)
    (size : Wrappers.Sized p.cfg mem) (arity : Arity plan l ns) :
    let r := p.ram mem
    let c := (top (p.module d) f).site
    let t := startFrame (p.module d) f ns r []
    let ok := e.params.all (acceptsRaw p.cfg.space plan l ns)
    startWith (p.file d).encode e.symbol mem ns = some t ∧
      Context c r (params ns) [] ∧ Readable (plan.physical l) (input ns) c (params ns) ∧
      (ok = false → FaultPath mem t (record e.id none 4)) ∧
      (ok → Leads t (r.run c (params ns) [] rest [])) := by
  obtain ⟨start,env,read⟩ := g.entry size arity p.cfg.space.top
  let r := p.ram mem
  let c := (top (p.module d) f).site
  obtain ⟨floor,top,_⟩ := of_decide_eq_true h.space.1
  have high : r.sp ≤ r.mem.size := by
    change p.cfg.space.top ≤ pageSize * mem.pages; rw [size.1]; exact Nat.le_refl _
  have cap := Linear.widen32 (Nat.le_trans high (Linear.mem_cap _))
  have nz : r.sp ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_trans floor top))
  have flow := Wrappers.latch_flow (ls := params ns) (c := c) cap
  rw [beq_eq_false_iff_ne.mpr nz] at flow
  have skip : Leads _ _ := Linear.preflight (r := r) (fs := []) (fun t ht => by
    cases List.mem_singleton.mp ht; exact flow) (Bool.and_eq_true_iff.mp g.latch).1 env
  obtain ⟨pass,fail⟩ := Wrappers.guards_result env (Nat.le_trans (Nat.le_trans floor top) high)
    h.space.2 g.tests arity read (Nat.lt_of_le_of_lt top cap)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g.fields).1).2
  have eq : l.id = e.id := (of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp g.fields).1).1).1
  refine ⟨(h.load size).trans start,env,read,?_,?_⟩
  · intro no
    change FaultPath mem (r.run c (params ns) [] f.body.ops []) _
    rw [g.body,← eq]
    exact Wrappers.FaultPath.before (r := r) skip (fail no)
  · intro yes
    change Leads (r.run c (params ns) [] f.body.ops []) _
    rw [g.body]; exact skip.thenDo (pass yes)

end Oath.Wasm.Structural.Complete
