import Oath.Wasm.LLVM.Fallback.Simulation

/- Single-export slice folds use Complete's raw word ABI, memory,
   section encoder and independent parser and type checker. All
   three words (pointer, length, gain bits) are passed as i64. -/
namespace Oath.Wasm.Structural.Complete.Fold
open BIR.Opt.Release (Arg)
open Linear (Ram Context Cells)
open Ground (Eventually must Path)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def entry (id : Nat) (name : Bytes) : Wrappers.EntrySpec :=
  ⟨id,name,[(0,.view none),(1,.word 32)]⟩

def signature (m : BIR.Generic.V31.Module) (name : Bytes) : Bool := Id.run do
  let [frame] := m.frames.filter (·.fn.id == m.entry) | return false
  let f := frame.fn
  let [a,b] := f.params | return false
  let some ⟨.slice,.float 32⟩ := BIR.Generic.Entry.parameter m f a | return false
  let some ⟨.value,.float 32⟩ := BIR.Generic.Entry.parameter m f b | return false
  let some (.float 32) := BIR.Generic.V31.nth m.types f.result | return false
  return Linear.signatureOK f && decide (a.slot = 0 ∧ b.slot = 1 ∧ f.tail.exportName = some name)

def pages := 32
def ram (mem : Memory) := Ram.mk mem (pageSize * pages) []
def layout : Layout := ⟨0,3,3,0⟩

def Plan.fn (g : Plan) : Definition :=
  let n := max 9 (max g.init.map.top (max g.body.map.top g.last.map.top))
  ⟨0,1,signatureOf 3,⟨[(n-3,.i64)],g.code⟩⟩

def Plan.file (g : Plan) (name : Bytes) : File :=
  ⟨false,pages,[⟨name,.func,0⟩,⟨memoryName,.memory,0⟩],[],[],[(g.fn.sig,g.fn.body)]⟩

def Plan.site (g : Plan) (name : Bytes) : Site := ⟨(g.file name).module,g.fn,[]⟩

def Plan.well (g : Plan) (name : Bytes) :=
  let c := g.site name
  (g.file name).fits && (g.file name).typed &&
    decide (c.m.exported name = some 0) && (c.m.definition c.fn.index == some c.fn) &&
    layout.matchesFn c && c.ready g.code [] && g.ready c

def build (m : BIR.Generic.V31.Module) (name : Bytes) : Option Plan := do
  guard (signature m name)
  let g ← lower m.image.code m.entry
  guard (g.valid m.image.code && g.well name)
  return g

def emit (m : BIR.Generic.V31.Module) (name : Bytes) :=
  (build m name).map fun g => (g.file name).encode

def check (m : BIR.Generic.V31.Module) (name bytes : Bytes) :=
  (build m name).any fun g => decide (bytes = (g.file name).encode ∧
    validate bytes = some (g.file name).module)

variable {m : BIR.Generic.V31.Module} {g : Plan} {name bytes : Bytes} {mem : Memory}
  {b gain : Nat} {xs : List Nat}

theorem built (h : build m name = some g) :
    signature m name ∧ Source m.image.code m.entry g ∧ g.valid m.image.code ∧ g.well name := by
  obtain ⟨sig,more⟩ := guarded h
  obtain ⟨_,src,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ok,eq⟩ := guarded more
  cases eq
  exact ⟨sig,lowered src,Bool.and_eq_true_iff.mp ok⟩

theorem decoded (h : g.well name) :
    decode (g.file name).encode = some (g.file name).module ∧
    validate (g.file name).encode = some (g.file name).module := by
  simp only [Plan.well,Bool.and_eq_true_iff] at h
  exact validator_complete rfl h.1.1.1.1.1.1 h.1.1.1.1.1.2

theorem binding : check m name bytes ↔ emit m name = some bytes := by
  simp only [check,Option.any_eq_true,decide_eq_true_eq,emit,Option.map_eq_some_iff]
  exact ⟨fun ⟨g,b,eq,_⟩ => ⟨g,b,eq.symm⟩,fun ⟨g,b,eq⟩ =>
    ⟨g,b,eq.symm,eq ▸ (decoded (built b).2.2.2).2⟩⟩

def Input (mem : Memory) (b : Nat) (xs : List Nat) (gain : Nat) :=
  mem.pages = pages ∧ mem.limit = pages ∧
  BIR.Opt.Release.accepts .web (.view none) (.view b xs) ∧ gain < 2^32 ∧
  Cells mem b .full xs.length (BIR.Generic.sliceWord xs)

theorem loadFile (h : g.well name) (size : mem.pages = pages) (limit : mem.limit = pages)
    (ns : List Nat) :
    startWith (g.file name).encode name mem ns =
      invoke ((ram mem).install (g.file name).module) name ns := by
  have val := (Option.filter_eq_some_iff.mp (decoded h).2).2
  let blank : Memory := ⟨pages,pages,Nat.le_refl _,by decide,fun _ => 0⟩
  have created : Instance.create (g.file name).module =
      some ((ram blank).install (g.file name).module) := by
    rw [Instance.create,val]; rfl
  have abi : (g.file name).module.start = none ∧ ((g.file name).module.imports = [] ∨
      ((g.file name).module.imports = Heap.imports ∧
        (g.file name).module.types.head? = some (signatureOf 3))) := ⟨rfl,.inl rfl⟩
  simp only [startWith,(decoded h).1,bind,Option.bind,guard,ite_eq_left abi,created,
    Ram.install,ram,blank,size,limit]; rfl

theorem launch (h : build m name = some g) (input : Input mem b xs gain) (mode : BIR.Mode) :
    ∃ t, startWith (g.file name).encode name mem [b,xs.length,gain] = some t ∧
      Eventually (must Step) (Result m.image.code
        ((entry m.entry name).start [.view b xs,.word gain] mode) mem) t := by
  obtain ⟨_,src,valid,well⟩ := built h
  obtain ⟨size,limit,view,small,cells⟩ := input
  obtain ⟨_,le,ext,_⟩ := BIR.Opt.Release.web_extent (base := b) (n := xs.length)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp view).1).1
  have ptr := Linear.widen32 (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_lt ext))
  have cap := Nat.lt_of_le_of_lt le (by decide : 536870911 < 2^64)
  let ns := [b,xs.length,gain]
  have words : ∀ a ∈ ns, a < 2^64 := by
    simp only [ns,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl)
    · exact ptr
    · exact cap
    · exact Linear.widen32 (Nat.le_of_lt small)
  rw [loadFile well size limit]
  simp only [Plan.well,Bool.and_eq_true_iff,decide_eq_true_eq] at well
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,exported⟩,defn⟩,sig⟩,first⟩,ready⟩ := well
  obtain ⟨read,_,bindings,inputs⟩ := installed sig rfl words
  have healthy : ((ram mem).install (g.site name).m).typesOK := by
    change (true && (decide (pages ≤ mem.pages) && (mem.limit == pages))) = true
    rw [size,limit]; rfl
  have ctx : Context (g.site name) (ram mem) (params ns) [] :=
    ⟨healthy,rfl,defn,bindings,inputs,rfl⟩
  have call := invoke_frame (e := entry m.entry name) (f := g.fn) (ns := ns)
    (r := ram mem) exported rfl rfl rfl (ctx.typed (xs := []) first)
  let e := (entry m.entry name).start [.view b xs,.word gain] mode
  let s : Src := ⟨m.entry,⟨0,0,fun
    | .reg _ => none
    | .slot i => ([(0,Arg.view b xs),(1,Arg.word gain)].lookup i).map Arg.datum⟩,[]⟩
  exact ⟨_,call,execute (s := s) src valid ready ctx ⟨ptr,cap,ext,cells,small⟩
    (read.get (x := .slot 0) (n := b) rfl).2.2
    (read.get (x := .slot 1) (n := xs.length) rfl).2.2
    (read.get (x := .slot 2) (n := gain) rfl).2.2 rfl rfl rfl rfl e.2⟩

def Refines (m : BIR.Generic.V31.Module) (name bytes : Bytes) :=
  signature m name ∧ ∃ g, build m name = some g ∧ bytes = (g.file name).encode ∧
    validate bytes = some (g.file name).module ∧
    ∀ mem b xs gain, Input mem b xs gain → ∀ mode,
      ∃ t, startWith bytes name mem [b,xs.length,gain] = some t ∧
        let target := Result m.image.code ((entry m.entry name).start [.view b xs,.word gain] mode) mem
        Eventually (must Step) target t ∧
        ∀ n u, Path Step t n u → (∀ v, ¬Step u v) → target u

theorem correspondence (ok : check m name bytes) : Refines m name bytes := by
  obtain ⟨g,h,rfl⟩ := Option.map_eq_some_iff.mp (binding.mp ok)
  refine ⟨(built h).1,g,h,rfl,(decoded (built h).2.2.2).2,?_⟩
  intro mem b xs gain input mode
  obtain ⟨t,start,run⟩ := launch h input mode
  exact ⟨t,start,run,fun _ _ path stop =>
    Float.terminal_goal run (fun _ ⟨⟨_,_,out⟩,_⟩ _ => target_final out) path stop⟩

end Oath.Wasm.Structural.Complete.Fold
