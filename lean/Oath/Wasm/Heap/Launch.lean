import Oath.Wasm.Heap.Step

/- The closed entry API deliberately has no imported call rule. For the
   open entry, require the exact import table and signature, perform
   ordinary instantiation, resolve the export, and check its first frame.
   The caller may preload arbitrary bytes without changing the limits. -/
namespace Oath.Wasm.Structural.Heap
open Linear
set_option backward.match.sparseCases false

def startWith (bs : Bytes) (mem : Memory) (ns : List Nat) : Option State := do
  let m ← decode bs
  guard (m.imports = imports ∧ m.types.head? = some (signatureOf 3) ∧ m.start = none)
  let instance' ← Instance.create m
  let blank ← instance'.memory
  guard (mem.pages == blank.pages && mem.limit == blank.limit)
  let i ← m.exported runName
  let f ← Frame.make m i (ns.map raw)
  let t := State.mk {instance' with memory := some mem} result (.run f [])
  guard t.typed
  return t

def blank : Memory := ⟨pages,pages,Nat.le_refl _,by decide,fun _ => 0⟩

def Admissible (g : Image) (mem : Memory) (ns : List Nat) :=
  mem.pages = pages ∧ mem.limit = pages ∧ ns.length = g.arity ∧ ∀ n ∈ ns, n < 2^64

variable {g : Image} {bs : Bytes} {mem : Memory} {ns : List Nat}
  {m : Module} {parts : List Part} {f : Definition} {c : Site}

theorem instantiate (valid : (moduleOf g parts).validated) :
    Instance.create (moduleOf g parts) =
      some ((Ram.mk blank stackTop []).install (moduleOf g parts)) := by
  rw [Instance.create,valid]; rfl

theorem healthy (ps : mem.pages = pages) (lim : mem.limit = pages) :
    ((Ram.mk mem stackTop []).install (moduleOf g parts)).typesOK := by
  change (true && (decide (pages ≤ mem.pages) && (mem.limit == pages))) = true
  rw [ps,lim]; rfl

theorem inputs (read : Readable g.layout (input ns) c (params ns)) (len : ns.length = g.arity) :
    Live (arguments g.arity) c (params ns) mem (input ns) := by
  refine ⟨Nat.le_refl _,by exact (by decide : literals ≤ heapStart),?_⟩
  rintro (_|i) t get
  · contradiction
  · change (if i < g.arity then some (Item.num (.localAt i)) else none) = some t at get
    split at get
    · next lt =>
      cases get
      obtain ⟨z,hit⟩ := lookup_exists (len.symm ▸ lt : i < ns.length)
      have eq : input ns (.slot i) = some (.word z) := by rw [input,hit]; rfl
      obtain ⟨_,eq',small,_,ty,has⟩ := read _ _ eq
      cases eq'
      exact ⟨by nofun,_,eq,z,rfl,small,lt,ty,has⟩
    · contradiction

theorem invoke (dec : decode bs = some m) (abi : bound m) (noStart : m.start = none)
    (init : Instance.create m = some ((Ram.mk blank stackTop []).install m))
    (ps : mem.pages = pages) (lim : mem.limit = pages) (ex : m.exported runName = some 3)
    (fn : m.definition 3 = some f) (sig : f.sig = signatureOf ns.length)
    (ok : (State.mk ((Ram.mk mem stackTop []).install m) result (.run (newFrame f ns) [])).typed) :
    startWith bs mem ns = some ⟨(Ram.mk mem stackTop []).install m,result,.run (newFrame f ns) []⟩ := by
  have args : types (ns.map raw) = f.sig.params := by rw [sig,param_types]
  have make : Frame.make m 3 (ns.map raw) = some (newFrame f ns) := by
    simp only [Frame.make,fn,bind,Option.bind,args,beq_self_eq_true]; rfl
  have ready : (State.mk {((Ram.mk blank stackTop []).install m) with memory := some mem}
      result (.run (newFrame f ns) [])).typed := ok
  simp only [startWith,dec,init,bind,Option.bind,abi.1,abi.2,noStart,ex,make,guard,ready]
  simp only [Ram.install,blank,lim,ps,beq_self_eq_true]
  rfl

theorem launch (h : emit g = some bs) (args : Admissible g mem ns) :
    ∃ t, startWith bs mem ns = some t ∧
      Matches g.p mem t (Structural.initial g.p ns) := by
  obtain ⟨parts,trace,_,dec,valid,ok⟩ := emitted h
  obtain ⟨f,fn,link⟩ := any_some ok
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at link
  obtain ⟨⟨⟨⟨⟨ex,code⟩,defn⟩,layout⟩,start⟩,ready⟩ := link
  obtain ⟨ps,lim,len,small⟩ := args
  let m := moduleOf g parts
  let r := Ram.mk mem stackTop []
  let c := (top m f).site
  have sig : f.sig = signatureOf g.arity := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1).1
  have abi : bound m := ⟨rfl,rfl⟩
  obtain ⟨read,_,bindings,paramsOK⟩ := installed (ns := ns) layout len small
  have calls : Frame.callers c.m result c.fn.sig.effect.push [] := by
    change Frame.callers m result f.sig.effect.push [] = true
    rw [sig]; rfl
  have env : Context c r (params ns) [] := ⟨healthy ps lim,rfl,defn,bindings,paramsOK,calls⟩
  have win : Window mem r := ⟨by change heapStop ≤ pageSize * mem.pages; rw [ps]; decide,rfl,.refl ..⟩
  refine ⟨_,invoke dec abi rfl (instantiate valid) ps lim ex fn (by rw [len,sig])
    (env.typed (xs := []) start),.inr ⟨_,_,rfl,?_⟩⟩
  change Running g.p mem (r.run c (params ns) [] f.body.ops []) _
  rw [code]
  exact .atRow (fuel := g.count) ⟨abi,_,sig⟩ env win (inputs read len) rfl trace ready

end Oath.Wasm.Structural.Heap
