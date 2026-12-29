import Oath.Wasm.Wrappers.Emit

namespace Oath.Wasm.Structural.Wrappers
open Linear
set_option backward.match.sparseCases false

variable {g : Image} {b : Table} {m : Module} {l : Layout} {e : EntrySpec}
  {ep : Option EntrySpec} {a : Caller} {f : Definition} {h : Point} {i : Nat}
  {entries : List EntrySpec} {others : List Sibling} {bs source : Bytes}

theorem emitted (ok : emit g entries others = some bs) :
    ∃ m, build g entries others = some m ∧ encode m others = some bs ∧
      decode bs = some m ∧ m.validated ∧ linkedOK g (table g others.length entries) m := by
  obtain ⟨m,built,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bytes,enc,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨both,eq⟩ := guarded done
  cases eq
  obtain ⟨test,link⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨dec,valid⟩ := Option.filter_eq_some_iff.mp (of_decide_eq_true test)
  exact ⟨m,built,enc,dec,valid,link⟩

theorem binding {other : Bytes} (ok : emit g entries others = some bs)
    (test : check g entries others other) : other = bs :=
  Option.some.inj ((of_decide_eq_true test).symm.trans ok)

theorem compiled {names : List BIR.Generic.V31.Named} {endAt : Nat}
    (ok : compile source names others endAt = some bs) :
    ∃ image g entries m, BIR.Generic.V31.decodeModule source = some image ∧
      Linear.readProgram source endAt = some g ∧ g.p.code = image.image.code ∧
      names.mapM (BIR.Opt.Release.exportAt image) = some entries ∧
      emit g entries others = some bs ∧ build g entries others = some m ∧
      encode m others = some bs ∧ decode bs = some m ∧ m.validated := by
  obtain ⟨image,dec,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨es,named,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨g,read,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,eq,_,code⟩ := read_code read
  cases Option.some.inj (eq.symm.trans dec)
  obtain ⟨m,built,enc,back,valid,_⟩ := emitted done
  exact ⟨_,g,es,m,dec,read,code,named,done,built,enc,back,valid⟩

theorem assembled (ok : build g entries others = some m) :
    let b := table g others.length entries
    ∃ siblings checked, others.mapM Sibling.read = some siblings ∧ pieces g b = some checked ∧
      m = moduleAt g b others siblings checked ∧
      ∀ f ∈ siblings, ∀ op ∈ f.ops, ∀ i ∈ m.targets op, i < others.length := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨siblings,read,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨checked,defs,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨test,eq⟩ := guarded done
  cases eq
  exact ⟨_,_,read,defs,rfl,fun _ hf _ ho _ hi => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test _ hf) _ ho) _ hi)⟩

theorem sibling_count {siblings : List Body} (read : others.mapM Sibling.read = some siblings) :
    siblings.length = others.length := by
  induction others generalizing siblings with
  | nil => cases read; rfl
  | cons s ss ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq; exact congrArg Nat.succ (ih tail)

-- This equality is about the final code section including body lengths,
-- not equality of two re-encodings of the siblings' decoded syntax.
theorem preserved (ok : emit g entries others = some bs) :
    ∃ m siblings start tail, decode bs = some m ∧
      others.mapM Sibling.read = some siblings ∧ m.code.take others.length = siblings ∧
      m.types.take others.length = others.map Sibling.sig ∧
      bs = start ++ sectionBytes 10 (uleb 5 m.code.length ++ others.flatMap Sibling.bytes ++ tail) ∧
      ∀ f ∈ siblings, ∀ op ∈ f.ops, ∀ i ∈ m.targets op, i < others.length := by
  obtain ⟨m,built,enc,dec,_⟩ := emitted ok
  obtain ⟨siblings,checked,read,_,rfl,closed⟩ := assembled built
  have len := sibling_count read
  unfold encode at enc
  simp only [moduleAt] at enc
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp enc
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  refine ⟨_,_,_,_,dec,read,?_,?_,rfl,closed⟩
  · change (siblings ++ _).take others.length = siblings
    rw [← len,List.take_left]
  · change (others.map Sibling.sig ++ _).take others.length = _
    exact List.take_left' (by simp)

theorem indices (ok : build g entries others = some m) :
    m.imports = [] ∧ m.start = none ∧ m.allGlobals = [⟨.i64,true⟩] ∧
    m.allMemories = [⟨g.space.pages,some g.space.pages⟩] ∧
    m.globals = [(⟨.i64,true⟩,.int64 g.space.top)] ∧
    m.allFunctions = List.range m.types.length ∧
    (⟨memoryName,.memory,0⟩ : Export) ∈ m.exports := by
  obtain ⟨_,_,_,_,rfl,_⟩ := assembled ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,List.mem_append_right _ (.head _)⟩

theorem closure (ok : emit g entries others = some bs) (mem : e ∈ entries) :
    let b := table g others.length entries
    ∃ m, ∃ entry : Entry, decode bs = some m ∧ entry.Closed m e.symbol ∧ entry.root = b.root e ∧
      ∀ f ∈ entry.members, others.length ≤ f.index ∧
        (f.index < others.length+1+b.calls.length ∨ f.index = entry.root) := by
  obtain ⟨m,_,_,dec,_,link⟩ := emitted ok
  obtain ⟨_,_,found⟩ := any_some (List.all_eq_true.mp (Bool.and_eq_true_iff.mp link).2 e mem)
  obtain ⟨entry,hit,test⟩ := any_some found
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨_,valid⟩,root⟩,bounds⟩,_⟩ := test
  have rd : readEntry bs e.symbol = some entry := by
    simp only [readEntry,dec,bind,Option.bind]
    exact Option.filter_eq_some_iff.mpr ⟨hit,valid⟩
  obtain ⟨_,eq,closed⟩ := entry_closure rd
  cases Option.some.inj (eq.symm.trans dec)
  refine ⟨_,_,dec,closed,root,?_⟩
  intro f hf
  have range := List.all_eq_true.mp bounds _ hf
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at range
  exact range

def remaining (g : Image) (b : Table) (ep : Option EntrySpec) (l : Layout) (f : Definition) :=
  f.body.ops.drop (prologue g l b.handler ep).length

structure Checked (g : Image) (b : Table) (m : Module) (a : Caller) (ep : Option EntrySpec)
    (l : Layout) (f : Definition) (h : Point) : Prop where
  valid : (m.definition f.index == some f) = true
  shape : ((g.plan l).physical l).matchesFn (top m f).site
  arity : l.arity ≤ l.slots
  charged : (g.plan l).size ≤ (g.plan l).budget
  enough : g.space.floor+(g.plan l).budget ≤ g.space.top
  locals : ∀ i, i ≤ ((g.plan l).physical l).pc → (top m f).site.ty i = some .i64
  initial : (g.p.blocks l).contains 0
  blocks : (g.p.blocks l).all (armOK g b a l h)
  first : (top m f).site.ready f.body.ops []
  body : f.body.ops = prologue g l b.handler ep ++ remaining g b ep l f
  gates : prologueOK g l b.handler (top m f).site (remaining g b ep l f) ep
  loop :
    let c := (top m f).site
    let alloc := spChange 0x7d (g.plan l).size
    ∃ tail, remaining g b ep l f = ops alloc ++ .loop .empty::tail ∧
      ready c (.loop .empty::tail) alloc ∧ c.ready (.loop .empty::tail) [] ∧
      (Point.mk c tail).inside true true = some h

theorem checked (ok : bodyOK g b m a ep l i) :
    ∃ f h, m.definition i = some f ∧ Checked g b m a ep l f h := by
  obtain ⟨fn,defn,check⟩ := any_some ok
  obtain ⟨hd,head,test⟩ := any_some check
  simp only [Bool.and_eq_true_iff] at test
  obtain ⟨⟨⟨⟨⟨frame,valid⟩,shape⟩,tys⟩,initial⟩,blocks⟩ := test
  obtain ⟨arity,budget,space⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp frame).1
  delta headerAt at head
  dsimp only at head
  generalize fn.body.ops.drop _ = xs at head
  cases xs <;> try contradiction
  next op tail =>
    cases op <;> try contradiction
    next ty =>
      cases ty <;> try contradiction
      obtain ⟨body,rest⟩ := guarded head
      obtain ⟨ready,inside⟩ := guarded rest
      simp only [Bool.and_eq_true_iff] at ready
      obtain ⟨⟨⟨first,prefixOK⟩,alloc⟩,loop⟩ := ready
      refine ⟨_,_,defn,valid,shape,arity,budget,space,fun _ le => of_decide_eq_true
        (List.all_eq_true.mp tys _ (List.mem_range.mpr (Nat.lt_succ_of_le le))),
        initial,blocks,first,?_,?_,?_⟩
      · rw [remaining,body,List.drop_left]
      · rw [remaining,body,List.drop_left]; exact prefixOK
      · exact ⟨tail,by rw [remaining,body,List.drop_left],alloc,loop,inside⟩

theorem private_link {o : BIR.Origin} {id : Nat} (ok : linkedOK g b m)
    (key : (i,id,o) ∈ b.calls) (mem : l ∈ g.p.functions) (index : number g.p.functions l.id = some i) :
    ∃ f h, m.definition (b.call (i,id,o)) = some f ∧ Checked g b m (some (id,o)) none l f h := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have one := List.all_eq_true.mp (List.all_eq_true.mp all _ key) _ mem
  exact checked ((Bool.or_eq_true _ _).mp one |>.resolve_left fun h => of_decide_eq_true h index)

theorem public_link (ok : linkedOK g b m) (mem : e ∈ b.exports) :
    ∃ l entry f h, exportLayout g e = some l ∧ consistent (g.plan l) l e ∧
      m.entry e.symbol = some entry ∧ entry.valid m e.symbol ∧ entry.root = b.root e ∧
      m.definition entry.root = some f ∧ Checked g b m none (some e) l f h := by
  obtain ⟨l,found,more⟩ := any_some (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem)
  obtain ⟨entry,hit,test⟩ := any_some more
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨sig,valid⟩,root⟩,_⟩,body⟩ := test
  obtain ⟨f,h,fn,good⟩ := checked body
  exact ⟨_,_,_,_,found,sig,hit,valid,root,fn,good⟩

end Oath.Wasm.Structural.Wrappers
