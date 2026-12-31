import Oath.Wasm.Simulation

namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

variable {p : Program} {m : Module} {ns : List Nat} {bytes : Bytes}

def initial (p : Program) (ns : List Nat) : BIR.Generic.Config :=
  (.run ⟨p.entry,⟨0,0,input ns⟩,[]⟩,{memory := .empty})

def Admissible (p : Program) (ns : List Nat) :=
  (∀ n ∈ ns, n < 2^64) ∧ ∀ l ∈ p.functions, l.id = p.entry → ns.length = l.arity

theorem found {fs : List Layout} {id i : Nat} (num : number fs id = some i) :
    ∃ l ∈ fs, l.id = id := by
  obtain ⟨⟨l,j⟩,get,_⟩ := Option.map_eq_some_iff.mp num
  have mem := List.mem_of_find?_eq_some get
  have f := List.find?_some get
  refine ⟨l,?_,Nat.eq_of_beq_eq_true f⟩
  suffices ∀ n, (l,j) ∈ fs.zipIdx n → l ∈ fs from this 0 mem
  clear mem get num
  induction fs with
  | nil => intro _ h; contradiction
  | cons g rest ih =>
    intro n h
    rcases List.mem_cons.mp h with eq|tail
    · cases eq; exact .head _
    · exact .tail _ (ih _ tail)

theorem instantiate (built : p.build = some m) (valid : m.validated = true) :
    Instance.create m = some (store m) ∧ m.start = none := by
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,b⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_,_,c⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp c
  cases eq
  refine ⟨?_,rfl⟩
  unfold Instance.create
  rw [valid]
  rfl

theorem invoke {e : Entry} {f : Definition}
    (entry : m.entry runName = some e) (closed : e.valid m runName = true)
    (noneStart : m.start = none) (fn : m.definition e.root = some f)
    (sig : f.sig = signatureOf ns.length)
    (typed : (State.mk (store m) result (.run (newFrame f ns) [])).typed = true) :
    (store m).invoke runName (ns.map raw) true =
      some ⟨store m,result,.run (newFrame f ns) []⟩ := by
  have args : types (ns.map raw) = f.sig.params := by
    rw [sig]
    suffices ∀ xs : List Nat, types (xs.map raw) = (signatureOf xs.length).params from this ns
    intro xs
    induction xs with
    | nil => rfl
    | cons n rest ih =>
      change Val.i64::types (rest.map raw) = _
      rw [ih]; rfl
  have make : Frame.make m e.root (ns.map raw) = some (newFrame f ns) := by
    simp only [Frame.make,fn,bind,Option.bind,args,beq_self_eq_true]; rfl
  change Option.filter State.typed (do
    let e ← m.entry runName
    guard (e.valid m runName)
    let f ← Frame.make m e.root (ns.map raw)
    let ctl ← match true,m.start with
      | true,some i => do pure (Control.run (← Frame.make m i []) [f])
      | _,_ => some (Control.run f [])
    return State.mk (store m) f.fn.sig.effect.push ctl) = _
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_,typed⟩
  simp only [entry,bind,Option.bind,closed,guard,ite_true,Option.pure_def,make,noneStart,newFrame,sig]
  rfl

theorem launch (h : emit p = some bytes) (args : Admissible p ns) :
    ∃ m t, decode bytes = some m ∧ staticOK p m = true ∧
      start bytes runName (ns.map raw) = some t ∧ Matches p m t (initial p ns) := by
  obtain ⟨m,built,_,dec,valid,ok,root⟩ := emitted h
  obtain ⟨e,entry,checked⟩ := any_some root
  obtain ⟨closed,num⟩ := Bool.and_eq_true_iff.mp checked
  have index : number p.functions p.entry = some e.root := of_decide_eq_true num
  obtain ⟨l,mem,id⟩ := found index
  obtain ⟨f,hd,fn,link⟩ := linked ok mem (id.symm ▸ index)
  obtain ⟨typed,running⟩ := activate ok link .nil (args.2 l mem id) args.1
  obtain ⟨installed,noStart⟩ := instantiate built valid
  have sig : f.sig = signatureOf ns.length := by
    rw [args.2 l mem id]
    exact Active.sig (c := (top m f).site) (h := hd) (p := p) (m := m) ⟨rfl,link⟩
  refine ⟨m,⟨store m,result,.run (newFrame f ns) []⟩,dec,ok,?_,.inr ⟨_,_,rfl,?_⟩⟩
  · simp only [start,dec,installed,bind,Option.bind]
    exact invoke entry closed noStart fn sig typed
  · rw [id] at running
    exact running

end Oath.Wasm.Structural
