import Oath.Wasm.Linear.Simulation

/- The host instantiates the serialized module, populates exported memory,
   then invokes the root. The globals, tables, code, and memory limits all
   come from the loaded instance. No execution bound is supplied. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR.Generic (Values Config Execution)
open Oath.Ground (Eventually must Path)
set_option backward.match.sparseCases false

def startWith (bytes : Bytes) (mem : Memory) (ns : List Nat) : Option State := do
  let m ← decode bytes
  let instance' ← Instance.create m
  let allocated ← instance'.memory
  guard (mem.pages == allocated.pages && mem.limit == allocated.limit)
  let loaded := {instance' with memory := some mem}
  loaded.invoke runName (ns.map raw) true

def initial (g : Image) (v : Values) : Config :=
  (.run ⟨g.p.entry,⟨0,0,v⟩,[]⟩,{memory := .empty})

def Admissible (g : Image) (mem : Memory) (ns : List Nat) (v : Values) :=
  mem.pages = g.space.pages ∧ mem.limit = g.space.pages ∧
    ∀ l ∈ g.p.functions, l.id = g.p.entry → Arguments g.space (g.plan l) l mem ns v

variable {g : Image} {bytes source : Bytes} {ns : List Nat} {mem : Memory} {v : Values}
  {m : Module} {o : Answer} {callerEnd : Nat}

theorem instantiate (built : g.build = some m) (valid : m.validated)
    (pages : mem.pages = g.space.pages) (limit : mem.limit = g.space.pages) :
    let r : Ram := ⟨mem,g.space.top,[]⟩
    (∃ blank, Instance.create m = some ({r with mem := blank}.install m) ∧
      blank.pages = mem.pages ∧ blank.limit = mem.limit) ∧
    m.start = none ∧ (r.install m).typesOK ∧ m.allGlobals = [⟨.i64,true⟩] := by
  obtain ⟨root,_,a⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,b⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_,_,c⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨code,_,eq⟩ := Option.bind_eq_some_iff.mp c
  cases eq
  have cap := Nat.le_trans (Nat.le_of_eq limit.symm) mem.capped
  let blank : Memory := ⟨g.space.pages,g.space.pages,Nat.le_refl _,cap,fun _ => 0⟩
  have alloc : Memory.allocate ⟨g.space.pages,some g.space.pages⟩ = some blank := by
    dsimp only [Memory.allocate,Option.elim,id]
    erw [dite_eq_left (And.intro (Nat.le_refl g.space.pages) cap)]
  refine ⟨⟨blank,?_,pages.symm,limit.symm⟩,rfl,?_,rfl⟩
  · unfold Instance.create
    rw [valid]
    dsimp only [moduleOf]
    rw [alloc]
    have wordEq : intWord .i64 g.space.top = raw g.space.top := by
      rw [intWord,BIR.Generic.Integer.encode_nat]
      exact congrArg (word .i64) (Nat.mod_eq_of_lt (widen32 (mem_cap blank)))
    change some (Instance.mk _ (some blank) [intWord .i64 g.space.top] [] [] false []) = _
    rw [wordEq]; rfl
  · change (true && (decide (g.space.pages ≤ mem.pages) && (mem.limit == g.space.pages))) = true
    rw [limit,pages,decide_eq_true (Nat.le_refl _),beq_self_eq_true]; rfl

theorem invoke {e : Entry} {f : Definition} {r : Ram}
    (fresh : r.writes = [])
    (entry : m.entry runName = some e) (closed : e.valid m runName)
    (noneStart : m.start = none) (fn : m.definition e.root = some f)
    (sig : f.sig = signatureOf ns.length)
    (typed : (State.mk (r.install m) result (.run (newFrame f ns) [])).typed) :
    (r.install m).invoke runName (ns.map raw) true =
      some ⟨r.install m,result,.run (newFrame f ns) []⟩ := by
  have args : types (ns.map raw) = f.sig.params := by rw [sig,param_types]
  have make : Frame.make m e.root (ns.map raw) = some (newFrame f ns) := by
    simp only [Frame.make,fn,bind,Option.bind,args,beq_self_eq_true]; rfl
  change Option.filter State.typed (do
    let e ← m.entry runName
    guard (e.valid m runName)
    let f ← Frame.make m e.root (ns.map raw)
    let ctl ← match true,m.start with
      | true,some i => do pure (Control.run (← Frame.make m i []) [f])
      | _,_ => some (Control.run f [])
    return State.mk {r.install m with stores := []} f.fn.sig.effect.push ctl) = _
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_,typed⟩
  simp only [entry,bind,Option.bind,closed,guard,ite_true,Option.pure_def,make,noneStart,newFrame,sig]
  cases r
  cases fresh; rfl

theorem launch (h : emit g = some bytes) (args : Admissible g mem ns v) :
    ∃ m t, decode bytes = some m ∧ staticOK g m ∧
      startWith bytes mem ns = some t ∧ Matches g m mem t (initial g v) := by
  obtain ⟨m,built,_,dec,valid,ok⟩ := emitted h
  obtain ⟨e,entry,checked⟩ := any_some (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨closed,num⟩ := Bool.and_eq_true_iff.mp checked
  have index : number g.p.functions g.p.entry = some e.root := of_decide_eq_true num
  obtain ⟨l,member,id⟩ := found index
  obtain ⟨f,hd,fn,link⟩ := linked ok member (id.symm ▸ index)
  obtain ⟨pages,limit,all⟩ := args
  have inputs := all l member id
  obtain ⟨⟨blank,created,p,q⟩,noneStart,healthy,global⟩ := instantiate built valid pages limit
  let r : Ram := ⟨mem,g.space.top,[]⟩
  have high : r.sp ≤ r.mem.size := by change g.space.top ≤ pageSize * mem.pages; rw [pages]; exact Nat.le_refl _
  obtain ⟨typed,running⟩ := activate (r := r) link (.nil rfl)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 pages high link.enough healthy global inputs
  have sig := link.sig
  rw [← inputs.arity] at sig
  refine ⟨m,⟨r.install m,result,.run (newFrame f ns) []⟩,dec,ok,?_,.inr ⟨_,_,_,rfl,?_,rfl,fun _ _ => rfl⟩⟩
  · simp only [startWith,dec,created,bind,Option.bind,Ram.install,p,q,beq_self_eq_true]
    exact invoke (r := r) rfl entry closed noneStart fn sig typed
  · rw [id] at running; exact running

theorem refinement (h : emit g = some bytes) (args : Admissible g mem ns v)
    (safe : Safe g.p.code (initial g v)) :
    ∃ t, ∃ b : Boundaries g.p.code, startWith bytes mem ns = some t ∧ b.cut t (initial g v) ∧
      (∀ u j, b.aligned u j → ∀ z, Path Step u (rank u+1) z →
        ∃ n k, Path (edge g.p.code) j (n+1) k ∧ b.aligned z k) ∧
      ∀ o, Eventually (must (edge g.p.code)) (fun j => sourceOut j o) (initial g v) →
        Eventually (must Step) (fun u => targetOut u o) t := by
  obtain ⟨m,t,_,ok,init,rel⟩ := launch h args
  let b := boundaries mem ok safe rfl
  have cut : b.cut t (initial g v) := ⟨.start,rel⟩
  exact ⟨t,b,init,cut,fun _ _ h _ => Ground.progress b.bridge h,fun _ => b.exact_result cut⟩

theorem preserve (h : emit g = some bytes) (args : Admissible g mem ns v)
    (run : Eventually (must (edge g.p.code)) (fun j => sourceOut j o) (initial g v)) :
    ∃ t, startWith bytes mem ns = some t ∧ Eventually (must Step)
      (fun u => ∃ j, BIR.Generic.Reachable g.p.code (initial g v) j ∧ sourceOut j o ∧ Final g mem u j) t := by
  obtain ⟨_,t,_,ok,init,rel⟩ := launch h args
  exact ⟨t,init,transfer ok (total_safe run) rfl rel run⟩

theorem execution {e : BIR.Generic.Exit} (h : emit g = some bytes) (args : Admissible g mem ns v)
    (run : Execution g.p.code (initial g v) e) (out : observes e o) :
    ∃ t, startWith bytes mem ns = some t ∧ Eventually (must Step) (fun u => targetOut u o) t := by
  have total := execution_total run out
  obtain ⟨t,_,init,_,_,proof⟩ := refinement h args (total_safe total)
  exact ⟨t,init,proof _ total⟩

theorem returned {n : Nat} (h : emit g = some bytes) (args : Admissible g mem ns v)
    (run : Execution g.p.code (initial g v) (.returned (.word n))) :
    ∃ t, startWith bytes mem ns = some t ∧
      Eventually (must Step) (fun u => n < 2^64 ∧ u.control = .returned [raw n]) t :=
  execution (o := .returned n) h args run (fun _ _ => rfl)

theorem trapped {k : Nat} {origin : BIR.Origin} {caller : Option Nat}
    (h : emit g = some bytes) (args : Admissible g mem ns v)
    (run : Execution g.p.code (initial g v) (.trap k origin caller)) :
    ∃ t, startWith bytes mem ns = some t ∧
      Eventually (must Step) (fun u => ∃ a f, u.trapOK 0 ⟨k,a,f⟩ = true) t :=
  execution (o := .trap k) h args run (fun _ _ => rfl)

theorem correspondence (read : readProgram source callerEnd = some g)
    (built : compile source callerEnd = some bytes) (args : Admissible g mem ns v) :
    ∃ image m, BIR.Generic.V31.decodeModule source = some image ∧
      g.p.entry = image.entry ∧ g.p.code = image.image.code ∧
      encode m = some bytes ∧ decode bytes = some m ∧ m.validated ∧
      ∀ e o, Execution image.image.code (initial g v) e → observes e o →
        ∃ t, startWith bytes mem ns = some t ∧ Eventually (must Step) (fun u => targetOut u o) t := by
  obtain ⟨image,_,m,dec,reader,id,code,h,_,enc,decoded,valid⟩ := compiled built
  cases Option.some.inj (reader.symm.trans read)
  refine ⟨image,m,dec,id,code,enc,decoded,valid,?_⟩
  rw [← code]
  exact fun _ _ run out => execution h args run out

end Oath.Wasm.Structural.Linear
