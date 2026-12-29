import Oath.Wasm.Wrappers.Simulation

namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR.Opt.Release (Arg)
set_option backward.match.sparseCases false

def startWith (bs key : Bytes) (mem : Memory) (ns : List Nat) : Option State := do
  let m ← decode bs
  let inst ← Instance.create m
  let allocated ← inst.memory
  guard (mem.pages == allocated.pages && mem.limit == allocated.limit)
  let loaded := {inst with memory := some mem}
  loaded.invoke key (ns.map raw) true

def Sized (g : Image) (mem : Memory) := mem.pages = g.space.pages ∧ mem.limit = g.space.pages

variable {g : Image} {m : Module} {mem : Memory} {ns : List Nat} {e : EntrySpec}
  {entries : List EntrySpec} {others : List Sibling} {bs : Bytes} {l : Layout}

theorem instantiate (built : build g entries others = some m) (valid : m.validated)
    (size : Sized g mem) :
    let r : Ram := ⟨mem,g.space.top,[]⟩
    (∃ blank, Instance.create m = some ({r with mem := blank}.install m) ∧
      blank.pages = mem.pages ∧ blank.limit = mem.limit) ∧
    m.start = none ∧ (r.install m).typesOK ∧ m.allGlobals = [⟨.i64,true⟩] := by
  obtain ⟨_,_,_,_,rfl,_⟩ := assembled built
  obtain ⟨pages,limit⟩ := size
  have cap := Nat.le_trans (Nat.le_of_eq limit.symm) mem.capped
  let blank : Memory := ⟨g.space.pages,g.space.pages,Nat.le_refl _,cap,fun _ => 0⟩
  have alloc : Memory.allocate ⟨g.space.pages,some g.space.pages⟩ = some blank := by
    dsimp only [Memory.allocate,Option.elim,id]
    erw [dite_eq_left (And.intro (Nat.le_refl g.space.pages) cap)]
  refine ⟨⟨blank,?_,pages.symm,limit.symm⟩,rfl,?_,rfl⟩
  · unfold Instance.create
    rw [valid]
    dsimp only [moduleAt]
    rw [alloc]
    have wordEq : intWord .i64 g.space.top = raw g.space.top := by
      rw [intWord,BIR.Generic.Integer.encode_nat]
      exact congrArg (word .i64) (Nat.mod_eq_of_lt (widen32 (mem_cap blank)))
    change some (Instance.mk _ (some blank) [intWord .i64 g.space.top] [] [] false []) = _
    rw [wordEq]; rfl
  · change (true && (decide (g.space.pages ≤ mem.pages) && (mem.limit == g.space.pages))) = true
    rw [limit,pages,decide_eq_true (Nat.le_refl _),beq_self_eq_true]; rfl

theorem invoke {key : Bytes} {entry : Entry} {f : Definition} {r : Ram}
    (fresh : r.writes = []) (hit : m.entry key = some entry) (closed : entry.valid m key)
    (noneStart : m.start = none) (fn : m.definition entry.root = some f)
    (sig : f.sig = signatureOf ns.length) (typed : (startFrame m f ns r []).typed) (init : Bool) :
    (r.install m).invoke key (ns.map raw) init = some (startFrame m f ns r []) := by
  have args : types (ns.map raw) = f.sig.params := by rw [sig,param_types]
  have make : Frame.make m entry.root (ns.map raw) = some (newFrame f ns) := by
    simp only [Frame.make,fn,bind,Option.bind,args,beq_self_eq_true]; rfl
  change Option.filter State.typed (do
    let e ← m.entry key
    guard (e.valid m key)
    let f ← Frame.make m e.root (ns.map raw)
    let ctl ← match init,m.start with
      | true,some i => do pure (Control.run (← Frame.make m i []) [f])
      | _,_ => some (Control.run f [])
    return State.mk {r.install m with stores := []} f.fn.sig.effect.push ctl) = _
  apply Option.filter_eq_some_iff.mpr
  refine ⟨?_,typed⟩
  simp only [hit,bind,Option.bind,closed,guard,ite_true,Option.pure_def,make,noneStart,newFrame,sig]
  cases r
  cases fresh; cases init <;> rfl

theorem consistent.id (sig : consistent (g.plan l) l e) : l.id = e.id :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).1).1

-- A raw entry has both continuations. Only the successful one asks for
-- source data in memory. An invalid descriptor can point anywhere.
theorem launch (ok : emit g entries others = some bs) (has : e ∈ entries)
    (find : exportLayout g e = some l) (size : Sized g mem) (arity : Arity (g.plan l) l ns) :
    let b := table g others.length entries
    ∃ m t, decode bs = some m ∧ linkedOK g b m ∧ startWith bs e.symbol mem ns = some t ∧
      (acceptsAll g l e ns = false → FaultPath mem t (record e.id none 4)) ∧
      (acceptsAll g l e ns → ∀ args, Packed g l e mem ns args → ∀ mode,
        Aligned g b m e.id mem t (e.start args mode)) := by
  obtain ⟨m,built,_,dec,valid,linked⟩ := emitted ok
  obtain ⟨_,entry,f,h,found,sig,hit,closed,_,fn,link⟩ := public_link linked (e := e) has
  cases Option.some.inj (found.symm.trans find)
  obtain ⟨⟨blank,created,p,q⟩,noneStart,healthy,global⟩ := instantiate built valid size
  let b := table g others.length entries
  let r : Ram := ⟨mem,g.space.top,[]⟩
  let c := (top m f).site
  have same := consistent.id sig
  have stack : Chain g b m e.id l.id r [] [] := .nil same rfl
  obtain ⟨env,typed,reads⟩ := prepare link stack healthy global arity
  have ty := link.sig
  rw [← arity.1] at ty
  have space := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp linked).1).1
  obtain ⟨bounds,coldLink⟩ := Bool.and_eq_true_iff.mp space
  obtain ⟨floor,top,_⟩ := of_decide_eq_true bounds
  have high : r.sp ≤ r.mem.size := by
    change g.space.top ≤ pageSize * mem.pages; rw [size.1]; exact Nat.le_refl _
  have cap := widen32 (Nat.le_trans high (mem_cap _))
  have nonzero : r.sp ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_trans floor top))
  have test : Flow c r (params ns) [] latch r (params ns) [flag 0] := by
    have flow := latch_flow (ls := params ns) (c := c) cap
    rw [beq_eq_false_iff_ne.mpr nonzero] at flow; exact flow
  obtain ⟨latchCheck,checks⟩ := Bool.and_eq_true_iff.mp link.gates
  have skip : Leads _ _ := preflight (r := r) (fs := []) (fun t ht => by
    cases List.mem_singleton.mp ht; exact test) (Bool.and_eq_true_iff.mp latchCheck).1 env
  obtain ⟨pass,fail⟩ := guards_result env (Nat.le_trans (Nat.le_trans floor top) high)
    coldLink checks arity reads (Nat.lt_of_le_of_lt top cap)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).2
  refine ⟨m,startFrame m f ns r [],dec,linked,?_,?_,?_⟩
  · simp only [startWith,dec,created,bind,Option.bind,Ram.install,p,q,beq_self_eq_true]
    exact invoke (r := r) rfl hit closed noneStart fn ty typed true
  · intro no
    change FaultPath mem (r.run c (params ns) [] f.body.ops []) _
    rw [link.body,prologue,List.append_assoc,← same]
    exact FaultPath.before (r := r) skip (fail no)
  · intro yes args rep mode
    have lead : Leads (startFrame m f ns r [])
        (r.run c (params ns) [] (remaining g b (some e) l f) []) := by
      change Leads (r.run c (params ns) [] f.body.ops []) _
      rw [link.body,prologue,List.append_assoc]
      exact skip.thenDo (pass yes)
    have active := activate link stack bounds size.1 high link.enough
      (before := mem) (fun _ _ => rfl) env (rep.arguments sig yes) lead
    rw [same] at active
    exact .live active

-- Model a direct engine call even if the host discarded the poison
-- flag. All checked entries consult the same non-exported zero latch.
theorem reentry (ok : emit g entries others = some bs) (has : e ∈ entries)
    (find : exportLayout g e = some l) (size : Sized g mem) (arity : Arity (g.plan l) l ns) :
    let r : Ram := ⟨mem,0,[]⟩
    ∃ m t u, decode bs = some m ∧ (r.install m).invoke e.symbol (ns.map raw) false = some t ∧
      Segment t u ∧ u.control = .trapped .unreachable ∧ u.store.poisoned ∧ u.store.memory = some mem := by
  obtain ⟨m,built,_,dec,valid,linked⟩ := emitted ok
  obtain ⟨_,entry,f,h,found,sig,hit,closed,_,fn,link⟩ := public_link linked (e := e) has
  cases Option.some.inj (found.symm.trans find)
  obtain ⟨_,noneStart,healthy,global⟩ := instantiate built valid size
  let r : Ram := ⟨mem,0,[]⟩
  let c := (top m f).site
  obtain ⟨_,_,bindings,inputs⟩ := installed link.shape arity.1 arity.2
  have ty := link.sig
  rw [← arity.1] at ty
  have env : Context c r (params ns) [] := ⟨healthy,global,link.valid,bindings,inputs,by
    change Frame.callers m result f.sig.effect.push [] = true; rw [ty]; rfl⟩
  have typed : (startFrame m f ns r []).typed := env.typed (xs := []) link.first
  obtain ⟨u,path,done⟩ := latched env rfl (Bool.and_eq_true_iff.mp link.gates).1
  refine ⟨m,_,u,dec,invoke (r := r) rfl hit closed noneStart fn ty typed false,?_,done⟩
  change Segment (r.run c (params ns) [] f.body.ops []) u
  rw [link.body,prologue,List.append_assoc]; exact path

end Oath.Wasm.Structural.Wrappers
