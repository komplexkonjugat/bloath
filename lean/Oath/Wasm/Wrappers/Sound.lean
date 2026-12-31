import Oath.Wasm.Wrappers.Launch

/- The source program, ABI and export names come from a decoded v33
   link and a consumer-selected set of exports. The theorems quantify
   over the actual entry, input bytes and source execution, including
   denied starts. No target execution or step bound is assumed. -/
namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR.Generic (Execution Reachable World)
open BIR.Opt.Release (Arg Domain)
open Ground (Eventually must)
set_option backward.match.sparseCases false

structure Input (g : Image) (e : EntrySpec) (mem : Memory) (ns : List Nat) (args : List Arg) : Prop where
  size : Sized g mem
  packed : ∃ l, exportLayout g e = some l ∧ Packed g l e mem ns args
  valid : e.valid .web args
  mapped : Mapped g.space args

variable {g : Image} {m : Module} {mem : Memory} {ns : List Nat} {e : EntrySpec}
  {entries : List EntrySpec} {others : List Sibling} {bs source : Bytes} {l : Layout}
  {args : List Arg} {mode : BIR.Mode} {s : BIR.Generic.State} {w : World}
  {v : BIR.Generic.Exit} {k n : Nat} {o : BIR.Origin} {caller : Option Nat}
  {root : Nat} {b : Table} {t : State}

theorem invalid (ok : emit g entries others = some bs) (has : e ∈ entries)
    (find : exportLayout g e = some l) (size : Sized g mem) (arity : Arity (g.plan l) l ns)
    (bad : acceptsAll g l e ns = false) :
    ∃ t, startWith bs e.symbol mem ns = some t ∧
      Eventually (must Step) (fun u => Sealed u ⟨4,0xffffffff,e.id⟩ ∧
        ∃ after, u.store.memory = some after ∧ Patch mem after 0 16) t := by
  obtain ⟨_,_,_,_,start,fail,_⟩ := launch ok has find size arity
  obtain ⟨_,_,_,first,last,done,eq,patch⟩ := fail bad
  exact ⟨_,start,segment first _ (segment last _ (.done _ ⟨done,_,eq,patch⟩))⟩

theorem execution (ok : emit g entries others = some bs) (has : e ∈ entries)
    (input : Input g e mem ns args) (run : Execution g.p.code (e.start args mode) v)
    (out : Supported v) :
    ∃ m t, decode bs = some m ∧ startWith bs e.symbol mem ns = some t ∧
      ∀ s w, Reachable g.p.code (e.start args mode) (.stop s v,w) →
        ∃ u, Prefix t u ∧ Aligned g (table g others.length entries) m e.id mem u (.stop s v,w) := by
  obtain ⟨l,find,rep⟩ := input.packed
  obtain ⟨m,t,dec,link,start,_,pass⟩ := launch ok has find input.size rep.arity
  have align := pass (rep.domain.mpr ⟨input.valid,input.mapped⟩) args rep mode
  exact ⟨m,t,dec,start,fun _ _ visit => transfer link run out align visit⟩

theorem returned (ok : emit g entries others = some bs) (has : e ∈ entries)
    (input : Input g e mem ns args)
    (run : Execution g.p.code (e.start args mode) (.returned (.word n))) :
    ∃ t, startWith bs e.symbol mem ns = some t ∧ Eventually (must Step) (fun u =>
      n < 2^64 ∧ u.control = .returned [raw n] ∧ u.store.globals = [raw g.space.top] ∧
      ∃ after, u.store.memory = some after ∧ Untouched g.space mem after) t := by
  obtain ⟨_,_,_,start,all⟩ := execution ok has input run ⟨nofun,fun _ => nofun⟩
  obtain ⟨s,w,visit⟩ := run.finish .start
  obtain ⟨u,path,done⟩ := all s w visit
  cases done with
  | word eq keep sp ret => exact ⟨_,start,path _ (.done _ ⟨ret.1,ret.2,sp,_,eq,keep⟩)⟩

theorem trapped (ok : emit g entries others = some bs) (has : e ∈ entries)
    (input : Input g e mem ns args)
    (run : Execution g.p.code (e.start args mode) (.trap k o caller))
    (stop : Reachable g.p.code (e.start args mode) (.stop s (.trap k o caller),w)) :
    ∃ t, startWith bs e.symbol mem ns = some t ∧ Eventually (must Step) (fun u =>
      Failed g mem u (record (caller.getD s.id) o k) ∧
      ∃ after, u.store.memory = some after ∧
        after.record 0 = some [k+1,o.getD 0xffffffff,caller.getD s.id,0]) t := by
  obtain ⟨_,_,_,start,all⟩ := execution ok has input run ⟨nofun,fun _ => nofun⟩
  obtain ⟨u,path,done⟩ := all s w stop
  cases done with
  | trap _ bad => exact ⟨_,start,path _ (.done _ ⟨bad,bad.1.exact.2.2.2.1⟩)⟩

theorem denied (ok : emit g entries others = some bs) (has : e ∈ entries)
    (input : Input g e mem ns args) (run : Execution g.p.code (e.start args .contract) .denied)
    (stop : Reachable g.p.code (e.start args .contract) (.stop s .denied,w)) :
    s.id = e.id ∧ s.saved = [] ∧ ∃ t, startWith bs e.symbol mem ns = some t ∧
      Eventually (must Step) (fun u => Failed g mem u (record e.id (originAt g s) 4) ∧
        ∃ after, u.store.memory = some after ∧
          after.record 0 = some [5,(originAt g s).getD 0xffffffff,e.id,0]) t := by
  obtain ⟨_,_,_,start,all⟩ := execution ok has input run ⟨nofun,fun _ => nofun⟩
  obtain ⟨u,path,done⟩ := all s w stop
  cases done with
  | denial eq nil bad => exact ⟨eq,nil,_,start,path _ (.done _ ⟨bad,bad.1.exact.2.2.2.1⟩)⟩

-- Use both halves of the release obligation. Selection never lets an
-- excluded call skip execution. Frozen mode names its exact origin.
theorem exclusion {d : Domain} {allow : BIR.Generic.Policy}
    (ok : emit g entries others = some bs) (has : e ∈ entries)
    (input : Input g e mem ns args) (web : d.arch = .web)
    (reject : d.denies entries g.p.code allow) (outside : d.inside e args = false) :
    d.starts entries (e.start args .contract) ∧
    Execution g.p.code (e.start args .contract) .denied ∧
    ∃ o t, Execution g.p.code (e.start args .frozen) (.trap 4 o) ∧
      startWith bs e.symbol mem ns = some t ∧ Eventually (must Step) (fun u =>
        Failed g mem u (record e.id o 4) ∧ ∃ after, u.store.memory = some after ∧
          after.record 0 = some [5,o.getD 0xffffffff,e.id,0]) t := by
  have valid : e.valid d.arch args := web.symm ▸ input.valid
  obtain ⟨o,both⟩ := reject e has args valid outside
  have run : Execution g.p.code (e.start args .frozen) (.trap 4 o) := (both .frozen).run
  obtain ⟨_,_,_,start,all⟩ := execution ok has input run ⟨nofun,fun _ => nofun⟩
  obtain ⟨s,w,visit⟩ := run.finish .start
  obtain ⟨u,path,done⟩ := all s w visit
  cases done with
  | trap eq bad =>
    change Failed g mem u (record s.id o 4) at bad
    rw [eq rfl rfl] at bad
    exact ⟨⟨e,has,args,valid,.contract,rfl⟩,(both .contract).run,o,_,run,start,
      path _ (.done _ ⟨bad,bad.1.exact.2.2.2.1⟩)⟩

theorem Aligned.isolated (h : Aligned g b m root mem t (.stop s v,w)) :
    ∃ after, t.store.memory = some after ∧
      ∀ i, 16 ≤ i → i < g.space.floor → after.read i = mem.read i := by
  cases h with
  | word eq keep => exact ⟨_,eq,fun i _ => keep i⟩
  | denial _ _ bad | trap _ bad => exact bad.caller

theorem correspondence {names : List BIR.Generic.V31.Named} {endAt : Nat}
    (ok : compile source names others endAt = some bs) :
    ∃ image g entries m, BIR.Generic.V31.decodeModule source = some image ∧
      Linear.readProgram source endAt = some g ∧ g.p.code = image.image.code ∧
      names.mapM (BIR.Opt.Release.exportAt image) = some entries ∧
      encode m others = some bs ∧ decode bs = some m ∧ m.validated ∧
      ∀ e ∈ entries, ∀ mem ns args mode v, Input g e mem ns args →
        Execution image.image.code (e.start args mode) v → Supported v →
        ∃ t, startWith bs e.symbol mem ns = some t ∧
          ∀ s w, Reachable image.image.code (e.start args mode) (.stop s v,w) →
            Eventually (must Step) (fun u =>
              Aligned g (table g others.length entries) m e.id mem u (.stop s v,w) ∧
                ∃ after, u.store.memory = some after ∧
                  ∀ i, 16 ≤ i → i < g.space.floor → after.read i = mem.read i) t := by
  obtain ⟨image,g,es,m,dec,read,code,named,h,_,enc,back,valid⟩ := compiled ok
  refine ⟨_,_,_,_,dec,read,code,named,enc,back,valid,?_⟩
  rw [← code]
  intro e has mem ns args mode v input run supported
  obtain ⟨_,_,eq,start,all⟩ := execution h has input run supported
  cases Option.some.inj (eq.symm.trans back)
  refine ⟨_,start,?_⟩
  intro s w visit
  obtain ⟨_,path,done⟩ := all s w visit
  exact path _ (.done _ ⟨done,done.isolated⟩)

end Oath.Wasm.Structural.Wrappers
