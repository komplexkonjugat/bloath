import Oath.Wasm.Complete.Launch

namespace Oath.Wasm.Structural.Complete
open Wrappers (EntrySpec Arity FaultPath Aligned)
open BIR.Generic (Execution Reachable World)
open BIR.Opt.Release (Arg)
open Ground (Eventually must)
set_option backward.match.sparseCases false

variable {p : Bundle} {d : Parts} {e : EntrySpec} {l : Layout} {a : Leaf} {k : Nat}
  {mem : Memory} {ns : List Nat} {args : List Arg} {mode : BIR.Mode}
  {v : BIR.Generic.Exit} {s : BIR.Generic.State} {w : World}

theorem cfg_gate (h : Supported p d) (member : e ∈ p.entries)
    (find : Wrappers.exportLayout p.cfg e = some l) :
    ∃ f point, Gate p d e l (p.cfg.plan l) f (p.table.root e)
        (Wrappers.remaining p.cfg p.table (some e) l f) ∧
      Wrappers.Checked p.cfg p.table (p.module d) none (some e) l f point := by
  obtain ⟨_,entry,f,point,found,sig,_,closed,root,fn,link⟩ :=
    Wrappers.public_link h.links (e := e) member
  cases Option.some.inj (found.symm.trans find)
  have hit := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1).1
  rw [root] at hit fn
  obtain ⟨latch,tests⟩ := Bool.and_eq_true_iff.mp link.gates
  refine ⟨_,_,⟨hit,fn,link.valid,link.shape,sig,link.first,?_,latch,tests⟩,link⟩
  rw [link.body,Wrappers.prologue,List.append_assoc]

theorem cfg_closed (h : Supported p d) (member : e ∈ p.entries) :
    ∃ entry : Entry, entry.Closed (p.module d) e.symbol ∧ entry.root = p.table.root e ∧
      ∀ f ∈ entry.members, p.table.handler ≤ f.index ∧
        (f.index < p.table.handler+1+p.table.calls.length ∨ f.index = entry.root) := by
  obtain ⟨_,_,found⟩ := any_some (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.links).2 e member)
  obtain ⟨entry,hit,test⟩ := any_some found
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨_,valid⟩,root⟩,bounds⟩,_⟩ := test
  have rd : readEntry (p.file d).encode e.symbol = some entry := by
    rw [readEntry,h.decoded,Option.bind_eq_bind,Option.bind_some]
    exact Option.filter_eq_some_iff.mpr ⟨hit,valid⟩
  obtain ⟨_,eq,closed⟩ := entry_closure rd
  cases Option.some.inj (eq.symm.trans h.decoded)
  refine ⟨_,closed,root,?_⟩
  intro f hf
  have range := List.all_eq_true.mp bounds _ hf
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at range
  exact range

theorem cfg_execution (h : Supported p d) (member : e ∈ p.entries)
    (inputs : Wrappers.Input p.cfg e mem ns args)
    (run : Execution p.cfg.p.code (e.start args mode) v) (out : Wrappers.Supported v) :
    ∃ t, startWith (p.file d).encode e.symbol mem ns = some t ∧
      ∀ s w, Reachable p.cfg.p.code (e.start args mode) (.stop s v,w) →
        Eventually (must Step) (fun u =>
          Aligned p.cfg p.table (p.module d) e.id mem u (.stop s v,w) ∧
          ∃ after, u.store.memory = some after ∧
            ∀ i, 16 ≤ i → i < p.cfg.space.floor → after.read i = mem.read i) t := by
  obtain ⟨l,find,rep⟩ := inputs.packed
  obtain ⟨f,_,gate,link⟩ := cfg_gate h member find
  obtain ⟨start,env,_,_,pass⟩ := gate.launch h inputs.size rep.arity
  have yes := rep.domain.mpr ⟨inputs.valid,inputs.mapped⟩
  have eq := Wrappers.consistent.id gate.fields
  have high : (p.ram mem).sp ≤ mem.size := by
    change p.cfg.space.top ≤ pageSize * mem.pages; rw [inputs.size.1]; exact Nat.le_refl _
  have stack : Wrappers.Chain p.cfg p.table (p.module d) e.id l.id (p.ram mem) [] [] := .nil eq rfl
  have active := Wrappers.activate link stack h.space.1 inputs.size.1 high link.enough
    (before := mem) (fun _ _ => rfl) env (rep.arguments gate.fields yes) (pass yes)
  rw [eq] at active
  refine ⟨_,start,?_⟩
  intro s w visit
  obtain ⟨_,path,done⟩ := Wrappers.transfer h.links run out (.live active) visit
  exact path _ (.done _ ⟨done,done.isolated⟩)

theorem cfg_denied (h : Supported p d) (member : e ∈ p.entries)
    (inputs : Wrappers.Input p.cfg e mem ns args)
    (run : Execution p.cfg.p.code (e.start args .contract) .denied)
    (visit : Reachable p.cfg.p.code (e.start args .contract) (.stop s .denied,w)) :
    s.id = e.id ∧ s.saved = [] ∧ ∃ t, startWith (p.file d).encode e.symbol mem ns = some t ∧
      Eventually (must Step) (fun u => Wrappers.Sealed u (record e.id (Wrappers.originAt p.cfg s) 4) ∧
        ∃ after, u.store.memory = some after ∧
          after.record 0 = some [5,(Wrappers.originAt p.cfg s).getD 0xffffffff,e.id,0]) t := by
  obtain ⟨t,start,all⟩ := cfg_execution h member inputs run ⟨nofun,fun _ => nofun⟩
  have total := all s w visit
  have claim {u} (ok : Aligned p.cfg p.table (p.module d) e.id mem u (.stop s .denied,w)) :
      s.id = e.id ∧ s.saved = [] ∧ Wrappers.Sealed u (record e.id (Wrappers.originAt p.cfg s) 4) := by
    cases ok with
    | denial id root fail => exact ⟨id,root,fail.1⟩
  have root : s.id = e.id ∧ s.saved = [] := by
    clear start all
    induction total with
    | done _ hit => exact ⟨(claim hit.1).1,(claim hit.1).2.1⟩
    | step _ _ move _ ih =>
      obtain ⟨_,edge⟩ := move.1
      exact ih _ (move.2 _ edge)
  refine ⟨root.1,root.2,t,start,?_⟩
  clear start all
  induction total with
  | done _ hit =>
    have bad := (claim hit.1).2.2
    exact .done _ ⟨bad,bad.exact.2.2.2.1⟩
  | step _ _ move _ ih => exact .step _ _ move ih

theorem trace_at {as : List Leaf} {ts : List Trace} (read : as.mapM Leaf.trace = some ts)
    (member : a ∈ as) (base : Nat) :
    ∃ k t, a.trace = some t ∧ ((a,k),t) ∈ (as.zipIdx base).zip ts := by
  induction as generalizing base ts with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨_,one,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [List.zipIdx_cons,List.zip_cons_cons]
    rcases List.mem_cons.mp member with rfl|inside
    · exact ⟨_,_,one,.head _⟩
    obtain ⟨_,_,hit,found⟩ := ih tail inside (base+1)
    exact ⟨_,_,hit,.tail _ found⟩

structure Linked (p : Bundle) (d : Parts) (a : Leaf) (t : Trace) (f : Definition) (k : Nat) : Prop where
  gate : Gate p d a.entry a.layout plain f k (.nop::t.code p.table.handler)
  targets : ∀ op ∈ f.body.ops, ∀ j ∈ (p.module d).targets op, t.allowed p.table.handler j
  before : (top (p.module d) f).site.ready (.nop::t.code p.table.handler) []
  after : (top (p.module d) f).site.ready (t.code p.table.handler) []
  ready : t.ready a p.table.handler (top (p.module d) f).site

theorem trace_gate (h : Supported p d) (member : a ∈ p.leaves) :
    ∃ t f k, a.trace = some t ∧ Linked p d a t f k := by
  obtain ⟨k,t,trace,atIndex⟩ := trace_at h.traces member (p.place d)
  obtain ⟨f,found,tests⟩ := any_some (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.linked).2 _ atIndex)
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at tests
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨name,body⟩,defn⟩,sig⟩,fields⟩,targets⟩,first⟩,latch⟩,guard⟩,pre⟩,post⟩,ready⟩ := tests
  refine ⟨_,_,_,trace,⟨⟨name,found,defn,sig,fields,first,?_,latch,guard⟩,?_,pre,post,ready⟩⟩
  · rw [body]; rfl
  · exact fun _ ho _ hj => List.all_eq_true.mp (List.all_eq_true.mp targets _ ho) _ hj

def Public (p : Bundle) (e : EntrySpec) (l : Layout) (plan : Linear.Plan) :=
  (e ∈ p.entries ∧ Wrappers.exportLayout p.cfg e = some l ∧ plan = p.cfg.plan l) ∨
  ∃ a ∈ p.leaves, e = a.entry ∧ l = a.layout ∧ plan = plain

theorem protected_entry {plan : Linear.Plan} (h : Supported p d) (member : Public p e l plan)
    (size : Wrappers.Sized p.cfg mem) (arity : Arity plan l ns) :
    (∃ t, startWith (p.file d).encode e.symbol mem ns = some t ∧
      (e.params.all (Wrappers.acceptsRaw p.cfg.space plan l ns) = false →
        FaultPath mem t (record e.id none 4))) ∧
    (∃ t u, invoke ((Linear.Ram.mk mem 0 []).install (p.module d)) e.symbol ns = some t ∧
      Segment t u ∧ u.control = .trapped .unreachable ∧ u.store.poisoned ∧ u.store.memory = some mem) := by
  have gate : ∃ f k rest, Gate p d e l plan f k rest := by
    rcases member with ⟨mem,find,rfl⟩|⟨a,mem,rfl,rfl,rfl⟩
    · obtain ⟨_,_,g,_⟩ := cfg_gate h mem find
      exact ⟨_,_,_,g⟩
    · obtain ⟨_,_,_,_,g⟩ := trace_gate h mem
      exact ⟨_,_,_,g.gate⟩
  obtain ⟨_,_,_,g⟩ := gate
  obtain ⟨start,_,_,fail,_⟩ := g.launch h size arity
  exact ⟨⟨_,start,fail⟩,g.reentry size arity⟩

end Oath.Wasm.Structural.Complete
