import Oath.Wasm.Complete.Exports

/- Run each trace from the decoded public symbol. The prologue and the
   body share a frame. There is no fresh instance at the trace boundary. -/
namespace Oath.Wasm.Structural.Complete
open Wrappers (Arity Sized acceptsRaw startFrame)
open BIR.Generic (Execution Reachable Config World Paired)
open Ground (Eventually must Path)
set_option backward.match.sparseCases false

def Leaf.start (a : Leaf) (ns : List Nat) (mode : BIR.Mode) : Config :=
  (.run ⟨a.p.entry,⟨0,0,input ns⟩,[]⟩,{memory := .empty,mode})

structure Input (p : Bundle) (a : Leaf) (mem : Memory) (ns : List Nat) : Prop where
  size : Sized p.cfg mem
  words : Float.Admissible a.fp ns
  domain : a.entry.params.all (acceptsRaw p.cfg.space plain a.layout ns)

variable {p : Bundle} {d : Parts} {a : Leaf} {k : Nat} {f : Definition} {t : Trace}
  {mem : Memory} {ns : List Nat} {mode : BIR.Mode} {s u : State} {host : Heap.Service}
  {v : BIR.Generic.Exit} {o : Answer}

theorem Linked.launch (h : Supported p d) (link : Linked p d a t f k)
    (args : Input p a mem ns) :
    let c := (top (p.module d) f).site
    let r := p.ram mem
    let first := startFrame (p.module d) f ns r []
    startWith (p.file d).encode a.entry.symbol mem ns = some first ∧
      Linear.Context c r (params ns) [] ∧ Readable a.layout (input ns) c (params ns) ∧
      f.sig = signatureOf a.widths.length ∧
      Segment first (r.run c (params ns) [] (t.code p.table.handler) []) := by
  have arity : Arity plain a.layout ns := ⟨(Paired.length_eq args.words).symm,args.words.small⟩
  obtain ⟨start,env,read,_,pass⟩ := link.gate.launch h args.size arity
  have sig := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link.gate.sig).1).1).1
  exact ⟨start,env,read,sig,pass args.domain (.last (issuing (env.typed (xs := []) link.before)
    (env.typed (xs := []) link.after) rfl rfl))⟩

theorem heap_execution (h : Supported p d) (member : a ∈ p.leaves) (kind : a.kind = .heap)
    (args : Input p a mem ns) (contract : Heap.Contract host)
    (run : Execution a.p.code (a.start ns mode) v) (out : observes v o) :
    ∃ t, startWith (p.file d).encode a.entry.symbol mem ns = some t ∧
      let ok := fun u => targetOut u o ∧
        ∃ j, Reachable a.p.code (a.start ns mode) j ∧ sourceOut j o ∧ Services.Final a.p mem u j
      Eventually (must (Heap.Step host)) (fun u => Heap.Denied host t u ∨ ok u) t ∧
      (Heap.Funded host t → Eventually (must (Heap.Step host)) ok t) := by
  obtain ⟨_,f,k,read,link⟩ := trace_gate h member
  rw [Leaf.trace,kind] at read
  obtain ⟨ps,trace,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  obtain ⟨start,env,live,sig,path⟩ := link.launch h args
  have service : p.service := List.any_eq_true.mpr ⟨_,member,beq_iff_eq.mpr kind⟩
  have layout := (Bool.and_eq_true_iff.mp h.eligible).2
  simp only [service,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at layout
  have win : Heap.Window mem (p.ram mem) := by
    refine ⟨?_,?_,.refl ..⟩
    · change Heap.heapStop ≤ pageSize * mem.pages; rw [args.size.1,layout.1.1]; decide
    · change pageSize * p.cfg.space.pages = _; rw [layout.1.1]; rfl
  obtain ⟨abi,ready⟩ := Bool.and_eq_true_iff.mp link.ready
  have services := of_decide_eq_true abi
  have total := execution_total run out
  have go := Services.preserve (i := p.table.handler) (before := mem) contract (total_safe total)
    (.closed path) (.inr ⟨_,_,rfl,.atRow (fuel := a.heap.count)
      ⟨services,_,sig⟩ h.space.2 env win
      (Heap.inputs (g := a.heap) live (Paired.length_eq args.words).symm) rfl trace ready⟩) total
  refine ⟨_,start,Heap.map_goal go ?_,fun funded => Heap.map_goal go ?_⟩
  · rintro u (denied|⟨j,visit,src,final⟩)
    · exact .inl denied
    exact .inr ⟨final.1.out src,j,visit,src,final⟩
  · intro u result
    obtain ⟨j,visit,src,final⟩ := result.resolve_left funded.granted
    exact ⟨final.1.out src,j,visit,src,final⟩

theorem fixed (path : Segment s u) : Float.Fixed s u := by
  induction path with
  | last hit => exact .tick hit
  | more hit _ _ ih => exact (Float.Fixed.tick hit).before ih

theorem register_execution (h : Supported p d) (member : a ∈ p.leaves) (kind : a.kind = .registers)
    (args : Input p a mem ns) (mode : BIR.Mode) :
    ∃ t, startWith (p.file d).encode a.entry.symbol mem ns = some t ∧
      let i := a.start ns mode
      Float.Terminates a.p.code i ∧
      Float.Covers t (Float.Returns a.p.code i) (Registers.answer ((p.ram mem).install (p.module d))) := by
  obtain ⟨_,f,k,read,link⟩ := trace_gate h member
  rw [Leaf.trace,kind] at read
  obtain ⟨b,body,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  obtain ⟨start,env,live,sig,path⟩ := link.launch h args
  have check := link.ready
  simp only [Trace.ready,Bool.and_eq_true_iff] at check
  obtain ⟨⟨⟨⟨⟨reg,types⟩,defn⟩,slots⟩,exitOK⟩,ready⟩ := check
  let c := (top (shadow (p.module d)) f).site
  have virtual : Env c (params ns) [] := ⟨types,defn,env.bindings,env.params,env.callers⟩
  have sim := Float.simulate (s := ⟨a.p.entry,⟨0,0,input ns⟩,[]⟩) virtual sig exitOK
    (Float.initial_live (c := c) live args.words) rfl body slots ready {memory := .empty,mode}
  have bound : Registers.Bound (store c.m) ((p.ram mem).install (p.module d)) f :=
    ⟨types,env.healthy,rfl,rfl,defn.trans env.fn.symm⟩
  exact ⟨_,start,sim.2.1,(fixed path).before (Registers.transport bound
    (.live (ls := params ns) (vs := []) reg) sim.2.2)⟩

theorem register_exact (h : Supported p d) (member : a ∈ p.leaves) (kind : a.kind = .registers)
    (args : Input p a mem ns) (mode : BIR.Mode) :
    ∃ t, startWith (p.file d).encode a.entry.symbol mem ns = some t ∧
      let i := a.start ns mode
      Eventually (must Step) (Float.Matches a.p.code i) t ∧
      (∀ x, Float.Returns a.p.code i x ↔ ∃ u, Float.Reaches t u ∧ targetOut u (.returned x)) ∧
      ∀ n u, Path Step t n u → (∀ v, ¬Step u v) → Float.Matches a.p.code i u := by
  obtain ⟨t,start,total,go⟩ := register_execution h member kind args mode
  have run := go.all (Float.Matches a.p.code (a.start ns mode))
    (fun x hx => .done _ ⟨_,hx,Float.result_lt total hx,rfl⟩)
  refine ⟨t,start,run,?_,fun _ _ => Float.reflect run⟩
  intro x
  constructor
  · intro hit; exact ⟨_,go.each x hit,Float.result_lt total hit,rfl⟩
  · rintro ⟨u,⟨_,path⟩,out⟩
    obtain ⟨y,hit,lt,eq⟩ := Float.reflect run path (fun _ => target_final out)
    obtain ⟨small,obs⟩ := out
    have same := congrArg Value.bits (List.cons.inj (Control.returned.inj (eq.symm.trans obs))).1
    have equal : y = x := (Linear.raw_bits lt).symm.trans (same.trans (Linear.raw_bits small))
    exact equal ▸ hit

end Oath.Wasm.Structural.Complete
