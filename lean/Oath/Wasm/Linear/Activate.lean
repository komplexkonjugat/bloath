import Oath.Wasm.Linear.Stack

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Saved)
open Oath.BIR.Generic (Values Datum sliceWord)
set_option backward.match.sparseCases false

-- Relation between source arguments and a concrete call. All premises
-- concern the input words and bytes; none mentions execution of the body.
inductive Argument (s : Space) (d : Plan) (l : Layout) (mem : Memory) (ns : List Nat)
    (i : Nat) : Kind → Datum → Prop where
  | word : lookup ns i = some n → Argument s d l mem ns i .scalar (.word n)
  | view {base : Nat} {vs : List Nat} {size : Option Nat} :
      lookup ns i = some base → lookup ns (d.lengthSlot l i) = some vs.length →
      d.views.idxOf i < d.views.length → mapped s base vs.length → size.all (· == vs.length) →
      Cells mem base .full vs.length (sliceWord vs) →
      Argument s d l mem ns i (.view size) (.slice 32 vs)

structure Arguments (s : Space) (d : Plan) (l : Layout) (mem : Memory) (ns : List Nat)
    (v : Values) : Prop where
  arity : ns.length = (d.physical l).arity
  small : ∀ n ∈ ns, n < 2^64
  regs : ∀ j, v (.reg j) = none
  slots : ∀ i a, v (.slot i) = some a →
    i < l.arity ∧ Argument s d l mem ns i (d.kind l (.slot i)) a
  views : ∀ i ∈ d.views, i < l.arity ∧ ∃ base n, mapped s base n ∧
    (fixed d l i).all (· == n) ∧ lookup ns i = some base ∧ lookup ns (d.lengthSlot l i) = some n

variable {s : Space} {d : Plan} {l : Layout} {g : Image} {h : Point}
  {m : Module} {f : Definition} {c : Site} {ls : Locals} {r : Ram} {fs : List Frame}
  {v : Values} {ns : List Nat} {saved : List (Saved Datum)} {mem : Memory}

theorem scalar_args (ok : pureParams d l) (len : ns.length = l.arity)
    (small : ∀ n ∈ ns, n < 2^64) : Arguments s d l mem ns (input ns) := by
  obtain ⟨eq,all⟩ := Bool.and_eq_true_iff.mp ok
  have empty := of_decide_eq_true eq
  refine ⟨by rw [Plan.physical,empty]; exact len,small,fun _ => rfl,?_,?_⟩
  · intro i a hit
    obtain ⟨x,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    have bound := lookup_bound read
    rw [len] at bound
    have ty := List.all_eq_true.mp all _ (List.mem_range.mpr bound)
    rw [of_decide_eq_true (Bool.and_eq_true_iff.mp ty).2]
    exact ⟨bound,.word read⟩
  · rw [empty]; intro i h; contradiction

theorem Arguments.live (args : Arguments s d l r.mem ns v) (le : l.arity ≤ l.slots)
    (reads : Readable (d.physical l) (input ns) c (params ns)) :
    Live s d l c r (params ns) v ∧ Descriptors s d l c (params ns) := by
  have get {i n} (hit : lookup ns i = some n) : Has c (params ns) i n :=
    (reads.get (x := .slot i) (by rw [input,hit]; rfl : input ns (.slot i) = some (.word n))).2.2
  have addr {i} (lt : i < l.arity) : d.addr l (.slot i) = i := by
    rw [Plan.addr,Layout.addr,ite_eq_left lt]
  constructor
  · intro x a hit
    cases x with
    | reg j => rw [args.regs] at hit; contradiction
    | slot i =>
      obtain ⟨lt,desc⟩ := args.slots _ _ hit
      refine ⟨decide_eq_true (Nat.lt_of_lt_of_le lt le),?_⟩
      generalize d.kind l (.slot i) = kind at desc ⊢
      cases desc with
      | word read => exact .scalar (args.small _ (lookup_mem read)) (by rw [addr lt]; exact get read)
      | view b n ix ok size cells =>
        exact .view rfl ix ok size (by rw [addr lt]; exact get b) (get n) cells
  · intro i hi
    obtain ⟨lt,b,n,ok,size,base,count⟩ := args.views i hi
    exact ⟨b,n,ok,size,by rw [addr lt]; exact get base,get count⟩

theorem loop_entry {tail : List Instr} (env : Context c r ls fs)
    (ready : c.ready (.loop .empty::tail) []) (inside : (Point.mk c tail).inside true true = some h) :
    Leads (r.run c ls fs (.loop .empty::tail) []) (r.atPoint h ls fs) := by
  obtain ⟨a,split,rfl,smaller,ok⟩ := inside_step inside
  intro u more
  refine .more (issuing (env.typed (xs := []) ready)
    (Context.typed (c := (arm c a true true).site) (xs := []) (env.move rfl rfl) ok)
    rfl (enter (p := ⟨c,tail⟩) split)) ?_ more
  simp only [rank,Ram.run,weight,Site.frame,List.length_cons,Nat.succ_add]
  exact Nat.succ_le_succ (Nat.add_le_add_right smaller _)

theorem activate (link : Linked g m l f h) (stack : Suspended g m r saved fs)
    (valid : g.space.valid) (pages : r.mem.pages = g.space.pages) (high : r.sp ≤ r.mem.size)
    (charge : g.space.floor+(g.plan l).budget ≤ r.sp)
    (healthy : (r.install m).typesOK) (global : m.allGlobals = [⟨.i64,true⟩])
    (args : Arguments g.space (g.plan l) l r.mem ns v) :
    let t := State.mk (r.install m) result (.run (newFrame f ns) fs)
    t.typed = true ∧ Running g m t ⟨l.id,⟨0,0,v⟩,saved⟩ := by
  let c := (top m f).site
  let d := g.plan l
  let u := {r with sp := r.sp-d.size}
  have active : Active g m l h c := ⟨rfl,link⟩
  obtain ⟨reads,pc,bindings,inputs⟩ := installed link.layout args.arity args.small
  obtain ⟨live,desc⟩ := Arguments.live (r := u) args link.arity reads
  have calls : Frame.callers m result f.sig.effect.push fs = true := by
    rw [link.sig]; exact stack.typed
  have env : Context c r (params ns) fs := ⟨healthy,global,link.valid,bindings,inputs,calls⟩
  have low := Nat.le_trans (Nat.add_le_add_left link.charged _) charge
  have le : d.size ≤ r.sp := Nat.le_trans (Nat.le_add_left ..) low
  have restore : u.sp+d.size = r.sp := Nat.sub_add_cancel le
  have win : Room g.space d u :=
    ⟨⟨valid,pages,Nat.le_sub_of_add_le low,Nat.le_trans (Nat.le_of_eq restore) high⟩,
      Nat.le_trans charge (Nat.le_of_eq restore.symm)⟩
  have cap := widen32 (Nat.le_trans high (mem_cap _))
  have floor := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) low) cap
  obtain ⟨tail,code,first,gates,alloc,loop,inside⟩ := link.entry
  obtain ⟨after,_,go⟩ := (Flow.allocate le cap).run env alloc loop
  have skip : Leads _ _ := preflight (r := r) (fun _ mem => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact gate_valid desc hi floor) gates env
  refine ⟨env.typed (xs := []) first,to_block active after win live ?_ link.initial pc rfl ?_⟩
  · change Suspended g m {u with sp := u.sp+d.size} saved fs
    rw [restore]; exact stack
  · change Leads (r.run c (params ns) fs f.body.ops []) _
    rw [code,setup,List.append_assoc]
    exact skip.thenDo (go.thenDo (loop_entry after loop inside))

theorem param_types (xs : List Nat) : types (xs.map raw) = (signatureOf xs.length).params := by
  induction xs with
  | nil => rfl
  | cons n rest ih =>
    change Val.i64::types (rest.map raw) = _
    rw [ih]; rfl

theorem call_step {i : Nat} {ops : List Instr}
    (sig : c.m.signatureAt i = some (signatureOf ns.length))
    (fn : c.m.definition i = some f) (ty : f.sig = signatureOf ns.length) :
    dispatch (r.run c ls fs (.call i::ops) (ns.map raw).reverse) =
      some (.tick ⟨r.install c.m,result,.run (newFrame f ns) (c.frame ls ops []::fs)⟩) := by
  have args := param_types ns
  have pop : operands (signatureOf ns.length).effect.pop (ns.map raw).reverse =
      some ((ns.map raw).reverse,[]) := by
    have eq : types (ns.map raw).reverse = (signatureOf ns.length).effect.pop := by
      rw [Signature.effect,← args,types,List.map_reverse]; rfl
    rw [← eq,operands]
    have len (xs : Stack) : (types xs).length = xs.length := List.length_map _
    simp only [len,List.take_length,List.drop_length,ite_true]
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls ops (ns.map raw).reverse,fs⟩
  change cur.perform (.call i) = _
  have effectCall : effect cur.store.module cur.frame.fn.sig cur.frame.fn.body (.call i) =
      some (signatureOf ns.length).effect := by
    show Signature.effect <$> c.m.signatureAt i = _
    rw [sig]; rfl
  delta Cursor.perform
  change operands (signatureOf ns.length).effect.pop cur.frame.stack = _ at pop
  dsimp only
  rw [effectCall]
  dsimp only [bind,Option.bind]
  rw [pop]
  change cur.call i (ns.map raw).reverse [] = _
  unfold Cursor.call Frame.make
  have eq : cur.store.module.definition i = some f := fn
  simp only [List.reverse_reverse,eq,bind,Option.bind,ty,args,beq_self_eq_true]
  rfl

end Oath.Wasm.Structural.Linear
