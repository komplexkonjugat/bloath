import Oath.Wasm.Wrappers.Stack

namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR.Generic (Datum Config World Instruction)
set_option backward.match.sparseCases false

def originAt (g : Image) (s : BIR.Generic.State) :=
  (BIR.Generic.fetch g.p.code (BIR.Generic.point s)).bind Instruction.origin

-- Each terminal observation specifies its exact record. Contract mode
-- drops the origin from the exit, so recover it from the stopped row.
def Failed (g : Image) (before : Memory) (t : State) (e : Record) :=
  Sealed t e ∧ ∃ mem u, t.store.memory = some u ∧ Untouched g.space before mem ∧ Patch mem u 0 16

inductive Aligned (g : Image) (b : Table) (m : Module) (root : Nat) (before : Memory) (t : State) :
    Config → Prop where
  | live : Running g b m root before t s → Aligned g b m root before t (.run s,w)
  | word : t.store.memory = some u → Untouched g.space before u → t.store.globals = [raw g.space.top] →
      targetOut t (.returned n) → Aligned g b m root before t (.stop s (.returned (.word n)),w)
  | denial : s.id = root → s.saved = [] → Failed g before t (record root (originAt g s) 4) →
      Aligned g b m root before t (.stop s .denied,w)
  | trap : (k = 4 → caller = none → s.id = root) → Failed g before t (record (caller.getD s.id) o k) →
      Aligned g b m root before t (.stop s (.trap k o caller),w)

-- A fault has one additional segment, starting at the shared function.
inductive Travel : State → State → Prop where
  | one : Segment x y → Travel x y
  | two : Segment x y → Segment y z → Travel x z

def Advances (g : Image) (b : Table) (m : Module) (root : Nat) (before : Memory)
    (t : State) (j : Config) :=
  ∃ u, Travel t u ∧ Aligned g b m root before u j

variable {g : Image} {b : Table} {root : Nat} {m : Module} {before : Memory} {t u : State}
  {l : Layout} {c : Site} {h : Point} {ls : Locals} {fs : List Frame}
  {r : Ram} {saved : SavedFrames} {f : BIR.Frame Datum} {row : Instruction}
  {rest : List Instr} {w : World} {n fuel k : Nat} {o : BIR.Origin} {j : Config}

theorem Advances.prepend (lead : Leads t u) (more : Advances g b m root before u j) :
    Advances g b m root before t j := by
  obtain ⟨v,path,done⟩ := more
  cases path with
  | one a => exact ⟨v,.one (lead a),done⟩
  | two a b => exact ⟨v,.two (lead a) b,done⟩

theorem Failed.caller {e : Record} (bad : Failed g before t e) :
    ∃ u, t.store.memory = some u ∧
      ∀ i, 16 ≤ i → i < g.space.floor → u.read i = before.read i := by
  obtain ⟨_,_,u,eq,keep,patch⟩ := bad
  exact ⟨u,eq,fun i lo hi => (patch.outside i (.inr lo)).trans (keep i hi)⟩

theorem fault_transfer (stack : Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem)
    (hit : BIR.Generic.fetch g.p.code ⟨l.id,f.block,f.pc⟩ = some row)
    (path : FaultPath r.mem t (fault (owner g saved) l.id row.origin k)) :
    Advances g b m root before t ((Change.trap k).next g.p ⟨l.id,f,saved⟩ w row.origin) := by
  obtain ⟨_,_,_,first,last,sealed,mem,patch⟩ := path
  refine ⟨_,.two first last,?_⟩
  have bad : Failed g before _ (fault (owner g saved) l.id row.origin k) :=
    ⟨sealed,_,_,mem,keep,patch⟩
  by_cases req : k = 4
  · subst k
    cases saved with
    | cons caller tail => exact .trap (fun _ eq => nomatch eq) bad
    | nil =>
      have eq := stack.entry rfl
      rw [Change.next,BIR.Generic.terminalExit,ite_eq_left (rfl : 4 = 4)]
      cases w.mode with
      | frozen => exact .trap (fun _ _ => eq) bad
      | contract =>
        refine .denial eq rfl ?_
        rw [← eq,originAt,BIR.Generic.point,hit]; exact bad
  · rw [Change.next,BIR.Generic.terminalExit,ite_eq_right req]
    rw [fault,ite_eq_right req] at bad
    exact .trap (fun h => False.elim (req h)) bad

theorem resume {dst : Nat} (a : Mounted g b m saved l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem) (dest : Scalar (g.plan l) l (.reg dst))
    (post : c.ready rest []) (pre : c.ready (.localSet ((g.plan l).addr l (.reg dst))::rest) [.i64])
    (cont : scan g b (owner g saved) l h c f.block fuel (f.pc+1) rest) (small : n < 2^64) :
    ∃ t, Segment (r.run c ls fs (.localSet ((g.plan l).addr l (.reg dst))::rest) [raw n]) t ∧
      Running g b m root before t ⟨l.id,f.write (.reg dst) (.word n) none,saved⟩ := by
  have ty := a.locals _ (Nat.le_of_lt (addr_lt _ (Bool.and_eq_true_iff.mp dest).1))
  have after := env.update ty n
  refine ⟨_,.last (issuing (env.typed (xs := [raw n]) pre)
    (after.typed (xs := []) post) rfl ?_),.row a after win (live.assign dest ty small none)
      stack cont keep (fun seg => seg)⟩
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [raw n],fs⟩
  change cur.perform (.localSet _) = _
  unfold Site.ty at ty
  delta Cursor.perform effect
  dsimp only [cur,Site.frame,Ram.install]
  rw [ty]
  change (cur.frame.set _ (raw n) >>= fun f =>
    Cursor.emit {cur with frame := f} ⟨[.i64],[]⟩ []) = _
  simp only [cur,Frame.set,Site.frame,ty]
  rfl

theorem finish (a : Mounted g b m saved l h c) (env : Context c r ls fs)
    (stack : Chain g b m root l.id r saved fs) (small : n < 2^64) (keep : Untouched g.space before r.mem)
    (ready : c.ready (.ret::rest) [.i64]) :
    Advances g b m root before (r.run c ls fs (.ret::rest) [raw n])
      ((Change.ret n).next g.p ⟨l.id,f,saved⟩ w o) := by
  have leave : ∀ (frames : List Frame),
      dispatch (r.run c ls frames (.ret::rest) [raw n]) =
      some (.tick ⟨r.install c.m,result,match frames with
        | [] => .returned [raw n]
        | caller::tail => .run {caller with stack := raw n::caller.stack} tail⟩) := by
    intro frames
    change Cursor.leave ⟨r.install c.m,result,c.frame ls rest [raw n],frames⟩ true = _
    unfold Cursor.leave
    simp only [Site.frame,a.sig]
    cases frames <;> rfl
  have pre := env.typed (xs := [raw n]) ready
  cases stack with
  | nil _ restored =>
    have post : (State.mk (r.install c.m) result (.returned [raw n])).typed = true :=
      Bool.and_eq_true_iff.mpr ⟨env.healthy,rfl⟩
    exact ⟨_,.one (.last (issuing pre post rfl (leave []))),
      .word rfl keep (by rw [← restored]; rfl) ⟨small,rfl⟩⟩
  | @push _ l' h' d ls' fs' frame saved dst tail fuel _ active outer win live dest post check cont stack =>
    obtain ⟨u,seg,done⟩ := resume active outer win live stack keep dest post check cont small
    have step := leave (d.frame ls' (.localSet ((g.plan l').addr l' (.reg dst))::tail) []::fs')
    rw [a.same,← active.same] at step
    refine ⟨u,.one (.more (issuing pre (outer.typed (xs := [raw n]) check) rfl step) ?_ seg),.live done⟩
    simp only [rank,Ram.run,weight,Site.frame,List.map_cons,List.sum_cons]
    exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right ..))

theorem call {body : Seq} {i dst : Nat} {ns : List Nat} {child : Layout}
    (ok : linkedOK g b m) (a : Mounted g b m saved l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem)
    (hit : BIR.Generic.fetch g.p.code ⟨l.id,f.block,f.pc⟩ = some row)
    (ready : readyAt b (owner g saved) l c row.origin rest h
      (.call body i ((g.plan l).addr l (.reg dst)) ns.length))
    (cont : scan g b (owner g saved) l h c f.block fuel (f.pc+1) rest)
    (load : Flow c r ls [] body r ls (ns.map raw).reverse)
    (small : ∀ n ∈ ns, n < 2^64) (mem : child ∈ g.p.functions)
    (index : number g.p.functions child.id = some i) (arity : ns.length = child.arity)
    (charge : fitsCall g (g.plan l) child) (dest : Scalar (g.plan l) l (.reg dst)) :
    Advances g b m root before (r.run c ls fs
      (code b (owner g saved) l row.origin (.call body i ((g.plan l).addr l (.reg dst)) ns.length) ++ rest) [])
      ((Change.call dst child.id ns).next g.p ⟨l.id,f,saved⟩ w row.origin) := by
  simp only [readyAt,Cmd.readyAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
  obtain ⟨key,⟨⟨⟨⟨checks,pre⟩,mid⟩,after⟩,sig⟩⟩ := ready
  have typesEq : types (ns.map raw).reverse = List.replicate ns.length .i64 := by
    rw [types,List.map_reverse]
    change (types (ns.map raw)).reverse = _
    rw [param_types,signatureOf,List.reverse_replicate]
  rw [← typesEq] at pre
  obtain ⟨_,_,path⟩ := load.run env checks pre
  have saved' := Chain.push (child := child.id) a env win live dest after mid cont stack
  obtain ⟨fn,hd,defn,link⟩ := private_link ok key mem index
  have args := scalar_args (s := g.space) (mem := r.mem) (Bool.and_eq_true_iff.mp charge).1 arity small
  obtain ⟨inner,post,_⟩ := prepare (ns := ns) link saved' (a.same ▸ env.healthy)
    (a.same ▸ env.global) ⟨args.arity,args.small⟩
  have ty := link.sig
  rw [← args.arity] at ty
  rw [← a.same] at defn
  have step := Linear.call_step (ls := ls) (r := r) (fs := fs)
    (ops := .localSet ((g.plan l).addr l (.reg dst))::rest) sig defn ty
  rw [a.same] at step
  simp only [code,Cmd.code,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨_,.one (path (.last (issuing (env.typed pre) post rfl step))),.live ?_⟩
  have exactLink : Checked g b m (owner g (⟨l.id,f,dst⟩::saved)) none child fn hd := by
    rw [owner,hit]; exact link
  exact activate exactLink saved' win.valid win.pages (Nat.le_trans (Nat.le_add_right ..) win.high)
    (win.callee charge) keep inner args (fun seg => seg)

end Oath.Wasm.Structural.Wrappers
