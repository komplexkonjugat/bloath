import Oath.Wasm.Linear.Activate

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Saved Origin)
open Oath.BIR.Generic (Datum Config World Instruction)
set_option backward.match.sparseCases false

def Untouched (s : Space) (before after : Memory) :=
  ∀ i, i < s.floor → after.read i = before.read i

-- A failed nested requirement keeps its source blame site. The Wasm
-- record identifies the physical stopping instruction, as does the
-- stopped BIR state. A normal return restores the initial stack pointer.
inductive Final (g : Image) (before : Memory) (t : State) : Config → Prop where
  | word {s w n mem} : t.store.memory = some mem → Untouched g.space before mem →
      t.store.globals = [raw g.space.top] → targetOut t (.returned n) →
      Final g before t (.stop s (.returned (.word n)),w)
  | trap {s w k row mem u} :
      BIR.Generic.fetch g.p.code (BIR.Generic.point s) = some row →
      t.trapOK 0 (record s.id row.origin k) → t.store.memory = some u →
      Untouched g.space before mem → Patch mem u 0 16 →
      Final g before t (.stop s (BIR.Generic.terminalExit g.p.code .frozen s k row.origin),w)

def Matches (g : Image) (m : Module) (before : Memory) (t : State) (j : Config) :=
  Final g before t j ∨ ∃ s w mem, j = (.run s,w) ∧ Running g m t s ∧
    t.store.memory = some mem ∧ Untouched g.space before mem

def Advances (g : Image) (m : Module) (before : Memory) (t : State) (j : Config) :=
  ∃ u, Segment t u ∧ Matches g m before u j

variable {g : Image} {m : Module} {before : Memory} {t : State} {j : Config}
  {l : Layout} {c : Site} {h : Point} {ls : Locals} {fs : List Frame}
  {r : Ram} {saved : List (Saved Datum)} {f : BIR.Frame Datum} {row : Instruction}
  {rest : List Instr} {w : World} {n fuel : Nat} {o : Origin}

theorem Final.out (done : Final g before t j) : ∃ o, sourceOut j o ∧ targetOut t o := by
  cases done with
  | word _ _ _ out => exact ⟨.returned _,rfl,out⟩
  | @trap s w k row _ _ _ trap _ _ _ =>
    exact ⟨.trap k,trap_result (p := g.p) (s := s) (o := row.origin) (w := {w with mode := .frozen})
      rfl,_,_,trap⟩

theorem Final.caller (done : Final g before t j) :
    ∃ mem, t.store.memory = some mem ∧
      ∀ i, 16 ≤ i → i < g.space.floor → mem.read i = before.read i := by
  cases done with
  | word memory keep => exact ⟨_,memory,fun i _ => keep i⟩
  | trap _ _ memory keep p =>
    exact ⟨_,memory,fun i lo hi => (p.outside i (.inr lo)).trans (keep i hi)⟩

theorem Active.ty {x : BIR.Loc} (a : Active g m l h c)
    (dst : Scalar (g.plan l) l x) : c.ty ((g.plan l).addr l x) = some .i64 :=
  a.link.locals _ (Nat.le_of_lt (addr_lt _ (Bool.and_eq_true_iff.mp dst).1))

theorem resume_step {dst : Nat} (a : Active g m l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem) (dest : Scalar (g.plan l) l (.reg dst))
    (post : c.ready rest []) (pre : c.ready (.localSet ((g.plan l).addr l (.reg dst))::rest) [.i64])
    (cont : walk g l h c f.block fuel (f.pc+1) rest) (small : n < 2^64) :
    Advances g m before (r.run c ls fs (.localSet ((g.plan l).addr l (.reg dst))::rest) [raw n])
      (.run ⟨l.id,f.write (.reg dst) (.word n) none,saved⟩,w) := by
  have ty := a.ty dest
  have after := env.update ty n
  refine ⟨_,.last (issuing (env.typed (xs := [raw n]) pre)
    (after.typed (xs := []) post) rfl ?_),.inr ⟨_,_,_,rfl,
      .atRow a after win (live.assign dest ty small none) stack cont rfl (fun seg => seg),rfl,keep⟩⟩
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

theorem return_step (a : Active g m l h c) (env : Context c r ls fs)
    (stack : Suspended g m r saved fs) (small : n < 2^64) (keep : Untouched g.space before r.mem)
    (ready : c.ready (.ret::rest) [.i64]) :
    Advances g m before (r.run c ls fs (.ret::rest) [raw n])
      ((Change.ret n).next g.p ⟨l.id,f,saved⟩ w o) := by
  have leave : ∀ (frames : List Frame),
      dispatch (r.run c ls frames (.ret::rest) [raw n]) =
      some (.tick ⟨r.install c.m,result,match frames with
        | [] => .returned [raw n]
        | caller::tail => .run {caller with stack := raw n::caller.stack} tail⟩) := by
    intro frames
    change Cursor.leave ⟨r.install c.m,result,c.frame ls rest [raw n],frames⟩ true = _
    unfold Cursor.leave
    simp only [Site.frame,a.link.sig]
    cases frames <;> rfl
  have pre := env.typed (xs := [raw n]) ready
  cases stack with
  | nil restored =>
    have post : (State.mk (r.install c.m) result (.returned [raw n])).typed = true :=
      Bool.and_eq_true_iff.mpr ⟨env.healthy,rfl⟩
    exact ⟨_,.last (issuing pre post rfl (leave [])),.inl
      (.word rfl keep (by rw [← restored]; rfl) ⟨small,rfl⟩)⟩
  | @push _ l' h' d ls' fs' frame saved dst tail fuel active outer win live dest post check cont stack =>
    obtain ⟨u,seg,done⟩ := resume_step (w := {w with memory := w.memory.leave})
      active outer win live stack keep dest post check cont small
    have step := leave (d.frame ls' (.localSet ((g.plan l').addr l' (.reg dst))::tail) []::fs')
    rw [a.same,← active.same] at step
    refine ⟨u,.more (issuing pre (outer.typed (xs := [raw n]) check) rfl step) ?_ seg,done⟩
    simp only [rank,Ram.run,weight,Site.frame,List.map_cons,List.sum_cons]
    exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right ..))

theorem call_transfer {body : Seq} {i dst : Nat} {ns : List Nat} {child : Layout}
    (ok : staticOK g m) (a : Active g m l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls f.get)
    (stack : Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs)
    (keep : Untouched g.space before r.mem)
    (ready : (Cmd.call body i ((g.plan l).addr l (.reg dst)) ns.length).readyAt l c o rest h)
    (cont : walk g l h c f.block fuel (f.pc+1) rest)
    (load : Flow c r ls [] body r ls (ns.map raw).reverse)
    (small : ∀ n ∈ ns, n < 2^64) (mem : child ∈ g.p.functions)
    (index : number g.p.functions child.id = some i) (arity : ns.length = child.arity)
    (charge : fitsCall g (g.plan l) child) (dest : Scalar (g.plan l) l (.reg dst)) :
    Advances g m before (r.run c ls fs
      ((Cmd.call body i ((g.plan l).addr l (.reg dst)) ns.length).code l o ++ rest) [])
      ((Change.call dst child.id ns).next g.p ⟨l.id,f,saved⟩ w o) := by
  simp only [Cmd.readyAt,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨checks,pre⟩,mid⟩,after⟩,sig⟩ := ready
  have typesEq : types (ns.map raw).reverse = List.replicate ns.length .i64 := by
    rw [types,List.map_reverse]
    change (types (ns.map raw)).reverse = _
    rw [param_types,signatureOf,List.reverse_replicate]
  rw [← typesEq] at pre
  obtain ⟨_,_,path⟩ := load.run env checks pre
  have saved' := Suspended.push a env win live dest after mid cont stack
  obtain ⟨fn,hd,defn,link⟩ := linked ok mem index
  have args := scalar_args (s := g.space) (mem := r.mem) (Bool.and_eq_true_iff.mp charge).1 arity small
  obtain ⟨post,run⟩ := activate link saved' win.valid win.pages
    (Nat.le_trans (Nat.le_add_right ..) win.high) (win.callee charge)
    (a.same ▸ env.healthy) (a.same ▸ env.global) args
  have ty := link.sig
  rw [← args.arity] at ty
  rw [← a.same] at defn
  have step := call_step (ls := ls) (r := r) (fs := fs)
    (ops := .localSet ((g.plan l).addr l (.reg dst))::rest) sig defn ty
  rw [a.same] at step
  simp only [Cmd.code,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,path (.last (issuing (env.typed pre) post rfl step)),.inr ⟨_,_,_,rfl,run,rfl,keep⟩⟩

end Oath.Wasm.Structural.Linear
