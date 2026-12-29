import Oath.Wasm.Activation

/- Scalar effects and stack transfer. The computation of the outgoing
   BIR frame is independent of the layout, labels and residual Wasm code. -/
namespace Oath.Wasm.Structural
open Oath.BIR (Loc Origin Saved)
open Oath.BIR.Generic (Values Datum Config World)
set_option backward.match.sparseCases false

inductive Change where
  | write (dst : Loc) (value : Nat) (kill : Option Loc)
  | forget (slot : Nat)
  | jump (b : Nat)
  | call (dst id : Nat) (ns : List Nat)
  | ret (n : Nat)
  | trap (k : Nat)

def Change.next (p : Program) (s : BIR.Generic.State) (w : World) (o : Origin) : Change → Config
  | .write d n kill => (.run (s.write d (.word n) kill),w)
  | .forget slot => (.run (BIR.Generic.release s slot),w)
  | .jump b => (.run (s.goto b),w)
  | .call dst id ns =>
    (.run (BIR.Generic.enter s dst id (input ns)),{w with memory := w.memory.enter})
  | .ret n =>
    match s.saved with
    | [] => (.stop s (.returned (.word n)),{w with memory := w.memory.unwind})
    | f::fs => (.run (f.resume fs (.word n)),{w with memory := w.memory.leave})
  | .trap k => (.stop s (BIR.Generic.terminalExit p.code w.mode s k o),{w with memory := w.memory.unwind})

-- This relation has no target control, locals, store or step count.
inductive Computes (p : Program) (l : Layout) (v : Values) : Statement → Change → Prop where
  | write : x.eval v = some n → n < 2^64 → Computes p l v (.put d x) (.write d n kill)
  | forget : Computes p l v .forget (.forget i)
  | jump : x.eval v = some b → (p.blocks l).contains b = true → Computes p l v (.jump x) (.jump b)
  | call : readArgs v xs = some ns → g ∈ p.functions → number p.functions g.id = some i →
      ns.length = g.arity → Computes p l v (.call d i xs) (.call d g.id ns)
  | ret : v (.reg r) = some (.word n) → Computes p l v (.ret r) (.ret n)
  | trap : Computes p l v (.fail k) (.trap k)
  | pass : x.eval v = some 0 → Computes p l v next delta →
      Computes p l v (.check x k next) delta
  | fail : x.eval v = some 1 → Computes p l v (.check x k next) (.trap k)

def Matches (p : Program) (m : Module) (t : State) (i : Config) :=
  (∃ o, sourceOut i o ∧ targetOut t o) ∨ ∃ s w, i = (.run s,w) ∧ Running p m t s

variable {p : Program} {m : Module} {l : Layout} {h : Point} {c : Site} {ls : Locals}
  {fs : List Frame} {saved : List (Saved Datum)} {f : BIR.Frame Datum}
  {o : Origin} {rest : List Instr} {fuel n k : Nat} {w : World}

def Advances (p : Program) (m : Module) (t : State) (i : Config) :=
  ∃ u, Segment t u ∧ Matches p m u i

theorem write_step {dst : Loc} (a : Active p m l h c) (env : Env c ls fs)
    (live : Readable l f.get c ls) (stack : Suspended p m saved fs)
    (ass : assignment l c dst rest = true)
    (before : c.ready (.localSet (l.addr dst)::rest) [.i64] = true)
    (cont : walk p l h c f.block fuel (f.pc+1) rest = true)
    (small : n < 2^64) (kill : Option Loc) :
    Advances p m (c.atOps ls fs (.localSet (l.addr dst)::rest) [raw n])
      (.run ⟨l.id,f.write dst (.word n) kill,saved⟩,w) := by
  simp only [assignment,Bool.and_eq_true_iff,decide_eq_true_eq] at ass
  obtain ⟨⟨has,ty⟩,after⟩ := ass
  have e := env.update ty n
  refine ⟨_,.last (issuing (env.typed (xs := [raw n]) before)
    (e.typed (xs := []) after) rfl (set_word ty)),.inr ⟨_,_,rfl,?_⟩⟩
  exact .atRow a e (live.write has ty small kill) stack cont (fun seg => seg)

theorem jump_step {b : Nat} (a : Active p m l h c) (env : Env c ls fs)
    (live : Readable l f.get c ls) (stack : Suspended p m saved fs)
    (before : c.ready (.localSet l.pc::.br 1::rest) [.i64] = true)
    (mid : c.ready (.br 1::rest) [] = true) (ty : c.ty l.pc = some .i64)
    (target : jumpTarget c = some h) (after : h.site.ready h.ops [] = true)
    (mem : (p.blocks l).contains b = true) :
    Advances p m (c.atOps ls fs (.localSet l.pc::.br 1::rest) [raw b])
      (.run ⟨l.id,f.goto b,saved⟩,w) := by
  have e := env.update ty b
  have first := issuing (env.typed (xs := [raw b]) before) (e.typed (xs := []) mid) rfl (set_word ty)
  have next := e.move a.head.1 (a.head.2.trans a.same.symm)
  refine ⟨_,.more first ?_ (.last (issuing (e.typed (xs := []) mid)
    (next.typed (xs := []) after) rfl (restart_loop target))),.inr ⟨_,_,rfl,?_⟩⟩
  · simp only [rank,Site.atOps,weight,Site.frame,List.length_cons,Nat.succ_add]
    exact Nat.lt_succ_self _
  · exact to_block a e (live.pc b) stack mem (read_after ty) (fun seg => seg)

theorem return_step (a : Active p m l h c) (env : Env c ls fs)
    (stack : Suspended p m saved fs) (small : n < 2^64)
    (ready : c.ready (.ret::rest) [.i64] = true) :
    Advances p m (c.atOps ls fs (.ret::rest) [raw n])
      ((Change.ret n).next p ⟨l.id,f,saved⟩ w o) := by
  have leave : ∀ (frames : List Frame),
      dispatch (c.atOps ls frames (.ret::rest) [raw n]) =
      some (.tick ⟨store c.m,result,match frames with
        | [] => .returned [raw n]
        | g::gs => .run {g with stack := raw n::g.stack} gs⟩) := by
    intro frames
    change Cursor.leave ⟨store c.m,result,c.frame ls rest [raw n],frames⟩ true = _
    unfold Cursor.leave
    simp only [Site.frame,a.sig]
    cases frames <;> rfl
  have pre := env.typed (xs := [raw n]) ready
  cases stack with
  | nil =>
    have post : (State.mk (store c.m) result (.returned [raw n])).typed = true :=
      Bool.and_eq_true_iff.mpr ⟨env.healthy,rfl⟩
    exact ⟨_,.last (issuing pre post rfl (leave [])),.inl ⟨.returned n,rfl,small,rfl⟩⟩
  | @push l' h' d ls' fs' g saved dst tail fuel active outer live ass before cont stack =>
    obtain ⟨u,seg,done⟩ := write_step (w := {w with memory := w.memory.leave})
      active outer live stack ass before cont small none
    have step := leave (d.frame ls' (.localSet (l'.addr (.reg dst))::tail) []::fs')
    rw [a.same,← active.same] at step
    refine ⟨u,.more (issuing pre (outer.typed (xs := [raw n]) before) rfl step) ?_ seg,done⟩
    simp only [rank,Site.atOps,weight,Site.frame,List.map_cons,List.sum_cons]
    exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right ..))

theorem call_transfer {dst i : Nat} {g : Layout} {args : List Loc} {ns : List Nat}
    (ok : staticOK p m = true) (a : Active p m l h c) (env : Env c ls fs)
    (live : Readable l f.get c ls) (stack : Suspended p m saved fs)
    (ready : (Statement.call dst i args).ready l c o rest h = true)
    (cont : walk p l h c f.block fuel (f.pc+1) rest = true)
    (reads : readArgs f.get args = some ns) (member : g ∈ p.functions)
    (index : number p.functions g.id = some i) (arity : ns.length = g.arity) :
    Advances p m (c.atOps ls fs ((Statement.call dst i args).ops l o ++ rest) [])
      ((Change.call dst g.id ns).next p ⟨l.id,f,saved⟩ w o) := by
  simp only [Statement.ready,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨load,after⟩,ass⟩,sig⟩ := ready
  obtain ⟨path,pre,len,small⟩ := load_args (xs := []) env live load reads
  have saved' := Suspended.push a env live ass after cont stack
  obtain ⟨fn,hd,defn,link⟩ := linked ok member index
  obtain ⟨post,run⟩ := activate ok link saved' arity small
  have ty := (Active.sig (c := (top m fn).site) (h := hd) (l := g) (p := p) (m := m) ⟨rfl,link⟩)
  change fn.sig = _ at ty
  rw [← len] at sig
  rw [← arity] at ty
  rw [← a.same] at defn
  simp only [List.append_nil] at pre path
  simp only [Statement.ops,List.append_assoc,List.cons_append,List.nil_append]
  have d := call_step (ls := ls) (fs := fs) (ops := .localSet (l.addr (.reg dst))::rest) sig defn ty
  rw [a.same] at d
  exact ⟨_,path (.last (issuing (env.typed pre) post rfl d)),.inr ⟨_,_,rfl,run⟩⟩

end Oath.Wasm.Structural
