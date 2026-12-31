import Oath.Wasm.Certificate

namespace Oath.Wasm.Structural
open Oath.BIR (Loc Saved)
open Oath.BIR.Generic (Values Datum)
set_option backward.match.sparseCases false

structure Active (p : Program) (m : Module) (l : Layout) (h : Point) (c : Site) : Prop where
  same : c.m = m
  link : Linked p m l c.fn h

variable {p : Program} {m : Module} {l : Layout} {h : Point} {c : Site} {ls : Locals}
  {fs : List Frame} {f : Definition} {ns : List Nat} {b : Nat}

theorem Active.sig (a : Active p m l h c) : c.fn.sig = signatureOf l.arity := by
  have ok := a.link.layout
  simp only [Layout.matchesFn,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  exact ok.1.1.1

theorem Active.head (a : Active p m l h c) : h.site.fn = c.fn ∧ h.site.m = m := by
  obtain ⟨fn,modEq,_⟩ := loop_head a.link.located
  exact ⟨fn,modEq⟩

-- Each saved pair carries its own local map, the actual residual code
-- after the call, and a checked destination. Do not equate frames by id.
inductive Suspended (p : Program) (m : Module) : List (Saved Datum) → List Frame → Prop where
  | nil : Suspended p m [] []
  | push {l h c ls fs frame saved dst rest fuel} :
      Active p m l h c → Env c ls fs → Readable l frame.get c ls →
      assignment l c (.reg dst) rest = true →
      c.ready (.localSet (l.addr (.reg dst))::rest) [.i64] = true →
      walk p l h c frame.block fuel (frame.pc+1) rest = true →
      Suspended p m saved fs →
      Suspended p m (⟨l.id,frame,dst⟩::saved)
        (c.frame ls (.localSet (l.addr (.reg dst))::rest) []::fs)

theorem suspended_typed {saved : List (Saved Datum)} (r : Suspended p m saved fs) :
    Frame.callers m result result fs = true := by
  cases r with
  | nil => rfl
  | @push l h c ls fs frame saved dst rest fuel a env _ _ ready =>
    rw [← a.same]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨env.fn,env.bindings⟩,env.params⟩,ready⟩,env.callers⟩

inductive Running (p : Program) (m : Module) : State → BIR.Generic.State → Prop where
  | atRow {l h c ls fs frame saved rest fuel t} :
      Active p m l h c → Env c ls fs → Readable l frame.get c ls →
      Suspended p m saved fs → walk p l h c frame.block fuel frame.pc rest = true →
      Leads t (c.atOps ls fs rest []) → Running p m t ⟨l.id,frame,saved⟩

theorem to_block {v : Values} {saved : List (Saved Datum)} {t : State}
    (a : Active p m l h c) (env : Env c ls fs) (live : Readable l v c ls)
    (stack : Suspended p m saved fs) (mem : (p.blocks l).contains b = true)
    (pc : c.get ls l.pc = some (raw b)) (go : Leads t (h.state ls fs)) :
    Running p m t ⟨l.id,⟨b,0,v⟩,saved⟩ := by
  obtain ⟨fn,modEq⟩ := a.head
  have slot := (Site.get_move fn ls l.pc).trans pc
  obtain ⟨q,route,ok⟩ := any_some (List.all_eq_true.mp a.link.blocks b (List.mem_of_elem_eq_true mem))
  obtain ⟨path,g,n⟩ := dispatch_pc route (env.move fn (modEq.trans a.same.symm)) slot
  have f' := g.trans fn
  have m' := n.trans modEq
  exact .atRow (h := h) (c := q.site) ⟨m',f'.symm ▸ a.link⟩
    (env.move f' (m'.trans a.same.symm)) (live.move f') stack ok (go.thenDo path)

def newFrame (f : Definition) (ns : List Nat) : Frame := ⟨f,f.body.ops,params ns,[],[]⟩

theorem activate {saved : List (Saved Datum)} (ok : staticOK p m = true)
    (link : Linked p m l f h) (stack : Suspended p m saved fs)
    (len : ns.length = l.arity) (small : ∀ n ∈ ns, n < 2^64) :
    let t := State.mk (store m) result (.run (newFrame f ns) fs)
    t.typed = true ∧ Running p m t ⟨l.id,⟨0,0,input ns⟩,saved⟩ := by
  let c := (top m f).site
  have active : Active p m l h c := ⟨rfl,link⟩
  obtain ⟨live,pc,bindings,inputs⟩ := installed link.layout len small
  have calls : Frame.callers c.m result c.fn.sig.effect.push fs = true := by
    rw [active.sig]; exact suspended_typed stack
  have env : Env c (params ns) fs :=
    ⟨(Bool.and_eq_true_iff.mp ok).1,link.valid,bindings,inputs,calls⟩
  obtain ⟨go,_⟩ := loop_entry link.located env
  refine ⟨?_,to_block active env live stack link.initial pc go⟩
  exact env.typed (xs := []) (loop_head link.located).2.2

def readArgs (v : Values) (args : List Loc) :=
  args.mapM (fun x => (v x).bind Datum.asWord)

theorem load_args {v : Values} {args : List Loc} {ops : List Instr} {xs : Stack}
    (env : Env c ls fs) (live : Readable l v c ls)
    (ok : loadOK l c ops args (types xs) = true) (argsOk : readArgs v args = some ns) :
    let ys := (ns.map raw).reverse ++ xs
    Leads (c.atOps ls fs (gets l args ++ ops) xs) (c.atOps ls fs ops ys) ∧
      c.ready ops (types ys) = true ∧ ns.length = args.length ∧ ∀ n ∈ ns, n < 2^64 := by
  induction args generalizing ns xs with
  | nil => cases argsOk; exact ⟨fun h => h,ok,rfl,fun _ h => nomatch h⟩
  | cons x args ih =>
    rw [readArgs,List.mapM_cons] at argsOk
    obtain ⟨n,h,rest⟩ := Option.bind_eq_some_iff.mp argsOk
    obtain ⟨tail,reads,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨w,src,val⟩ := Option.bind_eq_some_iff.mp h
    cases w <;> cases val
    obtain ⟨small,_,ty,get⟩ := live.get src
    obtain ⟨first,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨go,ready,len,lt⟩ := ih (xs := raw n::xs) next reads
    have mid : c.ready (gets l args ++ ops) (.i64::types xs) = true := by
      cases args with
      | nil => exact next
      | cons => exact (Bool.and_eq_true_iff.mp next).1
    have step : Leads _ _ := straight (op := .localGet (l.addr x)) (xs := xs) (ys := raw n::xs)
      env first mid (get_word ty get)
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨step.thenDo go,ready,congrArg Nat.succ len,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact small
    · exact lt _ mem

theorem call_step {i : Nat} {ops : List Instr}
    (sig : c.m.signatureAt i = some (signatureOf ns.length))
    (fn : c.m.definition i = some f) (ty : f.sig = signatureOf ns.length) :
    dispatch (c.atOps ls fs (.call i::ops) (ns.map raw).reverse) =
      some (.tick ⟨store c.m,result,.run (newFrame f ns) (c.frame ls ops []::fs)⟩) := by
  have args : types (ns.map raw) = (signatureOf ns.length).params := by
    clear sig ty
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      change Val.i64::types (rest.map raw) = _
      rw [ih]; rfl
  have pop : operands (signatureOf ns.length).effect.pop (ns.map raw).reverse =
      some ((ns.map raw).reverse,[]) := by
    have eq : types (ns.map raw).reverse = (signatureOf ns.length).effect.pop := by
      rw [Signature.effect,← args,types,List.map_reverse]; rfl
    rw [← eq,operands]
    have len (xs : Stack) : (types xs).length = xs.length := List.length_map _
    simp only [len,List.take_length,List.drop_length,ite_true]
  let cur : Cursor := ⟨store c.m,result,c.frame ls ops (ns.map raw).reverse,fs⟩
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

end Oath.Wasm.Structural
