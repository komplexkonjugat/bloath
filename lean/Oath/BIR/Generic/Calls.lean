import Oath.BIR.Generic.Batch
import Oath.BIR.Generic.Scalar

/- A local call and a return are deterministic ticks. Only the linked
   arguments populate the new frame. All other transfers keep the full
   request/reply protocol, including callbacks and permission failures. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem arguments_frame (bound : bindArgs s bindings = some args) :
    (∀ a ∈ bindings, ∃ v, projectField s a.src a.path = some v ∧ a.type.accepts v ∧
      args (.slot a.slot) = some v) ∧
    (∀ x, (∀ a ∈ bindings, x ≠ .slot a.slot) → args x = none) := by
  induction bindings generalizing args with
  | nil => cases bound; exact ⟨(fun _ h => nomatch h),fun _ _ => rfl⟩
  | cons a rest ih =>
    simp [bindArgs,guard,Option.bind_eq_some_iff] at bound
    obtain ⟨v,read,valid,more,h,free,rfl⟩ := bound
    obtain ⟨each,other⟩ := ih h
    constructor
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨v,read,valid,ite_eq_left rfl⟩
      obtain ⟨u,load,typed,live⟩ := each b tail
      have ne : Loc.slot b.slot ≠ .slot a.slot := by
        intro eq
        rw [eq,free] at live
        contradiction
      exact ⟨u,load,typed,(ite_eq_right ne).trans live⟩
    · intro x outside
      exact (ite_eq_right (outside a (.head _))).trans (other x (fun b hb => outside b (.tail _ hb)))

theorem call_step (hit : fetch p (point s) = some i)
    (op : i.action = .direct dst width g bindings bytes)
    (bound : bindArgs s bindings = some args) (w : World) :
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.run (enter s dst g args),{w with memory := w.memory.enter}) := by
  intro j
  apply tick_iff hit
  simp only [execute,op,bound]

theorem call_entry (bound : bindArgs s bindings = some args) (dst g : Nat) (m : Memory) :
    let child := enter s dst g args
    point child = ⟨g,0,0⟩ ∧ child.saved = ⟨s.id,s.frame,dst⟩::s.saved ∧
    child.saved.length = s.saved.length + 1 ∧ m.enter.callers.length = m.callers.length + 1 ∧
    m.enter.leave = m ∧ (∀ r, child.frame.get (.reg r) = none) ∧
    (∀ slot, (∀ a ∈ bindings, slot ≠ a.slot) → child.frame.get (.slot slot) = none) ∧
    (∀ a ∈ bindings, ∃ v, projectField s a.src a.path = some v ∧ a.type.accepts v ∧
      child.frame.get (.slot a.slot) = some v) := by
  obtain ⟨each,other⟩ := arguments_frame bound
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun r => other (.reg r) (fun _ _ eq => nomatch eq),
    fun slot h => other (.slot slot) (fun a ha eq => h a ha (Loc.slot.inj eq)),each⟩

theorem resume_frame (caller : Saved Datum) (rest : List (Saved Datum)) (v : Datum) :
    let t := caller.resume rest v
    t.id = caller.id ∧ t.frame.block = caller.frame.block ∧ t.frame.pc = caller.frame.pc + 1 ∧
    t.saved = rest ∧ t.frame.get (.reg caller.dst) = some v ∧
    (∀ slot, t.frame.get (.slot slot) = caller.frame.get (.slot slot)) ∧
    ∀ x, x ≠ .reg caller.dst → t.frame.get x = caller.frame.get x := by
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => ?_,fun x ne => ?_⟩
  all_goals simp_all only [Saved.resume,Frame.write,ite_true,reduceCtorEq,ite_false]

theorem return_step {s : State} (hit : fetch p (point s) = some i) (op : i.action = .ret r)
    (live : s.frame.get (.reg r) = some v) (stack : s.saved = caller::rest) (w : World) :
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.run (caller.resume rest v),{w with memory := w.memory.leave}) := by
  intro j
  apply tick_iff hit
  simp only [execute,op,live,stack]

theorem top_return {s : State} (hit : fetch p (point s) = some i) (op : i.action = .ret r)
    (live : s.frame.get (.reg r) = some v) (stack : s.saved = []) (w : World) :
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.stop s (.returned v),{w with memory := w.memory.unwind}) := by
  intro j
  apply tick_iff hit
  simp only [execute,op,live,stack,finish]

theorem top_requires (hit : fetch p (point s) = some i) (op : i.action = .trap 4)
    (stack : s.saved = []) (w : World) :
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      j = (.stop s (if w.mode = .contract then .denied else .trap 4 i.origin),
        {w with memory := w.memory.unwind}) := by
  intro j
  apply tick_iff hit
  simp [execute,op,terminalExit,stack,finish]

-- A requires failure on entry to a callee is charged to the very call
-- that pushed its frame, also when the same definition is already live.
theorem requires_after_call (hit : fetch p (point s) = some i)
    (op : i.action = .direct dst width g bindings bytes) (bound : bindArgs s bindings = some args)
    (first : fetch p ⟨g,0,0⟩ = some trap) (fails : trap.action = .trap 4) (w : World) :
    let child := enter s dst g args
    let u := {w with memory := w.memory.enter}
    Step (dispatch p) (.run s,w) (.run child,u) ∧
    blame p child 4 trap.origin = (s.id,i.origin) ∧
    ∀ j, Step (dispatch p) (.run child,u) j ↔
      j = (.stop child (.trap 4 i.origin (some s.id)),{u with memory := u.memory.unwind}) := by
  intro child u
  exact ⟨(call_step hit op bound w _).mpr rfl,
    caller_blame (s := child) (caller := ⟨s.id,s.frame,dst⟩) (rest := s.saved) rfl hit first fails u⟩

theorem interrupt_step (hit : fetch p (point s) = some i) (op : i.action = .interrupt)
    (w : World) :
    let events := Event.interrupted (point s) i.origin :: w.history
    ∀ j, Step (dispatch p) (.run s,w) j ↔ j =
      match s.saved with
      | [] => (.stop s (.interrupt i.origin),⟨w.memory.unwind,events,w.mode⟩)
      | caller::rest => (.run (caller.resume rest (.word 0)),⟨w.memory.leave,events,w.mode⟩) := by
  intro events j
  have pkt : dispatch p (.run s,w) = Packets.Op.interrupt i.origin := by
    simp only [dispatch,hit,execute,op]; rfl
  unfold Step
  rw [pkt]
  have next : Packets.machine.next (i := (.run s,w)) (Packets.Op.interrupt i.origin) () =
      match s.saved with
      | [] => (.stop s (.interrupt i.origin),⟨w.memory.unwind,events,w.mode⟩)
      | caller::rest => (.run (caller.resume rest (.word 0)),⟨w.memory.leave,events,w.mode⟩) := by
    simp only [Packets.machine,Scope.track,Packets.core,Packets.update,Packets.next]
    cases s.saved <;> rfl
  rw [← next]
  exact ⟨fun ⟨_,eq⟩ => eq.symm,fun eq => ⟨(),eq.symm⟩⟩

theorem open_call (hit : fetch p (point s) = some i)
    (openOp : i.action = .effect bytes ∨ ∃ d width g bindings,
      i.action = .direct d width g bindings bytes ∧ bindArgs s bindings = none) (w : World) :
    dispatch p (.run s,w) = Packets.Op.request bytes ∧
    ∀ j, Step (dispatch p) (.run s,w) j ↔ ∃ r : Reply,
      ((r.resolve w.memory).1.next s,World.mk (r.update w.memory)
        (.interaction (point s) bytes r.events::w.history) w.mode) = j := by
  have pkt : dispatch p (.run s,w) = Packets.Op.request bytes := by
    simp only [dispatch,hit]
    rcases openOp with op | ⟨_,_,_,_,op,failed⟩
    · simp only [execute,op]; rfl
    · simp only [execute,op,failed]; rfl
  refine ⟨pkt,fun _ => ?_⟩
  unfold Step
  rw [pkt]
  rfl

namespace V31

-- A successful pairing accounts for *both* lists, in order. In
-- particular, zip cannot silently drop an argument or a parameter.
inductive Matched (l : Layout) (slots : List Slot) :
    List Argument → List Parameter → List Binding → Prop where
  | nil : Matched l slots [] [] []
  | cons (bound : l.binding slots a p = some b) (rest : Matched l slots as ps bs) :
      Matched l slots (a::as) (p::ps) (b::bs)

theorem matched_iff {as : List Argument} {ps : List Parameter} {l : Layout}
    (arity : as.length = ps.length) :
    (as.zip ps).mapM (fun (a,p) => l.binding slots a p) = some bs ↔ Matched l slots as ps bs := by
  induction as generalizing ps bs with
  | nil =>
    cases ps with
    | cons => contradiction
    | nil => exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; rfl⟩
  | cons a as ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      have tail := Nat.succ.inj arity
      rw [List.zip_cons_cons,List.mapM_cons]
      constructor
      · intro h
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
        obtain ⟨b,hb,bs,rest,rfl⟩ := h
        exact .cons hb ((ih tail).mp rest)
      · intro h
        cases h with
        | cons bound more => simp only [bound,(ih tail).mpr more]; rfl

theorem binding_typed {l : Layout} (bound : l.binding slots a p = some b) :
    (p.convention = 0 ∨ p.convention = 2) ∧ b.slot = p.slot ∧ l.input p.ty = some b.type ∧
    l.actual p.ty a = some (b.src,b.path) ∧
    ∃ slot, nth slots p.slot = some slot ∧ slot.id = p.slot ∧ slot.ty = p.ty ∧
      a.transfers l p b.type slot.kind = true := by
  delta Layout.binding at bound
  simp [guard,Option.bind_eq_some_iff,-beq_iff_eq,-not_and] at bound
  obtain ⟨slot,here,t,input,⟨id,ty,kind⟩,src,path,actual,rfl⟩ := bound
  refine ⟨?_,rfl,input,actual,slot,here,id,ty,kind⟩
  rcases Bool.or_eq_true_iff.mp kind with read | moved
  · exact .inl (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp read).1).2)
  · have byValue := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp moved).1).1
    exact .inr (Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp byValue).1).1)

theorem Matched.slots (paired : Matched l decls as ps bs) :
    bs.length = ps.length ∧ bs.map Binding.slot = ps.map Parameter.slot := by
  induction paired with
  | nil => exact ⟨rfl,rfl⟩
  | cons head _ ih => simp [ih.1,ih.2,(binding_typed head).2.1]

theorem call_typed {f : Function} (ok : f.call l d args bytes = some op) :
    f.signature l d args ∧ ∃ t bs, l.input f.result = some t ∧ Matched l f.slots args f.params bs ∧
      op = .direct d (resultWidth t) f.id bs bytes := by
  simp [Function.call,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨sig,t,result,bs,paired,rfl⟩ := ok
  exact ⟨sig,t,bs,result,(matched_iff sig.2.2.2.2.1).mp paired,rfl⟩

theorem linked_call {m : Module} (ok : m.linkCall l d g args bytes = some op) :
    ∃ key f, nth m.refs g = some (.callee key) ∧ f ∈ m.frames ∧ f.fn.id = g ∧
      f.fn.signature l d args ∧ ∃ t bs, l.input f.fn.result = some t ∧
        Matched l f.fn.slots args f.fn.params bs ∧ op = .direct d (resultWidth t) g bs bytes := by
  delta Module.linkCall at ok
  cases ref : nth m.refs g with
  | none => rw [ref] at ok; contradiction
  | some r =>
    rw [ref] at ok
    cases r <;> try contradiction
    case callee key =>
      dsimp only at ok
      obtain ⟨f,found,call⟩ := Option.bind_eq_some_iff.mp ok
      have same := List.find?_some found
      have id : f.fn.id = g := Nat.eq_of_beq_eq_true same
      obtain ⟨sig,t,bs,ty,paired,op⟩ := call_typed call
      exact ⟨key,f,rfl,List.mem_of_find?_eq_some found,id,sig,t,bs,ty,paired,by rw [op,id]⟩

theorem call_unresolved {m : Module} {row : Row} (op : row.op = .Call d g args)
    (raw : row.instruction.action = .effect bytes) (missing : m.linkCall l d g args bytes = none) :
    m.lower l row = row.instruction ∧
    ∀ p mode s mem, execute p mode s mem (m.lower l row) = .request bytes := by
  have eq : m.lower l row = row.instruction := by
    delta Module.lower
    cases row.ownership <;> simp only [op,raw,missing,Option.getD_none]
    rw [← raw]
  exact ⟨eq,fun _ _ _ _ => by simp only [eq,execute,raw]⟩

theorem external_call {row : Row}
    (raw : rowAction l row.ownership row.op payload = some (row.instruction.action,spans))
    (external : (row.op matches .CallFn .. | .CCall ..) = true) (m : Module) :
    (m.lower l row).action = .effect payload := by
  delta Module.lower
  cases op : row.op <;> rw [op] at external <;> try contradiction
  all_goals
    rw [op] at raw
    have eq : some (Action.effect payload,[]) = some (row.instruction.action,spans) := by
      cases h : row.ownership <;> rw [h] at raw <;> exact raw
    exact (Prod.mk.inj (Option.some.inj eq)).1.symm

end V31
end Oath.BIR.Generic
