import Oath.Wasm.Heap.Service

namespace Oath.Wasm.Structural.Heap
open Linear
open Ground (Eventually must)
set_option backward.match.sparseCases false

variable {host : Service} {s t u : State} {c : Site} {ls : Locals} {r : Ram}
  {tail : List Instr} {q : Request} {p : Nat}

def bound (m : Module) :=
  m.imports = imports ∧ m.types.head? = some (signatureOf 3)

def callSite (c : Site) (r : Ram) (ls : Locals) (tail : List Instr) (q : Request) :=
  r.run c ls [] (.call q.op::tail) q.args

-- This failure is outside the BIR trap alphabet. Preserve the request,
-- the pre-call memory, and the decision that caused the exception.
def Exhausted (host : Service) (t : State) :=
  ∃ c r ls tail q, q.valid ∧ q.op ≠ 2 ∧ host q = some 0 ∧
    Step host (callSite c r ls tail q) t ∧ t = (callSite c r ls tail q).abort .memory

theorem exhausted_terminal (h : Exhausted host t) :
    t.store.poisoned = true ∧ t.control = .trapped .memory ∧
    (∀ e, t.trapOK 0 e = false) ∧ ∀ key args, t.reuse key args = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Request.bounds (h : q.valid) :
    q.op < 3 ∧ q.old < 2^64 ∧ q.cap < 2^64 ∧ q.want < 2^64 := by
  refine ⟨?_,?_,?_,h.1⟩
  · rcases h.2 with ⟨e,_⟩|⟨e|⟨e,_⟩,_⟩ <;> rw [e] <;> decide
  · rcases h.2 with ⟨_,e,_⟩|⟨_,a⟩
    · rw [e]; decide
    · exact widen32 (Nat.le_of_lt a.ptr)
  · rcases h.2 with ⟨_,_,e⟩|⟨_,a⟩
    · rw [e]; decide
    · exact widen32 (Nat.le_of_lt a.count)

theorem imported (link : bound c.m) (valid : q.valid) :
    issue (callSite c r ls tail q) = none := by
  have size : c.m.funcImports.length = 3 := by rw [Module.funcImports,link.1]; rfl
  have noBody : c.m.definition q.op = none := by
    rw [Module.definition,ite_eq_left (show q.op < c.m.funcImports.length by
      rw [size]; exact (Request.bounds valid).1)]
  have noStep : dispatch (callSite c r ls tail q) = none := by
    change Cursor.perform ⟨r.install c.m,result,c.frame ls tail q.args,[]⟩ (.call q.op) = none
    delta Cursor.perform
    dsimp only [Site.frame,Ram.install]
    generalize effect c.m c.fn.sig c.fn.body (.call q.op) = e
    cases e with
    | none => rfl
    | some e =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      generalize operands e.pop q.args = args
      cases args with
      | none => rfl
      | some args =>
        obtain ⟨vs,zs⟩ := args
        cases vs <;> simp [Cursor.call,Frame.make,noBody]
  rw [issue,noStep]; split <;> rfl

theorem adapter (link : bound c.m) (valid : q.valid)
    (typed : (callSite c r ls tail q).typed) (reply : checked host q = some p) :
    next host (callSite c r ls tail q) =
      if p = 0 then some ((callSite c r ls tail q).abort .memory)
      else do
        let m ← relocate q p r.mem
        let t := Ram.run {r with mem := m} c ls [] tail [raw p]
        guard t.typed
        return t := by
  rw [next,imported link valid]
  obtain ⟨_,a,b,d⟩ := Request.bounds valid
  change resume host (callSite c r ls tail q) = _
  unfold resume
  rw [typed]
  simp only [callSite,Ram.run,Ram.install,Site.frame,Request.args,link.1,link.2,
    raw_bits a,raw_bits b,raw_bits d,reply,guard,bind,Option.bind]
  rfl

-- A nonempty path of actual steps in the open machine.
inductive Chain (host : Service) : State → State → Prop where
  | one {s t : State} : Step host s t → Chain host s t
  | join {s u t : State} : Chain host s u → Chain host u t → Chain host s t

theorem Chain.tick (h : issue s = some (.tick t)) : Chain host s t :=
  .one (by rw [Step,next,h])

theorem Chain.closed (h : Segment s t) : Chain host s t := by
  induction h with
  | last h => exact .tick h
  | more h _ _ ih => exact .join (.tick h) ih

theorem Chain.follow {goal : State → Prop} (path : Chain host s t)
    (done : Eventually (must (Step host)) goal t) : Eventually (must (Step host)) goal s := by
  induction path with
  | one h =>
    exact .step _ (Step host _) ⟨⟨_,h⟩,fun _ e => e⟩
      (fun _ e => (Option.some.inj (e.symm.trans h)).symm ▸ done)
  | join _ _ first last => exact first (last done)

theorem service_step (contract : Contract host) (link : bound c.m) (env : Context c r ls [])
    (space : heapStop ≤ r.mem.size) (valid : q.valid)
    (pre : c.ready (.call q.op::tail) [.i64,.i64,.i64]) (post : c.ready tail [.i64]) :
    (∃ t, Step host (callSite c r ls tail q) t ∧ host q = some 0 ∧ Exhausted host t) ∨
    ∃ p m, q.grant p ∧ Changed q p r.mem m ∧ Patch r.mem m heapStart heapBytes ∧
      Step host (callSite c r ls tail q) (Ram.run {r with mem := m} c ls [] tail [raw p]) := by
  obtain ⟨p,h,allowed⟩ := contract q valid
  have ok : checked host q = some p :=
    Option.filter_eq_some_iff.mpr ⟨h,decide_eq_true ⟨valid,allowed⟩⟩
  have step := adapter link valid (env.typed (xs := q.args) pre) ok
  by_cases zero : p = 0
  · subst p
    rw [ite_eq_left rfl] at step
    have op : q.op ≠ 2 := by
      intro eq
      rcases allowed with a|a
      · exact a.2 eq
      · rw [Request.grant,ite_eq_left eq] at a; contradiction
    exact .inl ⟨_,step,h,_,_,_,_,_,valid,op,h,step,rfl⟩
  · have grant := allowed.resolve_left (fun bad => zero bad.1)
    obtain ⟨m,hit,change,patch⟩ := relocate_ok valid grant space
    have after := (env.memory (u := {r with mem := m}) patch.pages patch.limit).typed
      (xs := [raw p]) post
    rw [ite_eq_right zero,hit] at step
    refine .inr ⟨p,m,grant,change,patch,?_⟩
    simp only [Step,step,bind,Option.bind,guard,after,ite_true]; rfl

end Oath.Wasm.Structural.Heap
