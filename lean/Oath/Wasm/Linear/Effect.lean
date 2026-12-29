import Oath.Wasm.Linear.Lower
import Oath.BIR.Generic.Arrays

/- The evidence at a row consists of actual straight-line instructions
   followed by one of the checked transfers. On fall-through the new
   store must be unchanged everywhere outside this activation. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc Origin)
open Oath.BIR.Generic (Instruction Datum Values Config World execute)
set_option backward.match.sparseCases false

inductive Performs (g : Image) (l : Layout) (c : Site) (r : Ram) (ls : Locals)
    (st : BIR.Generic.State) (w : World) (o : Origin) : Cmd → Config → Prop where
  | next {body mem locals v} :
      Flow c r ls [] body {r with mem} locals [] →
      Patch r.mem mem r.sp (g.plan l).size →
      Live g.space (g.plan l) l c {r with mem} locals v →
      Performs g l c r ls st w o (.next body)
        (.run ⟨st.id,⟨st.frame.block,st.frame.pc+1,v⟩,st.saved⟩,w)
  | jump {body locals b} :
      Flow c r ls [] body r locals [] →
      Live g.space (g.plan l) l c r locals st.frame.get →
      c.get locals ((g.plan l).physical l).pc = some (raw b) →
      (g.p.blocks l).contains b →
      Performs g l c r ls st w o (.jump body) ((Change.jump b).next g.p st w o)
  | call {body i dst ns callee} :
      Flow c r ls [] body r ls (ns.map raw).reverse →
      (∀ n ∈ ns, n < 2^64) → callee ∈ g.p.functions → number g.p.functions callee.id = some i →
      ns.length = callee.arity → fitsCall g (g.plan l) callee →
      Scalar (g.plan l) l (.reg dst) →
      Performs g l c r ls st w o (.call body i ((g.plan l).addr l (.reg dst)) ns.length)
        ((Change.call dst callee.id ns).next g.p st w o)
  | ret {body n} :
      Flow c r ls [] body {r with sp := r.sp+(g.plan l).size} ls [raw n] → n < 2^64 →
      Performs g l c r ls st w o (.ret body) ((Change.ret n).next g.p st w o)
  | fail : Performs g l c r ls st w o (.fail k) ((Change.trap k).next g.p st w o)
  | pass : Flow c r ls [] test r ls [flag 0] → Performs g l c r ls st w o q j →
      Performs g l c r ls st w o (.check test k q) j
  | stop : Flow c r ls [] test r ls [flag 1] →
      Performs g l c r ls st w o (.check test k q) ((Change.trap k).next g.p st w o)

structure Row (g : Image) (l : Layout) (c : Site) (r : Ram) (ls : Locals)
    (st : BIR.Generic.State) (w : World) (row : Instruction) : Prop where
  hit : BIR.Generic.fetch g.p.code (BIR.Generic.point st) = some row
  ok : Defined g.p st w row
  dest : links g.p l row.action
  window : Window g.space (g.plan l) r
  live : Live g.space (g.plan l) l c r ls st.frame.get
  arity : l.arity ≤ l.slots
  locals : ∀ i, i ≤ ((g.plan l).physical l).pc → c.ty i = some .i64

def Effect (g : Image) (l : Layout) (c : Site) (r : Ram) (ls : Locals)
    (st : BIR.Generic.State) (w : World) (row : Instruction) (cmd : Cmd) :=
  ∃ j, edge g.p.code (.run st,w) j ∧ Performs g l c r ls st w row.origin cmd j

variable {g : Image} {l : Layout} {c : Site} {ls ls' : Locals} {r : Ram}
  {st : BIR.Generic.State} {w : World} {row : Instruction} {x : Loc} {body : Seq}
  {z : Nat} {u : Memory} {a : Datum} {kill : Option Loc}

theorem Row.ty (h : Row g l c r ls st w row) (mem : l.has x) :
    c.ty ((g.plan l).addr l x) = some .i64 := h.locals _ (Nat.le_of_lt (addr_lt _ mem))

theorem Row.word (h : Row g l c r ls st w row)
    (dst : Scalar (g.plan l) l x) (lt : z < 2^64) (flow : Flow c r ls [] body r ls [raw z]) :
    Performs g l c r ls st w row.origin (.next (body ++ [(.localSet ((g.plan l).addr l x),[.i64])]))
      (.run (st.write x (.word z) kill),w) := by
  have ty := h.ty (Bool.and_eq_true_iff.mp dst).1
  exact .next (flow.seq (.set ty)) (.refl ..) (h.live.assign dst ty lt kill)

theorem Row.object (h : Row g l c r ls st w row) (dst : l.has x)
    (flow : Flow c r ls [] body {r with mem := u} ls [])
    (patch : Patch r.mem u (r.sp+(g.plan l).offset l x) ((g.plan l).kind l x).bytes)
    (data : Holds g.space (g.plan l) l c {r with mem := u} ls x ((g.plan l).kind l x) a) :
    Performs g l c r ls st w row.origin (.next body) (.run (st.write x a kill),w) := by
  refine .next flow (patch.extend (Nat.le_add_right ..) ?_) (h.live.object h.window dst patch data kill)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (fits ..) _

theorem Row.done {t : BIR.Generic.State} {cmd : Cmd} (h : Row g l c r ls st w row)
    (run : execute g.p.code w.mode st w.memory row = .tick (.run t) w.memory)
    (flow : Performs g l c r ls st w row.origin cmd (.run t,w)) :
    Effect g l c r ls st w row cmd :=
  ⟨_,(BIR.Generic.tick_iff h.hit w run).mpr rfl,flow⟩

theorem Row.scalar {cmd : Cmd} {δ : Change}
    (h : Row g l c r ls st w row)
    (flow : Performs g l c r ls st w row.origin cmd (δ.next g.p st w row.origin))
    (run : let j := δ.next g.p st w row.origin
           execute g.p.code w.mode st w.memory row = .tick j.1 j.2.memory) :
    Effect g l c r ls st w row cmd := by
  refine ⟨_,(BIR.Generic.tick_iff h.hit w run).mpr ?_,flow⟩
  cases δ <;> first | rfl | (simp only [Change.next]; split <;> rfl)

theorem Row.statement {stmt : Statement} {δ : Change} {cmd : Cmd}
    (h : Row g l c r ls st w row) (low : wordCmd g (g.plan l) l stmt = some cmd)
    (eval : Computes g.p l st.frame.get stmt δ) :
    Performs g l c r ls st w row.origin cmd (δ.next g.p st w row.origin) := by
  induction eval generalizing cmd with
  | write val small =>
    obtain ⟨dst,eq⟩ := guarded low
    cases eq
    exact h.word dst small (.expr h.live.reads _ val)
  | forget =>
    cases low
    refine .next .nil (.refl ..) ?_
    intro x n src
    simp only at src
    split at src <;> first | contradiction | exact h.live _ _ src
  | @jump b e val mem =>
    cases low
    have ty := h.locals _ (Nat.le_refl _)
    exact .jump ((Flow.expr h.live.reads e val).seq (.set ty))
      (h.live.pc h.arity b) (read_after ty) mem
  | @call xs ns f i dst reads member num len =>
    obtain ⟨ok,eq⟩ := guarded low
    cases eq
    obtain ⟨scalar,all⟩ := Bool.and_eq_true_iff.mp ok
    have fit := List.all_eq_true.mp all f member
    rw [num] at fit
    have valid : fitsCall g (g.plan l) f := by simpa using fit
    obtain ⟨flow,size,small⟩ := Flow.args (r := r) (xs := []) h.live reads
    rw [List.append_nil] at flow
    rw [← size]
    exact .call flow small member num len valid scalar
  | ret read =>
    obtain ⟨_,eq⟩ := guarded low
    cases eq
    obtain ⟨small,ty,get⟩ := h.live.word read
    exact .ret ((Flow.release (widen32 (Nat.le_trans h.window.high (mem_cap _)))).seq
      (.get ty get)) small
  | trap => cases low; exact .fail
  | pass test _ ih =>
    obtain ⟨inner,val,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    exact .pass (.test h.live.reads _ test) (ih val)
  | fail test =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    exact .stop (.test h.live.reads _ test)

end Oath.Wasm.Structural.Linear
