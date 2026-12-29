import Oath.Wasm.Linear.Emit
import Oath.Wasm.Linear.Rows

/- The suspended chain is indexed by the first byte above the current
   frame. Each saved environment retains its actual continuation, callee
   result destination, object bytes, and available stack budget. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Saved)
open Oath.BIR.Generic (Datum Values)
set_option backward.match.sparseCases false

structure Linked (g : Image) (m : Module) (l : Layout) (f : Definition) (h : Point) : Prop where
  located : header g l m f = some h
  valid : (m.definition f.index == some f) = true
  layout : ((g.plan l).physical l).matchesFn (top m f).site
  arity : l.arity ≤ l.slots
  charged : (g.plan l).size ≤ (g.plan l).budget
  enough : g.space.floor+(g.plan l).budget ≤ g.space.top
  locals : ∀ i, i ≤ ((g.plan l).physical l).pc → (top m f).site.ty i = some .i64
  initial : (g.p.blocks l).contains 0
  blocks : (g.p.blocks l).all (blockOK g l h)

structure Active (g : Image) (m : Module) (l : Layout) (h : Point) (c : Site) : Prop where
  same : c.m = m
  link : Linked g m l c.fn h

structure Room (s : Space) (d : Plan) (r : Ram) : Prop extends Window s d r where
  budget : s.floor+d.budget ≤ r.sp+d.size

variable {g : Image} {l : Layout} {d : Plan} {m : Module} {f : Definition} {h : Point}
  {c : Site} {ls : Locals} {r : Ram} {fs : List Frame} {saved : List (Saved Datum)}
  {v : Values} {i b : Nat} {s : Space}

theorem linked (ok : staticOK g m) (mem : l ∈ g.p.functions) (index : number g.p.functions l.id = some i) :
    ∃ f h, m.definition i = some f ∧ Linked g m l f h := by
  obtain ⟨_,all⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨j,num,a⟩ := any_some (List.all_eq_true.mp all _ mem)
  cases Option.some.inj (num.symm.trans index)
  obtain ⟨f,defn,b⟩ := any_some a
  obtain ⟨hd,head,rest⟩ := any_some b
  simp only [Bool.and_eq_true_iff] at rest
  obtain ⟨⟨⟨⟨⟨frame,valid⟩,matchFn⟩,locals⟩,initial⟩,blocks⟩ := rest
  obtain ⟨arity,budget,space⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp frame).1
  exact ⟨f,hd,defn,head,valid,matchFn,arity,budget,space,
    fun _ le => of_decide_eq_true (List.all_eq_true.mp locals _
      (List.mem_range.mpr (Nat.lt_succ_of_le le))),initial,blocks⟩

theorem Linked.sig (a : Linked g m l f h) : f.sig = signatureOf ((g.plan l).physical l).arity := by
  have ok := a.layout
  simp only [Layout.matchesFn,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  exact ok.1.1.1

theorem Linked.entry (a : Linked g m l f h) :
    let c := (top m f).site
    ∃ tail, f.body.ops = setup g.space (g.plan l) l ++ .loop .empty::tail ∧
      c.ready f.body.ops [] ∧
      prefixOK c (ops (spChange 0x7d (g.plan l).size) ++ .loop .empty::tail)
        (tests g.space (g.plan l) l) ∧
      ready c (.loop .empty::tail) (spChange 0x7d (g.plan l).size) ∧
      c.ready (.loop .empty::tail) [] ∧ (Point.mk c tail).inside true true = some h := by
  have ok : header g l m f = some h := a.located
  delta header at ok
  dsimp only at ok
  cases eq : f.body.ops.drop (setup g.space (g.plan l) l).length <;> rw [eq] at ok <;> try contradiction
  next op tail =>
    cases op <;> try contradiction
    next ty =>
      cases ty <;> try contradiction
      obtain ⟨code,rest⟩ := guarded ok
      obtain ⟨test,loc⟩ := guarded rest
      simp only [Bool.and_eq_true_iff] at test
      exact ⟨tail,code,test.1.1.1,test.1.1.2,test.1.2,test.2,loc⟩

theorem Active.head (a : Active g m l h c) : h.site.fn = c.fn ∧ h.site.m = m := by
  obtain ⟨_,_,_,_,_,_,inside⟩ := a.link.entry
  obtain ⟨_,_,rfl,_⟩ := inside_step inside
  exact ⟨rfl,rfl⟩

theorem Window.patch {u : Memory} {n a : Nat} (win : Window s d r)
    (p : Patch r.mem u a n) : Window s d {r with mem := u} :=
  ⟨win.valid,p.pages.trans win.pages,win.low,by
    change r.sp+d.size ≤ u.size; unfold Memory.size; rw [p.pages]; exact win.high⟩

theorem Room.patch {u : Memory} {n a : Nat} (win : Room s d r)
    (p : Patch r.mem u a n) : Room s d {r with mem := u} :=
  ⟨win.toWindow.patch p,win.budget⟩

theorem Room.callee {child : Layout} (win : Room g.space d r) (ok : fitsCall g d child) :
    g.space.floor+(g.plan child).budget ≤ r.sp := by
  have fit := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have le := Nat.le_trans (Nat.add_le_add_left fit g.space.floor) win.budget
  rw [Nat.add_comm d.size,← Nat.add_assoc] at le
  exact Nat.le_of_add_le_add_right le

inductive Suspended (g : Image) (m : Module) : Ram → List (Saved Datum) → List Frame → Prop where
  | nil {r : Ram} : r.sp = g.space.top → Suspended g m r [] []
  | push {r l h c ls fs frame saved dst rest fuel} :
      Active g m l h c → Context c r ls fs → Room g.space (g.plan l) r →
      Live g.space (g.plan l) l c r ls frame.get →
      Scalar (g.plan l) l (.reg dst) → c.ready rest [] →
      c.ready (.localSet ((g.plan l).addr l (.reg dst))::rest) [.i64] →
      walk g l h c frame.block fuel (frame.pc+1) rest →
      Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs →
      Suspended g m r (⟨l.id,frame,dst⟩::saved)
        (c.frame ls (.localSet ((g.plan l).addr l (.reg dst))::rest) []::fs)

theorem Suspended.preserve {u : Memory} {a n : Nat} (stack : Suspended g m r saved fs)
    (p : Patch r.mem u a n) (low : g.space.floor ≤ a) (high : a+n ≤ r.sp) :
    Suspended g m {r with mem := u} saved fs := by
  induction stack with
  | nil eq => exact .nil eq
  | push active env win live dst after before cont _ ih =>
    exact .push active (env.memory p.pages p.limit) (win.patch p) (live.suspended low p high)
      dst after before cont (ih p (Nat.le_trans high (Nat.le_add_right ..)))

theorem Suspended.typed (stack : Suspended g m r saved fs) :
    Frame.callers m result result fs = true := by
  cases stack with
  | nil => rfl
  | @push r l h c ls fs frame saved dst rest fuel a env _ _ _ _ ready =>
    rw [← a.same]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨env.fn,env.bindings⟩,env.params⟩,ready⟩,env.callers⟩

inductive Running (g : Image) (m : Module) : State → BIR.Generic.State → Prop where
  | atRow {l h c r ls fs frame saved rest fuel t} :
      Active g m l h c → Context c r ls fs → Room g.space (g.plan l) r →
      Live g.space (g.plan l) l c r ls frame.get →
      Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs →
      walk g l h c frame.block fuel frame.pc rest →
      t.store.memory = some r.mem →
      Leads t (r.run c ls fs rest []) → Running g m t ⟨l.id,frame,saved⟩

theorem to_block {t : State} (a : Active g m l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls v)
    (stack : Suspended g m {r with sp := r.sp+(g.plan l).size} saved fs)
    (mem : (g.p.blocks l).contains b)
    (pc : c.get ls ((g.plan l).physical l).pc = some (raw b))
    (memory : t.store.memory = some r.mem) (go : Leads t (r.atPoint h ls fs)) :
    Running g m t ⟨l.id,⟨b,0,v⟩,saved⟩ := by
  obtain ⟨fn,modEq⟩ := a.head
  have slot := (Site.get_move fn ls _).trans pc
  obtain ⟨q,way,ok⟩ := any_some (List.all_eq_true.mp a.link.blocks b (List.mem_of_elem_eq_true mem))
  obtain ⟨path,f,m'⟩ := route way (env.move fn (modEq.trans a.same.symm)) slot
  have same := f.trans fn
  have mod := m'.trans modEq
  exact .atRow (h := h) (c := q.site) ⟨mod,same.symm ▸ a.link⟩
    (env.move same (mod.trans a.same.symm)) win (live.move same) stack ok memory (go.thenDo path)

end Oath.Wasm.Structural.Linear
