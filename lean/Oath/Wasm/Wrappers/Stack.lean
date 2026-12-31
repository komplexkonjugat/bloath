import Oath.Wasm.Wrappers.Link

/- The specialized entry is indexed by the saved *BIR* caller. At a
   return the suspended continuation retains its own, possibly different,
   blame site. The bottom frame remembers which export was invoked. -/
namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR (Saved)
open BIR.Generic (Datum Values)
set_option backward.match.sparseCases false

abbrev SavedFrames := List (Saved Datum)
def owner (g : Image) : SavedFrames → Caller
  | [] => none
  | s::_ => some (s.id,(BIR.Generic.fetch g.p.code ⟨s.id,s.frame.block,s.frame.pc⟩).bind
      BIR.Generic.Instruction.origin)

structure Mounted (g : Image) (b : Table) (m : Module) (saved : SavedFrames)
    (l : Layout) (h : Point) (c : Site) : Prop where
  same : c.m = m
  head : h.site.fn = c.fn ∧ h.site.m = m
  sig : c.fn.sig = signatureOf ((g.plan l).physical l).arity
  arity : l.arity ≤ l.slots
  locals : ∀ i, i ≤ ((g.plan l).physical l).pc → c.ty i = some .i64
  blocks : (g.p.blocks l).all (armOK g b (owner g saved) l h)

variable {g : Image} {b : Table} {root : Nat} {m : Module} {l : Layout} {h : Point}
  {ep : Option EntrySpec} {a : Caller} {f : Definition} {c : Site} {ls : Locals} {r : Ram}
  {fs : List Frame} {saved : SavedFrames} {before : Memory} {ns : List Nat} {v : Values}
  {t : State} {block id : Nat}

theorem Checked.sig (link : Checked g b m a ep l f h) :
    f.sig = signatureOf ((g.plan l).physical l).arity :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link.shape).1).1).1

theorem Mounted.move {d : Site} (x : Mounted g b m saved l h c)
    (fn : d.fn = c.fn) (modEq : d.m = m) : Mounted g b m saved l h d :=
  ⟨modEq,⟨x.head.1.trans fn.symm,x.head.2⟩,fn.symm ▸ x.sig,x.arity,
    fun i hi => by rw [Site.ty,fn]; exact x.locals i hi,x.blocks⟩

inductive Chain (g : Image) (b : Table) (m : Module) (root : Nat) :
    Nat → Ram → SavedFrames → List Frame → Prop where
  | nil {id : Nat} {r : Ram} : id = root → r.sp = g.space.top → Chain g b m root id r [] []
  | push {r l h c ls fs frame saved dst rest fuel child : _} :
      Mounted g b m saved l h c → Context c r ls fs → Room g.space (g.plan l) r →
      Live g.space (g.plan l) l c r ls frame.get →
      Scalar (g.plan l) l (.reg dst) → c.ready rest [] →
      c.ready (.localSet ((g.plan l).addr l (.reg dst))::rest) [.i64] →
      scan g b (owner g saved) l h c frame.block fuel (frame.pc+1) rest →
      Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs →
      Chain g b m root child r (⟨l.id,frame,dst⟩::saved)
        (c.frame ls (.localSet ((g.plan l).addr l (.reg dst))::rest) []::fs)

theorem Chain.preserve {u : Memory} {addr n : Nat} (stack : Chain g b m root id r saved fs)
    (p : Patch r.mem u addr n) (low : g.space.floor ≤ addr) (high : addr+n ≤ r.sp) :
    Chain g b m root id {r with mem := u} saved fs := by
  induction stack with
  | nil eq sp => exact .nil eq sp
  | push active env win live dst after check cont _ ih =>
    exact .push active (env.memory p.pages p.limit) (win.patch p) (live.suspended low p high)
      dst after check cont (ih p (Nat.le_trans high (Nat.le_add_right ..)))

theorem Chain.typed (stack : Chain g b m root id r saved fs) : Frame.callers m result result fs := by
  cases stack with
  | nil => rfl
  | push a env _ _ _ _ check =>
    rw [← a.same]; exact suspend env check

theorem Chain.entry (stack : Chain g b m root id r saved fs) (empty : saved = []) : id = root := by
  cases stack with
  | nil eq => exact eq
  | push => contradiction

inductive Running (g : Image) (b : Table) (m : Module) (root : Nat) (before : Memory) :
    State → BIR.Generic.State → Prop where
  | row {l h c r ls fs frame saved rest fuel t : _} :
      Mounted g b m saved l h c → Context c r ls fs → Room g.space (g.plan l) r →
      Live g.space (g.plan l) l c r ls frame.get →
      Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs →
      scan g b (owner g saved) l h c frame.block fuel frame.pc rest →
      Untouched g.space before r.mem → Leads t (r.run c ls fs rest []) →
      Running g b m root before t ⟨l.id,frame,saved⟩

theorem routeTo (a : Mounted g b m saved l h c) (env : Context c r ls fs)
    (win : Room g.space (g.plan l) r) (live : Live g.space (g.plan l) l c r ls v)
    (stack : Chain g b m root l.id {r with sp := r.sp+(g.plan l).size} saved fs)
    (mem : (g.p.blocks l).contains block)
    (pc : c.get ls ((g.plan l).physical l).pc = some (raw block))
    (keep : Untouched g.space before r.mem) (go : Leads t (r.atPoint h ls fs)) :
    Running g b m root before t ⟨l.id,⟨block,0,v⟩,saved⟩ := by
  obtain ⟨fn,modEq⟩ := a.head
  have slot := (Site.get_move fn ls _).trans pc
  obtain ⟨q,way,ok⟩ := any_some (List.all_eq_true.mp a.blocks block (List.mem_of_elem_eq_true mem))
  obtain ⟨path,f,m'⟩ := Linear.route way (env.move fn (modEq.trans a.same.symm)) slot
  have same := f.trans fn
  have mod := m'.trans modEq
  exact .row (c := q.site) (a.move same mod) (env.move same (mod.trans a.same.symm)) win
    (live.move same) stack ok keep (go.thenDo path)

def startFrame (m : Module) (f : Definition) (ns : List Nat) (r : Ram) (fs : List Frame) :=
  State.mk (r.install m) result (.run (newFrame f ns) fs)

theorem prepare (link : Checked g b m a ep l f h) (stack : Chain g b m root l.id r saved fs)
    (healthy : (r.install m).typesOK) (global : m.allGlobals = [⟨.i64,true⟩])
    (args : Arity (g.plan l) l ns) :
    let c := (top m f).site
    Context c r (params ns) fs ∧ (startFrame m f ns r fs).typed ∧
      Readable ((g.plan l).physical l) (input ns) c (params ns) := by
  obtain ⟨reads,_,bindings,inputs⟩ := installed link.shape args.1 args.2
  have calls : Frame.callers m result f.sig.effect.push fs = true := by
    rw [link.sig]; exact stack.typed
  have env : Context (top m f).site r (params ns) fs := ⟨healthy,global,link.valid,bindings,inputs,calls⟩
  exact ⟨env,env.typed (xs := []) link.first,reads⟩

theorem activate (link : Checked g b m (owner g saved) ep l f h)
    (stack : Chain g b m root l.id r saved fs)
    (valid : g.space.valid) (pages : r.mem.pages = g.space.pages) (high : r.sp ≤ r.mem.size)
    (charge : g.space.floor+(g.plan l).budget ≤ r.sp) (keep : Untouched g.space before r.mem)
    (env : Context (top m f).site r (params ns) fs)
    (args : Arguments g.space (g.plan l) l r.mem ns v)
    (enter : Leads t (r.run (top m f).site (params ns) fs (remaining g b ep l f) [])) :
    Running g b m root before t ⟨l.id,⟨0,0,v⟩,saved⟩ := by
  let c := (top m f).site
  let d := g.plan l
  let u := {r with sp := r.sp-d.size}
  obtain ⟨reads,pc,_⟩ := installed link.shape args.arity args.small
  have live := (Arguments.live (r := u) args link.arity reads).1
  have low := Nat.le_trans (Nat.add_le_add_left link.charged _) charge
  have le : d.size ≤ r.sp := Nat.le_trans (Nat.le_add_left ..) low
  have restore : u.sp+d.size = r.sp := Nat.sub_add_cancel le
  have win : Room g.space d u :=
    ⟨⟨valid,pages,Nat.le_sub_of_add_le low,Nat.le_trans (Nat.le_of_eq restore) high⟩,
      Nat.le_trans charge (Nat.le_of_eq restore.symm)⟩
  have cap := widen32 (Nat.le_trans high (mem_cap _))
  obtain ⟨tail,code,alloc,loop,inside⟩ := link.loop
  have same : h.site.fn = c.fn ∧ h.site.m = m := by
    obtain ⟨_,_,rfl,_⟩ := inside_step inside
    exact ⟨rfl,rfl⟩
  have active : Mounted g b m saved l h c := ⟨rfl,same,link.sig,link.arity,link.locals,link.blocks⟩
  obtain ⟨after,_,go⟩ := (Flow.allocate le cap).run env alloc loop
  rw [code] at enter
  refine routeTo active after win live ?_ link.initial pc keep
    (enter.thenDo (go.thenDo (Linear.loop_entry after loop inside)))
  change Chain g b m root l.id {u with sp := u.sp+d.size} saved fs
  rw [restore]; exact stack

end Oath.Wasm.Structural.Wrappers
