import Oath.Wasm.LLVM.Fallback.Machine

/- The ranking measure is the number of unvisited slice elements.
   Neither source nor target execution uses the trace construction
   bound. A different legal NaN may be returned at each lane. -/
namespace Oath.Wasm.Structural.Complete.Fold
open BIR.Generic (Code World point sliceWord Wide)
open Ground (Path Eventually must)
open Linear (Ram Context Flow Has Cells)
set_option backward.match.sparseCases false

def Result (p : Code) (init : BIR.Generic.Config) (mem : Memory) (t : State) :=
  Float.Matches p init t ∧ t.store.memory = some mem

structure Args (r : Ram) (base : Nat) (xs : List Nat) (gain : Nat) : Prop where
  ptr : base < 2^64
  cap : xs.length < 2^64
  extent : base+4*xs.length < 2^32
  cells : Cells r.mem base .full xs.length (sliceWord xs)
  arg : gain < 2^32

variable {p : Code} {id : Nat} {g : Plan} {c l d : Site} {ls : Locals} {r : Ram}
  {i b gain n : Nat} {xs : List Nat} {s u v origin : Src} {w : World}

theorem exit (src : Source p id g) (ok : g.exitOK c) (env : Context c r ls [])
    (atExit : point s = go g.init.pos g.head.exit) (saved : s.saved = [])
    (values : Float.Live g.a.base (Region.isolated c) ls s.frame.get)
    (past : Visits p w origin s) :
    Eventually (must Step) (Result p (.run origin,w) r.mem) (r.run c ls [] g.finish []) := by
  simp only [Plan.exitOK,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,work⟩,readOK⟩,retOK⟩,sig⟩ := ok
  obtain ⟨layout,ty⟩ := Bool.and_eq_true_iff.mp work
  refine simulate (s := s) (atExit.symm ▸ src.last) layout ty env values w ?_
  intro z l run _ stack pc ctx _ live
  obtain ⟨row,hit,act⟩ := Option.map_eq_some_iff.mp src.ret
  obtain ⟨a,get,rep⟩ := live.scalar src.out
  rw [← pc] at hit
  obtain ⟨_,j,suffix,stop⟩ := (Float.returning hit act get rep.1.1 (stack.trans saved) w).2 a |>.mpr rfl
  obtain ⟨_,path⟩ := past.join run
  have val : Heap.Known c l g.last.map.top g.output a := rep.1
  obtain ⟨_,_,lead⟩ := (val.read (xs := [])).run ctx readOK retOK
  let t := State.mk (r.install c.m) result (.returned [raw a])
  have typed : t.typed := Bool.and_eq_true_iff.mpr ⟨ctx.healthy,rfl⟩
  have tick : dispatch (r.run c l [] Float.exitOps [raw a]) = some (.tick t) := by
    change Cursor.leave ⟨r.install c.m,result,c.frame l [.finish] [raw a],[]⟩ true = _
    simp only [Cursor.leave,Site.frame,sig]; rfl
  exact (fixed (lead (.last (issuing (ctx.typed (xs := [raw a]) retOK) typed rfl tick)))).all _
    (fun _ _ => .done _ ⟨⟨a,⟨_,j,Ground.join path suffix,stop⟩,rep.1.1,rfl⟩,rfl⟩)

theorem step (src : Source p id g) (valid : g.valid p) (check : g.tests c l d)
    (ok : g.stepOK c l d) (env : Context l r ls []) (args : Args r b xs gain)
    (inv : Invariant g.a s l ls b xs gain i) (lt : i < xs.length)
    (saved : s.saved = []) (past : Visits p w origin s)
    (atBody : point s = go g.init.pos g.head.body)
    (lead : Leads t (r.run d ls [] g.take []))
    (cont : ∀ z ls', Context l r ls' [] → Invariant g.a z l ls' b xs gain (i+1) →
      z.saved = [] → Visits p w origin z → point z = g.init.pos →
      Eventually (must Step) (Result p (.run origin,w) r.mem) (r.run l ls' [] g.header [])) :
    Eventually (must Step) (Result p (.run origin,w) r.mem) t := by
  have layout := ok
  have ctl := check
  simp only [Plan.valid,Plan.tests,Plan.stepOK,Bool.and_eq_true_iff,decide_eq_true_eq] at valid layout ctl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,read⟩,inc⟩,_,idx,one⟩,_⟩,_⟩,_⟩,spare⟩ := valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fd,md,_⟩,_⟩,_⟩,ty⟩,work⟩,slots⟩,_⟩,_⟩ := layout
  obtain ⟨⟨⟨⟨⟨⟨fl,ml,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ctl
  have fn := fd.trans fl.symm
  have inv' := relocate inv fn
  have cap := Nat.lt_trans lt args.cap
  have fits := Nat.lt_of_le_of_lt lt args.cap
  have addr := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_of_lt lt)) b)
    args.extent
  obtain ⟨data,small⟩ := args.cells i lt
  obtain ⟨u,first,stk,stable,pos,get⟩ := load read atBody inv.fixed.view inv.index args.cap lt small w
  obtain ⟨ctx,path⟩ := fetch ok (env.move fn (md.trans ml.symm)) lead inv'.ptr inv'.ix addr data
  have values := loaded_live (h := g.head) (c := Region.isolated d)
    (inv'.live stable rfl args.arg cap) get small ty
  obtain ⟨layout,types⟩ := Bool.and_eq_true_iff.mp work
  refine path.all _ (fun _ _ => simulate (s := u) (pos.symm ▸ src.body) layout types ctx values w ?_)
  intro z ls' run keep stack pc env' kept live
  have held {j a} (le : j < 8) (small : a < 2^64) (h : Has d ls j a) : Has d ls' j a := by
    have ne : j ≠ 8 → Has (Region.isolated d) (put ls 8 (raw (sliceWord xs i))) j a :=
      fun neq => ⟨h.1,(read_other neq).trans h.2⟩
    exact keep_inputs kept small (Nat.lt_succ_of_lt le) (ne (Nat.ne_of_lt le))
  have hi := held (by decide) cap inv'.ix
  obtain ⟨a,readA,ha⟩ := live.scalar idx
  have same := Option.some.inj (ha.1.2.2.2.symm.trans hi.2)
  have eq : a = i := (Linear.raw_bits ha.1.1).symm.trans
    ((congrArg Value.bits same).trans (Linear.raw_bits cap))
  subst a
  obtain ⟨oneVal,readB,hb⟩ := live.scalar one
  have eq : oneVal = 1 := hb.1.2
  subst oneVal
  obtain ⟨endS,tail,endStack,still,back,endIx⟩ := increment inc pc readA readB fits w
  obtain ⟨vs,readVec,lanes⟩ := live.vector src.carry
  obtain ⟨vec,len,_⟩ := BIR.Generic.Simd.read_iff.mp readVec
  obtain ⟨later,fixed⟩ := iterate check ok env' hi fits lanes spare len
  have base := ((inv.fixed.keep stable (by decide)).keep keep (by decide)).keep still (by decide)
  have updated := restore base endIx (held (by decide) args.ptr inv'.ptr)
    (held (by decide) args.cap inv'.size)
    (held (by decide) (Linear.widen32 (Nat.le_of_lt args.arg)) inv'.arg)
    ((still 4 (by decide)).trans vec) len (Float.data_small lanes) slots
  exact fixed.all _ (fun _ _ => cont endS _ later (relocate updated fn.symm)
    (endStack.trans (stack.trans (stk.trans saved))) (((past.join first).join run).join tail) back)

theorem loop (src : Source p id g) (valid : g.valid p) (check : g.tests c l d)
    (ok : g.stepOK c l d) (exitOK : g.exitOK c) (env : Context l r ls [])
    (args : Args r b xs gain) (inv : Invariant g.a s l ls b xs gain i)
    (saved : s.saved = []) (past : Visits p w origin s) (head : point s = g.init.pos)
    (le : i ≤ xs.length) (rank : xs.length-i < n) :
    Eventually (must Step) (Result p (.run origin,w) r.mem) (r.run l ls [] g.header []) := by
  induction n generalizing s ls i with
  | zero => contradiction
  | succ n ih =>
    have small := Nat.lt_of_le_of_lt le args.cap
    have headOK := valid
    simp only [Plan.valid,Bool.and_eq_true_iff] at headOK
    obtain ⟨u,path,stack,keep,pc⟩ := compare headOK.1.1.1.1.1.1.1 head inv.fixed.view
      inv.index args.cap small w
    obtain ⟨yes,no⟩ := condition check exitOK env inv.ix inv.size small args.cap
    by_cases lt : i < xs.length
    · rw [ite_eq_left lt] at pc
      obtain ⟨as,get,data⟩ := inv.lanes
      have now : Invariant g.a u l ls b xs gain i := ⟨inv.fixed.keep keep (by decide),
        (keep 5 (by decide)).trans inv.index,inv.ptr,inv.size,inv.arg,inv.ix,
        as,(keep 4 (by decide)).trans get,data⟩
      have decrease : xs.length-(i+1) < xs.length-i := by
        rw [← Nat.sub_sub]; exact Nat.sub_lt (Nat.sub_pos_of_lt lt) (by decide)
      exact step src valid check ok env args now lt (stack.trans saved) (past.join path) pc (yes lt)
        (fun _ _ ctx live root reach pos =>
          ih ctx live root reach pos lt (Nat.lt_of_lt_of_le decrease (Nat.le_of_lt_succ rank)))
    · rw [ite_eq_right lt] at pc
      simp only [Plan.tests,Bool.and_eq_true_iff,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨⟨⟨fl,ml,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := check
      exact (no lt).all _ (fun _ _ => exit src exitOK (env.move fl.symm ml.symm)
        pc (stack.trans saved) (inv.live keep fl.symm args.arg small) (past.join path))

theorem execute (src : Source p id g) (valid : g.valid p) (ready : g.ready c)
    (env : Context c r ls []) (args : Args r b xs gain)
    (base : Has c ls 0 b) (size : Has c ls 1 xs.length) (arg : Has c ls 2 gain)
    (pos : point s = ⟨id,0,0⟩) (saved : s.saved = []) (view : ViewAt s xs)
    (gainSlot : s.frame.get (.slot 1) = some (.word gain)) (w : World) :
    Eventually (must Step) (Result p (.run s,w) r.mem) (r.run c ls [] g.code []) := by
  obtain ⟨⟨entry,exitOK⟩,links⟩ := (Bool.and_eq_true_iff.mp ready).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨l,_,links⟩ := any_some links
  obtain ⟨d,_,ok⟩ := any_some links
  obtain ⟨check,stepOK⟩ := Bool.and_eq_true_iff.mp ok
  have ctl := check
  have pre := valid
  simp only [Plan.tests,Plan.entryOK,Plan.valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ctl entry pre
  obtain ⟨⟨⟨⟨⟨⟨fl,ml,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ctl
  obtain ⟨⟨⟨block,slots⟩,code⟩,next⟩ := entry
  obtain ⟨⟨⟨⟨⟨_,zero,_⟩,x⟩,y⟩,safe⟩,_⟩ := pre
  obtain ⟨layout,types⟩ := Bool.and_eq_true_iff.mp block
  have live : Float.Live gainMap (Region.isolated c) ls s.frame.get :=
    gain_live (by decide : 2 < 3) gainSlot args.arg arg
  refine simulate (s := s) (pos.symm ▸ src.init) layout types env live w ?_
  intro u l' past keep stack pc ctx kept values
  obtain ⟨a,xRead,xData⟩ := values.vector src.x
  obtain ⟨v,yRead,yData⟩ := values.vector src.y
  obtain ⟨as,zRead,zData⟩ := values.vector src.seed
  obtain ⟨get,len,_⟩ := BIR.Generic.Simd.read_iff.mp zRead
  obtain ⟨z,ix,hz⟩ := values.scalar zero
  have eq : z = 0 := hz.1.2
  subst z
  have fixed : Fixed g.a u xs gain :=
    ⟨(keep 0 (by decide)).trans view,(keep 1 (by decide)).trans gainSlot,
     ⟨a,(BIR.Generic.Simd.read_iff.mp xRead).1,constant xData x⟩,
     ⟨v,(BIR.Generic.Simd.read_iff.mp yRead).1,constant yData y⟩⟩
  have slot : c.ty 3 = some .i64 := of_decide_eq_true (Bool.and_eq_true_iff.mp slots).1
  have init : Flow c r l' [] start r (put l' 3 (raw 0)) [] :=
    (Flow.lit (by decide : 0 < 2^64)).seq (.set slot)
  obtain ⟨later,_,lead⟩ := (shuffle slots zData safe len _ init).run ctx code next
  have bound := restore (c := c) (ls := l') fixed ix
    (keep_inputs kept args.ptr (by decide : 0 < 3) base)
    (keep_inputs kept args.cap (by decide : 1 < 3) size)
    (keep_inputs kept (Linear.widen32 (Nat.le_of_lt args.arg)) (by decide : 2 < 3) arg)
    get len (Float.data_small zData) slots
  have up := loop src valid check stepOK exitOK (later.move fl ml) args (relocate bound fl)
    (stack.trans saved) past pc (Nat.zero_le _) (Nat.lt_succ_self _)
  exact (jump check later lead next).all _ (fun _ _ => up)

end Oath.Wasm.Structural.Complete.Fold
