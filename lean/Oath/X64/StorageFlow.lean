import Oath.X64.StorageLive

/- Reuse the scalar instruction, activation and exit semantics. The
   source remains the unmodified linked dispatcher. The extra checks
   concern the live representation and protection of caller memory. -/
namespace Oath.X64.Structural.Storage
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

def protectedState (ctx : Context) (m : Machine) (xs : Frames) :=
  let e := ctx.image
  decide (m.core.regs.read GP.r10 = some (e.tls.block.base+e.tls.code)) &&
    xs.stack.all (isolated e ctx.args) && immutable m.core.mem ctx.args

-- Check the source before issuing even the first instruction of a
-- proved access. A gap cannot be discharged by coincident machine data.
def dispatched (p : Program) (i : Config) : Option Config := do
  let j ← sourceStep p i
  guard ((j.1 matches .run _) || (observe j).isSome)
  return j

theorem dispatch_ok (ok : dispatched p i = some j) :
    sourceStep p i = some j ∧ ((∃ s, j.1 = .run s) ∨ ∃ o, observe j = some o) := by
  obtain ⟨_,src,h⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at h
  split at h
  · next run => cases h; exact ⟨src,.inl ⟨_,run⟩⟩
  · simp only [Bool.false_or] at h
    split at h
    · next seen => cases h; exact ⟨src,.inr (Option.isSome_iff_exists.mp seen)⟩
    · contradiction

-- A failed precondition is observable only in the checked case. Use the
-- actual instruction origin and unwound memory of the linked dispatcher.
theorem guard_error {p : Program} {w : BIR.Generic.World} {ins : BIR.Generic.Instruction}
    (hit : BIR.Generic.fetch p.code (BIR.Generic.point s) = some ins)
    (eval : op.eval s w.memory = some (.error k)) :
    (ins.action = .guard op .proved → dispatched p (.run s,w) = none) ∧
    (ins.action = .guard op .checked → dispatched p (.run s,w) =
      some (.stop s (.trap k ins.origin),{w with memory := w.memory.unwind})) := by
  constructor
  · intro act
    have packet : BIR.Generic.dispatch p.code (.run s,w) =
        BIR.Generic.finish s w.memory (.proofGap ins.origin) := by
      simp only [BIR.Generic.dispatch,hit,BIR.Generic.execute,act,BIR.Generic.checked,
        BIR.Generic.checked.resolve,eval,↓reduceIte]
      rfl
    rw [dispatched,sourceStep,packet]; rfl
  · intro act
    have packet : BIR.Generic.dispatch p.code (.run s,w) =
        BIR.Generic.finish s w.memory (.trap k ins.origin) := by
      simp only [BIR.Generic.dispatch,hit,BIR.Generic.execute,act,BIR.Generic.checked,
        BIR.Generic.checked.resolve,eval,reduceCtorEq,↓reduceIte]
      rfl
    rw [dispatched,sourceStep,packet]; rfl

def sync (ctx : Context) (bound : Nat) (c : Cursor) : Option (Config × Nat) := do
  match ctx.image.site c.machine.core.pc with
  | none => guard (0 < c.left); return (c.source,c.left-1)
  | some k =>
    guard (cut ctx c k)
    return (← dispatched ctx.image.program c.source,bound)

def advance (ctx : Context) (bound : Nat) (c : Cursor) : Option Cursor := do
  guard (c.machine.core.pc ≠ ctx.image.stop)
  let (i,n) ← sync ctx bound c
  let m ← exactStep c.machine
  let xs ← frames ctx.image c.frames c.machine m
  guard (protectedState ctx m xs)
  return ⟨m,i,xs,n⟩

def Edge (ctx : Context) (bound : Nat) (c d : Cursor) := advance ctx bound c = some d

variable {ctx : Context} {c d : Cursor} {bound : Nat} {m out : Machine} {i j : Config}

theorem transition (ok : Edge ctx bound c d) :
    must ctx.image.Step c.machine (· = d.machine) ∧ exactStep c.machine = some d.machine ∧
    frames ctx.image c.frames c.machine d.machine = some d.frames ∧
    protectedState ctx d.machine d.frames = true ∧
    ((ctx.image.site c.machine.core.pc = none ∧ d.source = c.source ∧ d.left < c.left) ∨
      ∃ k, ctx.image.site c.machine.core.pc = some k ∧ cut ctx c k = true ∧
        dispatched ctx.image.program c.source = some d.source ∧ d.left = bound) := by
  simp only [Edge,advance,guard] at ok
  split at ok
  · next live =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨i,n⟩,align,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,move,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,stack,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next valid =>
      cases h
      obtain ⟨⟨_,edge⟩,all⟩ := instruction move
      refine ⟨⟨⟨_,live,edge⟩,fun y step => all y step.2⟩,move,stack,valid,?_⟩
      simp only [sync,guard] at align
      split at align
      · next no =>
        split at align
        · next pos => cases align; exact .inl ⟨no,rfl,Nat.sub_lt pos Nat.zero_lt_one⟩
        · contradiction
      · next k pc =>
        split at align
        · next matchAt =>
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp align
          obtain ⟨_,step,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .inr ⟨k,pc,matchAt,step,rfl⟩
        · contradiction
    · contradiction
  · contradiction

def Ready (ctx : Context) (bound : Nat) (c : Cursor) :=
  c.left ≤ bound ∧ ((∃ r, finish ctx.image c.frames c.machine c.source = some r) ∨
    ∃ d, Edge ctx bound c d)

def Safe (ctx : Context) (bound : Nat) (c : Cursor) :=
  ∀ n d, Path (Edge ctx bound) c n d → Ready ctx bound d

-- This route admits loop invariants without unrolling a finite run.
theorem invariant {inv : Cursor → Prop} (start : inv c)
    (enabled : ∀ x, inv x → Ready ctx bound x)
    (preserve : ∀ x y, inv x → Edge ctx bound x y → inv y) :
    Safe ctx bound c := by
  intro n d path
  apply enabled
  induction path with
  | nil => exact start
  | more _ step ih => exact preserve _ _ ih step

theorem Safe.after (h : Safe ctx bound c) (edge : Edge ctx bound c d) : Safe ctx bound d :=
  fun _ _ path => h _ _ (Ground.join (.more .nil edge) path)

private theorem enabled (h : Safe ctx bound c) (live : c.machine.core.pc ≠ ctx.image.stop) :
    ∃ d, Edge ctx bound c d := by
  rcases (h 0 _ .nil).2 with ⟨_,exit⟩|next
  · obtain ⟨eq,stop⟩ := finished exit
    exact False.elim (live (eq ▸ stop.pc))
  · exact next

-- The rank is computed solely from target execution up to the next
-- label. A counted fill or copy can span many instructions at one site.
private theorem stable (h : Safe ctx bound c) (le : c.left ≤ n) :
    ctx.image.distance (n+1) c.machine = ctx.image.distance n c.machine := by
  induction n generalizing c with
  | zero =>
    by_cases stop : c.machine.core.pc = ctx.image.stop ∨ (ctx.image.site c.machine.core.pc).isSome
    · simp only [Image.distance,ite_eq_left stop]
    obtain ⟨d,edge⟩ := enabled h (fun eq => stop (.inl eq))
    rcases (transition edge).2.2.2.2 with ⟨_,_,lt⟩ | ⟨k,pc,_⟩
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))
    · exact False.elim (stop (.inr (Option.isSome_iff_exists.mpr ⟨k,pc⟩)))
  | succ n ih =>
    by_cases stop : c.machine.core.pc = ctx.image.stop ∨ (ctx.image.site c.machine.core.pc).isSome
    · simp only [Image.distance,ite_eq_left stop]
    obtain ⟨d,edge⟩ := enabled h (fun eq => stop (.inl eq))
    obtain ⟨_,move,_,_,silent|⟨k,pc,_⟩⟩ := transition edge
    · have eq := ih (h.after edge) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le silent.2.2 le))
      rw [Image.distance,ite_eq_right stop,move]
      change ctx.image.distance (n+1) d.machine + 1 = _
      rw [eq]
      conv => rhs; rw [Image.distance,ite_eq_right stop,move]
    · exact False.elim (stop (.inr (Option.isSome_iff_exists.mpr ⟨k,pc⟩)))

theorem rank_drop (h : Safe ctx bound c) (edge : Edge ctx bound c d)
    (silent : ctx.image.site c.machine.core.pc = none) :
    ctx.image.distance bound d.machine < ctx.image.distance bound c.machine := by
  obtain ⟨⟨⟨_,live,_⟩,_⟩,move,_,_,change⟩ := transition edge
  rcases change with ⟨_,_,lt⟩|⟨_,hit,_⟩
  · have le := Nat.lt_of_lt_of_le lt (h 0 _ .nil).1
    cases bound with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ n =>
      have eq := stable (h.after edge) (Nat.le_of_lt_succ le)
      rw [eq,Image.distance,ite_eq_right (not_or.mpr
        ⟨live,by rw [silent]; exact Bool.false_ne_true⟩),move]
      exact Nat.lt_succ_self _
  · rw [silent] at hit; contradiction

def Related (ctx : Context) (bound : Nat) (m : Machine) (i : Config) :=
  ∃ c, Safe ctx bound c ∧ c.machine = m ∧ c.source = i

theorem control (h : Related ctx bound m i) (step : ctx.image.Step m out) :
    (∃ l ∈ ctx.image.code.lines, l.pc = m.core.pc ∧ m.core.mem.fetch m.core.pc = some l.inst) ∧
    immutable out.core.mem ctx.args = true ∧
    out.core.regs.read GP.r10 = some (ctx.image.tls.block.base+ctx.image.tls.code) ∧
    ((ctx.image.site m.core.pc = none ∧ Related ctx bound out i ∧
        ctx.image.distance bound out < ctx.image.distance bound m) ∨
      ∃ k c j, ctx.image.site m.core.pc = some k ∧ c.machine = m ∧ c.source = i ∧
        cut ctx c k = true ∧ dispatched ctx.image.program i = some j ∧ Related ctx bound out j) := by
  obtain ⟨c,safe,rfl,rfl⟩ := h
  obtain ⟨d,edge⟩ := enabled safe step.1
  obtain ⟨all,_,stack,good,change⟩ := transition edge
  cases all.2 out step
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp stack
  obtain ⟨fetch,l,mem,pc,rfl⟩ := current_line read
  obtain ⟨pair,views⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨⟨l,mem,pc,fetch⟩,views,of_decide_eq_true (Bool.and_eq_true_iff.mp pair).1,?_⟩
  rcases change with ⟨silent,same,_⟩|⟨k,pc,hit,src,_⟩
  · exact .inl ⟨silent,⟨d,safe.after edge,rfl,same⟩,rank_drop safe edge silent⟩
  · exact .inr ⟨k,c,d.source,pc,rfl,rfl,hit,src,d,safe.after edge,rfl,rfl⟩

def link (ctx : Context) (bound : Nat) : Ground.Link ctx.image.Step (Source ctx.image.program) where
  rel := Related ctx bound
  rank m _ := ctx.image.distance bound m
  next h step := by
    rcases (control h step).2.2.2 with ⟨_,same,lt⟩ | ⟨_,_,_,_,_,_,_,src,next⟩
    · exact ⟨0,_,.nil,same,fun _ => lt⟩
    · obtain ⟨⟨j,move⟩,all⟩ := tick (dispatch_ok src).1
      exact ⟨1,_,.more .nil move,(all j move).symm ▸ next,fun z => False.elim (Nat.succ_ne_zero _ z)⟩

theorem progress (rel : Related ctx bound m i)
    (path : Path ctx.image.Step m (ctx.image.distance bound m+1) out) :
    ∃ n j, Path (Source ctx.image.program) i (n+1) j ∧ Related ctx bound out j :=
  Ground.progress (link ctx bound) (s := i) rel path

theorem stopped (rel : Related ctx bound m i) (stop : m.core.pc = ctx.image.stop) :
    ∃ r, Exit ctx.image i r ∧ r.out = m := by
  obtain ⟨c,safe,rfl,rfl⟩ := rel
  rcases (safe 0 _ .nil).2 with ⟨r,h⟩|⟨_,h⟩
  · exact ⟨r,(finished h).2,(finished h).1⟩
  · obtain ⟨_,live,_⟩ := (transition h).1.1
    exact False.elim (live stop)

theorem reflect (rel : Related ctx bound m i) (path : Path ctx.image.Step m n out)
    (stop : out.core.pc = ctx.image.stop) :
    ∃ k j r, Path (Source ctx.image.program) i k j ∧ Exit ctx.image j r ∧ r.out = out := by
  obtain ⟨k,j,src,next,_⟩ := Ground.track (link ctx bound) (s := i) rel path
  obtain ⟨r,exit,eq⟩ := stopped next stop
  exact ⟨k,j,r,src,exit,eq⟩

private theorem responds (rel : Related ctx bound m i) (live : m.core.pc ≠ ctx.image.stop) :
    ∃ out, ctx.image.Step m out := by
  obtain ⟨c,safe,rfl,_⟩ := rel
  obtain ⟨_,edge⟩ := enabled safe live
  exact (transition edge).1.1

-- After a trap there can still be several suspended return sequences.
-- The same rank drains them without assuming termination of the target.
theorem total (rel : Related ctx bound m i)
    (ends : Eventually (must (Source ctx.image.program)) (fun j => observe j = some o) i) :
    Eventually (must Machine.Step) (ctx.image.Post o) m := by
  suffices Eventually (must ctx.image.Step) (ctx.image.Post o) m by
    clear rel
    induction this with
    | done _ h => exact .done _ h
    | step t p step _ ih =>
      obtain ⟨⟨u,live,edge⟩,all⟩ := step
      exact .step t p ⟨⟨u,edge⟩,fun y next => all y ⟨live,next⟩⟩ ih
  refine Ground.transfer (link ctx bound) (fun j => observe j = some o) (ctx.image.Post o)
    (fun h => terminal h) ?_ ?_ rel ends
  · intro x j h done
    let safe := fun t => Related ctx bound t j
    have localStep : ∀ t, safe t → ctx.image.Post o t ∨
        must ctx.image.Step t (fun u => safe u ∧ ctx.image.distance bound u < ctx.image.distance bound t) := by
      intro t ok
      by_cases halt : t.core.pc = ctx.image.stop
      · obtain ⟨r,exit,eq⟩ := stopped ok halt
        exact .inl ⟨j,r,exit,eq,Option.some.inj (exit.source.symm.trans done)⟩
      refine .inr ⟨responds ok halt,?_⟩
      intro u step
      rcases (control ok step).2.2.2 with ⟨_,same,drop⟩|⟨_,_,_,_,_,_,_,src,_⟩
      · exact ⟨same,drop⟩
      · obtain ⟨_,bad⟩ := (tick (dispatch_ok src).1).1
        exact False.elim (terminal done bad)
    have run := (Ground.block safe (ctx.image.Post o) (ctx.image.distance bound) localStep x h).1
    clear h
    induction run with
    | done _ good => exact .done _ good.2
    | step t p step _ ih => exact .step t p step ih
  · intro t j h live
    by_cases halt : t.core.pc = ctx.image.stop
    · obtain ⟨r,exit,_⟩ := stopped h halt
      exact False.elim (live.elim fun _ edge => terminal exit.source edge)
    · exact .inr (responds h halt)

theorem forward_step (h : Related ctx bound m i) (src : Source ctx.image.program i j) :
    ∃ n k c out, Path ctx.image.Step m n c.machine ∧ ctx.image.site c.machine.core.pc = some k ∧
      c.source = i ∧ cut ctx c k = true ∧ ctx.image.Step c.machine out ∧ Related ctx bound out j := by
  suffices ∀ z t, Related ctx bound t i → ctx.image.distance bound t < z →
      ∃ n k c out, Path ctx.image.Step t n c.machine ∧ ctx.image.site c.machine.core.pc = some k ∧
        c.source = i ∧ cut ctx c k = true ∧ ctx.image.Step c.machine out ∧ Related ctx bound out j from
    this _ _ h (Nat.lt_succ_self _)
  clear h
  intro z
  induction z with
  | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ z ih =>
    intro t rel le
    have live : t.core.pc ≠ ctx.image.stop := by
      intro stop
      obtain ⟨_,exit,_⟩ := stopped rel stop
      exact terminal exit.source src
    obtain ⟨u,move⟩ := responds rel live
    rcases (control rel move).2.2.2 with ⟨_,same,lt⟩|⟨k,c,_,pc,rfl,eq,hit,next,after⟩
    · obtain ⟨_,k,c,out,path,rest⟩ := ih u same (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ le))
      exact ⟨_,k,c,out,Ground.join (.more .nil move) path,rest⟩
    · have same := (tick (dispatch_ok next).1).2 j src
      exact ⟨0,k,c,u,.nil,pc,eq,hit,move,same.symm ▸ after⟩

theorem forward (rel : Related ctx bound m i) (path : Path (Source ctx.image.program) i n j) :
    ∃ k out, n ≤ k ∧ Path ctx.image.Step m k out ∧ Related ctx bound out j := by
  induction path with
  | nil => exact ⟨0,m,Nat.le_refl _,.nil,rel⟩
  | more _ src ih =>
    obtain ⟨_,_,le,run,r⟩ := ih
    obtain ⟨_,_,_,u,pre,_,_,_,step,next⟩ := forward_step r src
    exact ⟨_,u,Nat.succ_le_succ (Nat.le_add_right_of_le le),.more (Ground.join run pre) step,next⟩

-- Choose the source successor by computation on the decoded program.
def matcher (ctx : Context) (bound : Nat) :
    Ground.Matcher ctx.image.Step (Source ctx.image.program) (link ctx bound).rel (link ctx bound).rank := by
  intro x y i h step
  have hit := (control (ctx := ctx) (bound := bound) (i := i) h step).2.2.2
  cases atPC : ctx.image.site x.core.pc with
  | none =>
    refine ⟨i,.nil,?_⟩
    rcases hit with ⟨_,rel,drop⟩|⟨_,_,_,bad,_⟩
    · exact ⟨rel,fun _ => drop⟩
    · rw [atPC] at bad; contradiction
  | some k =>
    have result : ∃ j, dispatched ctx.image.program i = some j ∧ Related ctx bound y j := by
      rcases hit with ⟨bad,_⟩|⟨_,_,j,_,_,_,_,src,rel⟩
      · rw [atPC] at bad; contradiction
      · exact ⟨j,src,rel⟩
    cases read : dispatched ctx.image.program i with
    | none => exact False.elim (by obtain ⟨_,eq,_⟩ := result; rw [read] at eq; contradiction)
    | some j =>
      have src : Source ctx.image.program i j := by
        obtain ⟨⟨v,edge⟩,all⟩ := tick (dispatch_ok read).1
        exact all v edge ▸ edge
      refine ⟨j,.more .nil src,?_,fun z => False.elim (Nat.succ_ne_zero _ z)⟩
      obtain ⟨_,eq,rel⟩ := result
      cases Option.some.inj (read.symm.trans eq)
      exact rel

theorem infinite (run : Nat → Machine) (start : Related ctx bound (run 0) i)
    (steps : ∀ n, ctx.image.Step (run n) (run (n+1))) :
    ∃ (src : Nat → Config) (index : Nat → Nat), src 0 = i ∧
      (∀ k, Source ctx.image.program (src k) (src (k+1))) ∧
      (∀ k, ∃ n, k ≤ index n) ∧ (∀ n, index n ≤ index (n+1)) ∧
      ∀ n, Related ctx bound (run n) (src (index n)) ∧
        immutable (run (n+1)).core.mem ctx.args = true ∧
        ∀ k, ctx.image.site (run n).core.pc = some k →
          ∃ c, c.machine = run n ∧ c.source = src (index n) ∧ cut ctx c k = true := by
  obtain ⟨src,index,init,edges,corr⟩ := Ground.forever (link ctx bound) (matcher ctx bound)
    (fun _ => ([] : List Unit)) (fun _ => []) (fun _ => rfl) run (s := i) start steps
  refine ⟨src,index,init,edges,corr.cofinal,corr.mono,?_⟩
  intro n
  have here := control (ctx := ctx) (bound := bound) (i := src (index n)) (corr.related n) (steps n)
  refine ⟨corr.related n,here.2.1,?_⟩
  intro k pc
  rcases here.2.2.2 with ⟨bad,_⟩|⟨_,c,_,loc,mach,source,atCut,_⟩
  · rw [pc] at bad; contradiction
  · cases Option.some.inj (pc.symm.trans loc); exact ⟨c,mach,source,atCut⟩

end Oath.X64.Structural.Storage
