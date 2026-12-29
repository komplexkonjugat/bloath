import Oath.X64.HeapStep

/- Rank counts target steps to the next source label or external
   return. It includes service transitions and exit cleanup, and does
   not depend on monitor state. -/
namespace Oath.X64.Structural.Heap
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
open Storage (dispatched dispatch_ok)
set_option backward.match.sparseCases false

def Context.distance (ctx : Context) : Nat → Cpu → Nat
  | 0,_ => 0
  | n+1,x =>
    if x.machine.core.pc = ctx.image.stop ∨ (ctx.image.site x.machine.core.pc).isSome then 0
    else match ctx.next x with
      | some y => ctx.distance n y + 1
      | none => 0

variable {ctx : Context} {provider : Provider} {bound : Nat} {x y : Cpu} {i j : Config} {c d : Cursor}

private theorem stable (h : Safe ctx bound c) (le : c.left ≤ n) :
    ctx.distance (n+1) c.cpu = ctx.distance n c.cpu := by
  induction n generalizing c with
  | zero =>
    by_cases stop : c.cpu.machine.core.pc = ctx.image.stop ∨ (ctx.image.site c.cpu.machine.core.pc).isSome
    · simp only [Context.distance,ite_eq_left stop]
    obtain ⟨_,edge⟩ := enabled h (fun eq => stop (.inl eq))
    rcases (transition edge).sync with ⟨_,_,lt⟩ | ⟨k,pc,_⟩
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt le))
    · exact False.elim (stop (.inr (Option.isSome_iff_exists.mpr ⟨k,pc⟩)))
  | succ n ih =>
    by_cases stop : c.cpu.machine.core.pc = ctx.image.stop ∨ (ctx.image.site c.cpu.machine.core.pc).isSome
    · simp only [Context.distance,ite_eq_left stop]
    obtain ⟨d,edge⟩ := enabled h (fun eq => stop (.inl eq))
    have t := transition edge
    rcases t.sync with ⟨_,_,lt⟩ | ⟨k,pc,_⟩
    · have eq := ih (h.after edge) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt le))
      rw [Context.distance,ite_eq_right stop,t.move]
      change ctx.distance (n+1) d.cpu + 1 = _
      rw [eq]
      conv => rhs; rw [Context.distance,ite_eq_right stop,t.move]
    · exact False.elim (stop (.inr (Option.isSome_iff_exists.mpr ⟨k,pc⟩)))

theorem rank_drop (h : Safe ctx bound c) (edge : Edge ctx bound c d)
    (silent : ctx.image.site c.cpu.machine.core.pc = none) :
    ctx.distance bound d.cpu < ctx.distance bound c.cpu := by
  have t := transition edge
  rcases t.sync with ⟨_,_,lt⟩|⟨_,hit,_⟩
  · have le := Nat.lt_of_lt_of_le lt (h 0 _ .nil).1
    cases bound with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ n =>
      have eq := stable (h.after edge) (Nat.le_of_lt_succ le)
      rw [eq,Context.distance,ite_eq_right (not_or.mpr
        ⟨t.running,by rw [silent]; exact Bool.false_ne_true⟩),t.move]
      exact Nat.lt_succ_self _
  · rw [silent] at hit; contradiction

def Related (ctx : Context) (bound : Nat) (x : Cpu) (i : Config) :=
  ∃ c, Safe ctx bound c ∧ c.cpu = x ∧ c.source = i

theorem control (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (move : ctx.Step provider x y) :
    Corresponds ctx x y ∧ y.failed = false ∧
    Storage.immutable y.machine.core.mem ctx.host.args = true ∧
    readOnly y.machine.core.mem ctx.host.imports.pool ctx.plan.pool.bytes = true ∧
    y.machine.core.regs.read GP.r10 = some ctx.rt.tls ∧
    ((ctx.image.site x.machine.core.pc = none ∧ Related ctx bound y i ∧
      ctx.distance bound y < ctx.distance bound x) ∨
      ∃ k c j, ctx.image.site x.machine.core.pc = some k ∧ c.cpu = x ∧ c.source = i ∧
        cut ctx c k = true ∧ dispatched ctx.image.program i = some j ∧ Related ctx bound y j) := by
  obtain ⟨c,safe,rfl,rfl⟩ := rel
  obtain ⟨d,edge⟩ := enabled safe move.1
  have t := transition edge
  cases (step runtime t.running t.move).2 y move
  have valid := t.valid
  simp only [Context.protectedState,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨correspondence t.move t.stack,t.clean,valid.1.2,valid.2,valid.1.1.1,?_⟩
  rcases t.sync with ⟨silent,same,_⟩|⟨k,pc,hit,src,_⟩
  · exact .inl ⟨silent,⟨d,safe.after edge,rfl,same⟩,rank_drop safe edge silent⟩
  · exact .inr ⟨k,c,d.source,pc,rfl,rfl,hit,src,d,safe.after edge,rfl,rfl⟩

theorem stopped (rel : Related ctx bound x i) (stop : x.machine.core.pc = ctx.image.stop) :
    x.blocks = [] ∧ x.failed = false ∧ ∃ r, Exit ctx.image i r ∧ r.out = x.machine := by
  obtain ⟨c,safe,rfl,rfl⟩ := rel
  rcases (safe 0 _ .nil).2 with ⟨r,h⟩|⟨_,h⟩
  · obtain ⟨empty,clean,eq,exit⟩ := finished h
    exact ⟨empty,clean,r,exit,eq⟩
  · exact False.elim ((transition h).running stop)

theorem responds (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (live : x.machine.core.pc ≠ ctx.image.stop) : ∃ y, ctx.Step provider x y := by
  obtain ⟨_,safe,rfl,_⟩ := rel
  obtain ⟨_,edge⟩ := enabled safe live
  exact (step runtime live (transition edge).move).1

def matcher (runtime : Contract ctx.rt provider) (bound : Nat) :
    Ground.Matcher (ctx.Step provider) (Source ctx.image.program) (Related ctx bound)
      (fun x _ => ctx.distance bound x) := by
  intro x y i h edge
  have hit := (control runtime h edge).2.2.2.2.2
  cases atPC : ctx.image.site x.machine.core.pc with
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

def link (runtime : Contract ctx.rt provider) (bound : Nat) :
    Ground.Link (ctx.Step provider) (Source ctx.image.program) :=
  Ground.Link.ofMatcher (rel := Related ctx bound) (rank := fun x _ => ctx.distance bound x)
    (matcher runtime bound)

theorem progress (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (path : Path (ctx.Step provider) x (ctx.distance bound x+1) y) :
    ∃ n j, Path (Source ctx.image.program) i (n+1) j ∧ Related ctx bound y j :=
  Ground.progress (link runtime bound) (s := i) rel path

theorem reflect (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (path : Path (ctx.Step provider) x n y) (stop : y.machine.core.pc = ctx.image.stop) :
    y.blocks = [] ∧ y.failed = false ∧
    ∃ k j r, Path (Source ctx.image.program) i k j ∧ Exit ctx.image j r ∧ r.out = y.machine := by
  obtain ⟨k,j,src,next,_⟩ := Ground.track (link runtime bound) (s := i) rel path
  obtain ⟨empty,clean,r,exit,eq⟩ := stopped next stop
  exact ⟨empty,clean,k,j,r,src,exit,eq⟩

def Post (ctx : Context) (o : Outcome) (x : Cpu) :=
  x.blocks = [] ∧ x.failed = false ∧ ctx.image.Post o x.machine

theorem total (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (ends : Eventually (must (Source ctx.image.program)) (fun j => observe j = some o) i) :
    Eventually (must (ctx.Step provider)) (Post ctx o) x := by
  refine Ground.transfer (link runtime bound) (fun j => observe j = some o) (Post ctx o)
    (fun h => terminal h) ?_ ?_ rel ends
  · intro t j h done
    let safe := fun t => Related ctx bound t j
    have advance : ∀ t, safe t → Post ctx o t ∨
        must (ctx.Step provider) t (fun u => safe u ∧ ctx.distance bound u < ctx.distance bound t) := by
      intro t ok
      by_cases halt : t.machine.core.pc = ctx.image.stop
      · obtain ⟨empty,clean,r,exit,eq⟩ := stopped ok halt
        exact .inl ⟨empty,clean,j,r,exit,eq,Option.some.inj (exit.source.symm.trans done)⟩
      refine .inr ⟨responds runtime ok halt,?_⟩
      intro u edge
      rcases (control runtime ok edge).2.2.2.2.2 with ⟨_,same,drop⟩|⟨_,_,_,_,_,_,_,src,_⟩
      · exact ⟨same,drop⟩
      · obtain ⟨_,bad⟩ := (tick (dispatch_ok src).1).1
        exact False.elim (terminal done bad)
    have run := (Ground.block safe (Post ctx o) (ctx.distance bound) advance t h).1
    clear h
    induction run with
    | done _ good => exact .done _ good.2
    | step t p step _ ih => exact .step t p step ih
  · intro t j h live
    by_cases halt : t.machine.core.pc = ctx.image.stop
    · obtain ⟨_,_,_,exit,_⟩ := stopped h halt
      exact False.elim (live.elim fun _ edge => terminal exit.source edge)
    · exact .inr (responds runtime h halt)

theorem forward_step (runtime : Contract ctx.rt provider) (h : Related ctx bound x i)
    (src : Source ctx.image.program i j) :
    ∃ n k c out, Path (ctx.Step provider) x n c.cpu ∧ ctx.image.site c.cpu.machine.core.pc = some k ∧
      c.source = i ∧ cut ctx c k = true ∧ ctx.Step provider c.cpu out ∧ Related ctx bound out j := by
  suffices ∀ z t, Related ctx bound t i → ctx.distance bound t < z →
      ∃ n k c out, Path (ctx.Step provider) t n c.cpu ∧ ctx.image.site c.cpu.machine.core.pc = some k ∧
        c.source = i ∧ cut ctx c k = true ∧ ctx.Step provider c.cpu out ∧ Related ctx bound out j from
    this _ _ h (Nat.lt_succ_self _)
  clear h
  intro z
  induction z with
  | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ z ih =>
    intro t rel le
    have live : t.machine.core.pc ≠ ctx.image.stop := by
      intro stop
      obtain ⟨_,_,_,exit,_⟩ := stopped rel stop
      exact terminal exit.source src
    obtain ⟨u,move⟩ := responds runtime rel live
    rcases (control runtime rel move).2.2.2.2.2 with ⟨_,same,lt⟩|⟨k,c,_,pc,rfl,eq,hit,next,after⟩
    · obtain ⟨_,k,c,out,path,rest⟩ := ih u same (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ le))
      exact ⟨_,k,c,out,Ground.join (.more .nil move) path,rest⟩
    · have same := (tick (dispatch_ok next).1).2 j src
      exact ⟨0,k,c,u,.nil,pc,eq,hit,move,same.symm ▸ after⟩

theorem forward (runtime : Contract ctx.rt provider) (rel : Related ctx bound x i)
    (path : Path (Source ctx.image.program) i n j) :
    ∃ k out, n ≤ k ∧ Path (ctx.Step provider) x k out ∧ Related ctx bound out j := by
  induction path with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil,rel⟩
  | more _ src ih =>
    obtain ⟨_,_,le,run,r⟩ := ih
    obtain ⟨_,_,_,u,pre,_,_,_,step,next⟩ := forward_step runtime r src
    exact ⟨_,u,Nat.succ_le_succ (Nat.le_add_right_of_le le),.more (Ground.join run pre) step,next⟩

theorem infinite (runtime : Contract ctx.rt provider) (run : Nat → Cpu)
    (start : Related ctx bound (run 0) i) (steps : ∀ n, ctx.Step provider (run n) (run (n+1))) :
    ∃ (src : Nat → Config) (index : Nat → Nat), src 0 = i ∧
      (∀ k, Source ctx.image.program (src k) (src (k+1))) ∧
      (∀ k, ∃ n, k ≤ index n) ∧ (∀ n, index n ≤ index (n+1)) ∧
      ∀ n, Related ctx bound (run n) (src (index n)) ∧ Corresponds ctx (run n) (run (n+1)) := by
  obtain ⟨src,index,init,edges,corr⟩ := Ground.forever (link runtime bound) (matcher runtime bound)
    (fun _ => ([] : List Unit)) (fun _ => []) (fun _ => rfl) run (s := i) start steps
  exact ⟨src,index,init,edges,corr.cofinal,corr.mono,fun n =>
    ⟨corr.related n,(control runtime (bound := bound) (i := src (index n)) (corr.related n) (steps n)).1⟩⟩

end Oath.X64.Structural.Heap
