import Oath.X64.NumericFlow

/- The processor is free to choose *any* reply at each arithmetic
   instruction. A relation with a countdown covers stuttering inside
   one row. The rank and the BIR state are absent from the processor. -/
namespace Oath.X64.Structural.Numeric
open Oath.BIR.Generic (Config Wide)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

def Run (ctx : Context) (m out : Machine) :=
  m.core.pc ≠ ctx.image.stop ∧ Step m out

def Ready (ctx : Context) (bound : Nat) (c : Cursor) :=
  (∃ r, finish ctx c = some r) ∨
    must (Run ctx) c.machine (fun out => (update ctx bound c out).isSome)

def Safe (ctx : Context) (bound : Nat) (c : Cursor) :=
  ∀ n d, Path (Edge ctx bound) c n d → Ready ctx bound d

variable {ctx : Context} {c d : Cursor} {bound : Nat} {m out : Machine}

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

theorem stopped (h : Safe ctx bound c) (stop : c.machine.core.pc = ctx.image.stop) :
    ∃ r, r.out = c.machine ∧ Exit ctx c.source r := by
  rcases h 0 _ .nil with ⟨_,exit⟩|⟨⟨_,live,_⟩,_⟩
  · exact ⟨_,finished exit⟩
  · exact False.elim (live stop)

theorem enabled (h : Safe ctx bound c) (live : c.machine.core.pc ≠ ctx.image.stop) :
    must Step c.machine (fun out => (update ctx bound c out).isSome) := by
  rcases h 0 _ .nil with ⟨_,exit⟩|⟨⟨_,_,step⟩,all⟩
  · obtain ⟨eq,r⟩ := finished exit
    exact False.elim (live (eq ▸ r.pc))
  · exact ⟨⟨_,step⟩,fun y next => all y ⟨live,next⟩⟩

-- A real processor step determines the next monitor state by computation.
-- In particular, two different payloads need not have the same successor.
theorem control (h : Safe ctx bound c) (step : Run ctx c.machine out) :
    ∃ d, update ctx bound c out = some d ∧ d.machine = out ∧
      Edge ctx bound c d ∧ Transition ctx bound c d ∧ Safe ctx bound d := by
  obtain ⟨d,ok⟩ := Option.isSome_iff_exists.mp ((enabled h step.1).2 out step.2)
  obtain ⟨eq,trans⟩ := updated ok
  have edge : Edge ctx bound c d := ⟨eq.symm ▸ step.2,by rw [eq]; exact ok⟩
  exact ⟨d,ok,eq,edge,trans,h.after edge⟩

theorem replies (h : Safe ctx bound c) (live : c.machine.core.pc ≠ ctx.image.stop)
    (ok : issue c.machine = .ok (.produce q)) (choice : q.Allowed bits) :
    ∃ d, d.machine = q.commit bits ∧ Safe ctx bound d ∧ Transition ctx bound c d := by
  obtain ⟨_,_,eq,_,trans,safe⟩ := control h ⟨live,_,ok,bits,choice,rfl⟩
  exact ⟨_,eq,safe,trans⟩

theorem lift_path (h : Safe ctx bound c) (path : Path (Run ctx) c.machine n out) :
    ∃ d, d.machine = out ∧ Path (Edge ctx bound) c n d ∧ Safe ctx bound d := by
  induction path with
  | nil => exact ⟨c,rfl,.nil,h⟩
  | more _ step ih =>
    obtain ⟨_,rfl,run,safe⟩ := ih
    obtain ⟨_,_,eq,edge,_,after⟩ := control safe step
    exact ⟨_,eq,.more run edge,after⟩

theorem forward (h : Safe ctx bound c) (path : Path (Run ctx) c.machine n out) :
    ∃ d k, d.machine = out ∧ Path (Edge ctx bound) c n d ∧ Safe ctx bound d ∧
      Path (Wide ctx.plan.program.code) c.source k d.source ∧
      (k = 0 → n + d.left ≤ c.left) := by
  obtain ⟨d,eq,run,safe⟩ := lift_path h path
  obtain ⟨k,j,src,same,rank⟩ := Ground.track (link ctx bound) (s := c.source) rfl run
  change d.source = j at same
  cases same
  exact ⟨d,k,eq,run,safe,src,rank⟩

theorem progress (h : Safe ctx bound c) (path : Path (Run ctx) c.machine (c.left+1) out) :
    ∃ d k, d.machine = out ∧ Safe ctx bound d ∧
      Path (Wide ctx.plan.program.code) c.source (k+1) d.source := by
  obtain ⟨d,eq,run,safe⟩ := lift_path h path
  obtain ⟨k,j,src,same⟩ := Ground.progress (link ctx bound) (s := c.source) rfl run
  change d.source = j at same
  exact ⟨d,k,eq,safe,same.symm ▸ src⟩

theorem reflect (h : Safe ctx bound c) (path : Path (Run ctx) c.machine n out)
    (halt : out.core.pc = ctx.image.stop) :
    ∃ k i r, Path (Wide ctx.plan.program.code) c.source k i ∧ r.out = out ∧ Exit ctx i r := by
  obtain ⟨_,_,rfl,_,safe,src,_⟩ := forward h path
  obtain ⟨_,eq,exit⟩ := stopped safe halt
  exact ⟨_,_,_,src,eq,exit⟩

-- Construct successive witnesses directly from target states. No
-- selection of a preferred NaN payload, even on an infinite loop.
def follow (ctx : Context) (bound : Nat) (run : Nat → Machine) (c : Cursor) : Nat → Cursor
  | 0 => c
  | n+1 =>
    let before := follow ctx bound run c n
    (update ctx bound before (run (n+1))).getD before

def matcher (ctx : Context) (bound : Nat) :
    Ground.Matcher (Edge ctx bound) (Wide ctx.plan.program.code)
      (link ctx bound).rel (link ctx bound).rank := by
  intro x y i h edge
  change x.source = i at h
  cases h
  have step := (transition edge).source
  by_cases lt : y.left < x.left
  · have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (transition edge).bounded)
    exact ⟨_,.nil,(step.resolve_right (fun k => ne k.2)).1,fun _ => lt⟩
  · have src := (step.resolve_left (fun k => lt k.2)).1
    exact ⟨_,.more .nil src,rfl,fun z => False.elim (Nat.succ_ne_zero _ z)⟩

theorem infinite (h : Safe ctx bound c) (run : Nat → Machine) (start : run 0 = c.machine)
    (steps : ∀ n, Run ctx (run n) (run (n+1))) :
    ∃ (src : Nat → Config) (index : Nat → Nat), src 0 = c.source ∧
      (∀ k, Wide ctx.plan.program.code (src k) (src (k+1))) ∧
      (∀ k, ∃ n, k ≤ index n) ∧ (∀ n, index n ≤ index (n+1)) ∧
      ∀ n, ∃ d, d.machine = run n ∧ d.source = src (index n) ∧
        Transition ctx bound d (follow ctx bound run c (n+1)) := by
  let f := follow ctx bound run c
  have all (n) : (f n).machine = run n ∧ Safe ctx bound (f n) := by
    induction n with
    | zero => exact ⟨start.symm,h⟩
    | succ n ih =>
      obtain ⟨_,ok,eq,_,_,safe⟩ := control ih.2 (ih.1.symm ▸ steps n)
      have same : f (n+1) = _ := congrArg (fun o : Option Cursor => o.getD (f n)) ok
      rw [same]
      exact ⟨eq,safe⟩
  have edges (n) : Edge ctx bound (f n) (f (n+1)) := by
    obtain ⟨_,ok,_,edge,_⟩ := control (all n).2 ((all n).1.symm ▸ steps n)
    have same : f (n+1) = _ := congrArg (fun o : Option Cursor => o.getD (f n)) ok
    rw [same]
    exact edge
  obtain ⟨src,index,init,moves,corr⟩ := Ground.forever (link ctx bound) (matcher ctx bound)
    (fun _ => ([] : List Unit)) (fun _ => []) (fun _ => rfl) f (s := c.source) rfl edges
  exact ⟨src,index,init,moves,corr.cofinal,corr.mono,
    fun n => ⟨_,(all n).1,corr.related n,transition (edges n)⟩⟩

end Oath.X64.Structural.Numeric
