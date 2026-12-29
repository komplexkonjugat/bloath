import Oath.Wasm.Heap.Emit
import Oath.Wasm.Heap.Rows

/- A boundary consists of an actual Wasm frame and the residual checked
   trace. Ordinary instructions use the closed machine's typed ticks.
   The open machine intervenes only at a call to one of the three imports. -/
namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR.Generic (World Instruction Config Values point)
set_option backward.match.sparseCases false

def stackTop := pages*pageSize

structure Window (before : Memory) (r : Ram) : Prop where
  room : heapStop ≤ r.mem.size
  stack : r.sp = stackTop
  keep : Patch before r.mem literals arena

structure Link (c : Site) : Prop where
  abi : bound c.m
  sig : ∃ n, c.fn.sig = signatureOf n

inductive Running (p : Program) (before : Memory) : State → BIR.Generic.State → Prop where
  | atRow {c r ls d fuel parts s} :
      Link c → Context c r ls [] → Window before r →
      Live d c ls r.mem s.frame.get → s.saved = [] →
      trace p fuel (point s) d = some parts → readyAt c parts →
      Running p before (r.run c ls [] (body parts) []) s

inductive Final (p : Program) (before : Memory) (t : State) : Config → Prop where
  | word {s w n mem} : t.store.memory = some mem → Patch before mem literals arena →
      t.store.globals = [raw stackTop] → targetOut t (.returned n) →
      Final p before t (.stop s (.returned (.word n)),w)
  | trap {s w row mem u} :
      BIR.Generic.fetch p.code (point s) = some row →
      t.trapOK 0 (record s.id row.origin 3) → t.store.memory = some u →
      Patch before mem literals arena → Patch mem u 0 16 →
      Final p before t (.stop s (.trap 3 row.origin),w)

def Matches (p : Program) (before : Memory) (t : State) (j : Config) :=
  Final p before t j ∨ ∃ s w, j = (.run s,w) ∧ Running p before t s

def Denied (host : Service) (start t : State) :=
  Exhausted host t ∧ ∃ c r ls tail q, Chain host start (callSite c r ls tail q) ∧
    q.valid ∧ host q = some 0 ∧ Step host (callSite c r ls tail q) t

def Advances (host : Service) (p : Program) (before : Memory) (t : State) (i : Config) :=
  ∃ u, Chain host t u ∧ (Denied host t u ∨ ∃ j, edge p.code i j ∧ Matches p before u j)

variable {host : Service} {p : Program} {c : Site} {ls locals : Locals} {r : Ram}
  {before mem : Memory} {s : BIR.Generic.State} {w : World} {row : Instruction}
  {q : Line} {rest : List Instr} {xs : Stack} {part : Seq} {n fuel : Nat} {more : List Part}

theorem Window.write (h : Window before r) (patch : Patch r.mem mem literals arena) :
    Window before {r with mem} :=
  ⟨Patch.room patch h.room,h.stack,h.keep.trans patch⟩

theorem finish_body (env : Context c r ls []) (ok : tailOK c rest part)
    (flow : Flow c r ls xs part {r with mem} locals []) :
    Context c {r with mem} locals [] ∧
      Segment (r.run c ls [] (ops part ++ .nop::rest) xs)
        (Ram.run {r with mem} c locals [] rest []) := by
  obtain ⟨both,post⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checks,mid⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨after,_,go⟩ := flow.run env checks mid
  exact ⟨after,go (.last (issuing (after.typed (xs := []) mid) (after.typed (xs := []) post) rfl rfl))⟩

theorem returns (env : Context c r ls []) (link : Link c) (ok : c.ready (.ret::rest) [.i64]) :
    Segment (r.run c ls [] (.ret::rest) [raw n])
      ⟨r.install c.m,result,.returned [raw n]⟩ := by
  have post : (State.mk (r.install c.m) result (.returned [raw n])).typed = true :=
    Bool.and_eq_true_iff.mpr ⟨env.healthy,rfl⟩
  refine .last (issuing (env.typed (xs := [raw n]) ok) post rfl ?_)
  obtain ⟨arity,sig⟩ := link.sig
  change Cursor.leave ⟨r.install c.m,result,c.frame ls rest [raw n],[]⟩ true = _
  simp only [Cursor.leave,Site.frame,sig]; rfl

theorem command_step (contract : Contract host) (link : Link c) (env : Context c r ls [])
    (win : Window before r) (root : s.saved = [])
    (hit : BIR.Generic.fetch p.code (point s) = some row)
    (ok : q.cmd.ok c (body more) (record s.id row.origin 3)) (ready : readyAt c more)
    (cont : ∀ d, q.after = some d → trace p fuel (successor (point s) q.jump) d = some more)
    (eff : Effect p c r ls s w row q) :
    Advances host p before
      (r.run c ls [] (q.cmd.code (record s.id row.origin 3) ++ body more) []) (.run s,w) := by
  cases eff with
  | next run flow patch live =>
    obtain ⟨after,path⟩ := finish_body env ok flow
    simp only [Command.code,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,.closed path,.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,.inr
      ⟨_,_,rfl,.atRow link after (win.write patch) live root (cont _ rfl) ready⟩⟩⟩
  | ret run flow small =>
    obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,go⟩ := flow.run env checks post
    simp only [Command.code,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,.closed (go (returns env link post)),.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,
      .inl (.word rfl win.keep (by rw [← win.stack]; rfl) ⟨small,rfl⟩)⟩⟩
  | call request run valid args tail =>
    simp only [Heap.call,Command.ok,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨checks,mid⟩,pre⟩,post⟩,last⟩ := ok
    obtain ⟨_,_,go⟩ := args.run env checks mid
    have path := go (.last (issuing (env.typed (xs := request.args) mid)
      (env.typed (xs := request.args) pre) rfl rfl))
    simp only [Heap.call,Command.code,List.append_assoc,List.cons_append,List.nil_append]
    rcases service_step contract link.abi env win.room valid pre post with
      ⟨t,step,zero,fail⟩|⟨a,m,grant,change,patch,step⟩
    · exact ⟨_,.join (.closed path) (.one step),.inl
        ⟨fail,_,_,_,_,request,.closed path,valid,zero,step⟩⟩
    · obtain ⟨u,locals,flow,write,live⟩ := tail a m grant change patch
      have context : Context c {r with mem := m} ls [] := env.memory patch.pages patch.limit
      obtain ⟨after,endPath⟩ := finish_body context last flow
      have keep := win.write ((patch.trans write).extend (by decide) (by decide))
      exact ⟨_,.join (.closed path) (.join (.one step) (.closed endPath)),
        .inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,.inr
          ⟨_,_,rfl,.atRow link after keep live root (cont _ rfl) ready⟩⟩⟩
  | pass test success =>
    simp only [Command.ok,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨checks,mid⟩,cond⟩,last⟩ := ok
    obtain ⟨_,_,go⟩ := test.run env checks mid
    cases success with
    | next run flow patch live =>
      obtain ⟨after,path⟩ := finish_body env last flow
      simp only [Command.code,List.append_assoc,List.cons_append,List.nil_append]
      exact ⟨_,.closed (go (pass env mid (Bool.and_eq_true_iff.mp cond).2 path)),
        .inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,.inr
          ⟨_,_,rfl,.atRow link after (win.write patch) live root (cont _ rfl) ready⟩⟩⟩
  | trap run test =>
    simp only [Command.ok,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨checks,mid⟩,cond⟩,_⟩ := ok
    obtain ⟨_,_,go⟩ := test.run env checks mid
    obtain ⟨a,inside,good⟩ := any_some (Bool.and_eq_true_iff.mp cond).1
    obtain ⟨ops,valid⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨enter,fn,modEq,_⟩ := branch (n := 1) rfl inside env mid
    obtain ⟨t,path,trap,mem,eq,patch⟩ := trap_exact (env.move fn modEq)
      (Nat.le_trans (by decide) win.room) valid
    simp only [Command.code,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨t,.closed (go (enter ?_)),.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,
      .inl (.trap hit trap eq win.keep patch)⟩⟩
    unfold Ram.atPoint
    rw [of_decide_eq_true ops]; exact path

theorem advance {t : State} {i : Config} (contract : Contract host) (safe : Safe p.code i)
    (visit : BIR.Generic.Reachable p.code i (.run s,w)) (live : Running p before t s) :
    Advances host p before t (.run s,w) := by
  cases live with
  | @atRow c r ls d fuel parts _ link env win map root compiled valid =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨row,hit,rest⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨q,low,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨more,cont,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨both,ready⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨ty,ok⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨ty,ty'⟩ := of_decide_eq_true ty
      have atSite : Row p c r ls s w row d :=
        ⟨map,win.room,ty,ty',safe.defined visit hit,root⟩
      refine command_step (fuel := fuel) contract link env win root hit ok ready ?_ (row_effect atSite low)
      intro e after
      rw [after] at cont; exact cont

end Oath.Wasm.Structural.Heap
