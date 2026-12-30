import Oath.Wasm.Complete.Typing

/- Reuse the service and ownership semantics without the old inline
   trap. A failed checked access now calls the same private function as
   a failed exported precondition or a failed arithmetic guard. -/
namespace Oath.Wasm.Structural.Complete.Services
open Linear
open Heap (Part Command Line Service Contract Window Link Live Chain Denied Effect
  trace successor tailOK finish_body returns service_step row_effect)
open Wrappers (gateCode gateOK gate_pass gate_fail coldOK Sealed)
open BIR.Generic (World Instruction Config Reachable point)
open Ground (Eventually must)
set_option backward.match.sparseCases false

def lower (i : Nat) (e : Record) : Command → List Instr
  | .test cond body => gateCode cond i e ++ (ops body ++ [.nop])
  | cmd => cmd.code e

def checks (i : Nat) (c : Site) (rest : List Instr) (e : Record) : Command → Bool
  | .test cond body => gateOK c (ops body ++ .nop::rest) cond i e && tailOK c rest body
  | cmd => cmd.ok c rest e

def code (i : Nat) : List Part → List Instr
  | [] => [.finish]
  | a::as => lower i a.trap a.cmd ++ code i as

def readyAt (i : Nat) (c : Site) : List Part → Bool
  | [] => true
  | a::as => decide (c.ty a.top = some .i64 ∧ c.ty (a.top+1) = some .i64) &&
      checks i c (code i as) a.trap a.cmd && readyAt i c as

inductive Running (i : Nat) (p : Program) (before : Memory) : State → BIR.Generic.State → Prop where
  | atRow {c r ls d fuel parts s} :
      Link c → Wrappers.coldOK c.m i → Context c r ls [] → Window before r →
      Live d c ls r.mem s.frame.get → s.saved = [] →
      trace p fuel (point s) d = some parts → readyAt i c parts →
      Running i p before (r.run c ls [] (code i parts) []) s

def Final (p : Program) (before : Memory) (t : State) (j : Config) :=
  Heap.Final p before t j ∧
    ∀ s w o, j = (.stop s (.trap 3 o),w) → Sealed t (record s.id o 3)

def Matches (i : Nat) (p : Program) (before : Memory) (t : State) (j : Config) :=
  Final p before t j ∨ ∃ s w, j = (.run s,w) ∧ Running i p before t s

def Advances (i : Nat) (host : Service) (p : Program) (before : Memory) (t : State) (j : Config) :=
  ∃ u, Chain host t u ∧ (Denied host t u ∨ ∃ k, edge p.code j k ∧ Matches i p before u k)

variable {host : Service} {p : Program} {c : Site} {ls : Locals} {r : Ram}
  {before : Memory} {s : BIR.Generic.State} {w : World} {row : Instruction}
  {q : Line} {fuel i : Nat} {more : List Part} {t u : State} {j : Config} {o : Answer}

theorem command (contract : Contract host) (link : Link c) (cold : Wrappers.coldOK c.m i)
    (env : Context c r ls []) (win : Window before r) (root : s.saved = [])
    (hit : BIR.Generic.fetch p.code (point s) = some row)
    (ok : checks i c (code i more) (record s.id row.origin 3) q.cmd) (ready : readyAt i c more)
    (cont : ∀ d, q.after = some d → trace p fuel (successor (point s) q.jump) d = some more)
    (eff : Heap.Effect p c r ls s w row q) :
    Advances i host p before
      (r.run c ls [] (lower i (record s.id row.origin 3) q.cmd ++ code i more) []) (.run s,w) := by
  cases eff with
  | next run flow patch live =>
    obtain ⟨after,path⟩ := finish_body env ok flow
    simp only [lower,Command.code,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,.closed path,.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,.inr
      ⟨_,_,rfl,.atRow link cold after (win.write patch) live root (cont _ rfl) ready⟩⟩⟩
  | ret run flow small =>
    obtain ⟨checks,post⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,go⟩ := flow.run env checks post
    simp only [lower,Command.code,List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,.closed (go (returns env link post)),.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,
      .inl ⟨.word rfl win.keep (by rw [← win.stack]; rfl) ⟨small,rfl⟩,fun _ _ _ => nofun⟩⟩⟩
  | call request run valid args tail =>
    simp only [Heap.call,checks,Command.ok,Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨⟨check,mid⟩,pre⟩,post⟩,last⟩ := ok
    obtain ⟨_,_,go⟩ := args.run env check mid
    have path := go (.last (issuing (env.typed (xs := request.args) mid)
      (env.typed (xs := request.args) pre) rfl rfl))
    simp only [Heap.call,lower,Command.code,List.append_assoc,List.cons_append,List.nil_append]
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
          ⟨_,_,rfl,.atRow link cold after keep live root (cont _ rfl) ready⟩⟩⟩
  | pass test success =>
    obtain ⟨gate,last⟩ := Bool.and_eq_true_iff.mp ok
    cases success with
    | next run flow patch live =>
      obtain ⟨after,path⟩ := finish_body env last flow
      simp only [lower,List.append_assoc,List.cons_append,List.nil_append]
      exact ⟨_,.closed (gate_pass env gate test path),
        .inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,.inr
          ⟨_,_,rfl,.atRow link cold after (win.write patch) live root (cont _ rfl) ready⟩⟩⟩
  | trap run test =>
    obtain ⟨_,_,_,first,last,done,eq,patch⟩ := gate_fail env (Nat.le_trans (by decide) win.room)
      cold (Bool.and_eq_true_iff.mp ok).1 test
    simp only [lower,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨_,.join (.closed first) (.closed last),.inr ⟨_,(BIR.Generic.tick_iff hit w run).mpr rfl,
      .inl ⟨.trap hit done.1 eq win.keep patch,?_⟩⟩⟩
    intro x y z h; cases h; exact done

theorem advance (contract : Contract host) (safe : Safe p.code j)
    (visit : Reachable p.code j (.run s,w)) (live : Running i p before t s) :
    Advances i host p before t (.run s,w) := by
  cases live with
  | @atRow c r ls d fuel parts _ link cold env win map root compiled valid =>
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
      have atSite : Heap.Row p c r ls s w row d :=
        ⟨map,win.room,ty,ty',safe.defined visit hit,root⟩
      refine command (fuel := fuel) contract link cold env win root hit ok ready ?_ (row_effect atSite low)
      intro e after
      rw [after] at cont; exact cont

theorem preserve (contract : Contract host) (safe : Safe p.code j)
    (initial : Chain host t u) (start : Matches i p before u j)
    (run : Eventually (must (edge p.code)) (fun k => sourceOut k o) j) :
    Eventually (must (Heap.Step host)) (fun v => Denied host t v ∨
      ∃ k, Reachable p.code j k ∧ sourceOut k o ∧ Final p before v k) t := by
  let goal := fun v => Denied host t v ∨ ∃ k, Reachable p.code j k ∧ sourceOut k o ∧ Final p before v k
  suffices ∀ k, Eventually (must (edge p.code)) (fun z => sourceOut z o) k →
      ∀ v, Chain host t v → Reachable p.code j k → Matches i p before v k →
        Eventually (must (Heap.Step host)) goal v from initial.follow (this _ run u initial .start start)
  intro k total
  induction total with
  | done k out =>
    rintro v _ visit (final|⟨_,_,rfl,_⟩)
    · exact .done _ (.inr ⟨_,visit,out,final⟩)
    · cases o <;> contradiction
  | step k post move _ ih =>
    rintro v prior visit (final|⟨s,w,rfl,live⟩)
    · obtain ⟨_,reply,_⟩ := move.1
      cases final.1 <;> exact nomatch reply
    obtain ⟨z,path,fail|⟨next,step,matched⟩⟩ := advance contract safe visit live
    · exact path.follow (.done _ (.inl (fail.extend (.inr prior))))
    · exact path.follow (ih next (move.2 _ step) z (prior.join path) (.step visit step) matched)

end Oath.Wasm.Structural.Complete.Services
