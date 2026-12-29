import Oath.Wasm.Lowering
import Oath.BIR.Generic.Certificate

/- The exported theorems use only the decoded BIR program and its own
   execution. There is no premise about a producer's layout, an expression
   translation, a simulation relation or a target execution bound. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Config World Reachable Execution Code)
open Oath.Ground (Eventually must Path)
set_option backward.match.sparseCases false

variable {p : Program} {code : Code} {i j : Config} {o : Answer} {ns : List Nat}
  {bytes source : Bytes} {s : BIR.Generic.State} {w : World}

def Safe (code : Code) (entry : Config) :=
  ∀ s e w, Reachable code entry (.stop s e,w) → ∃ o, sourceOut (.stop s e,w) o

theorem mode_step (step : edge code i j) : j.2.mode = i.2.mode := by
  obtain ⟨ctl,world⟩ := i
  cases ctl with
  | stop => obtain ⟨r,_⟩ := step; exact nomatch r
  | run state =>
    unfold edge BIR.Generic.Step at step
    generalize BIR.Generic.dispatch code (.run state,world) = op at step
    change BIR.Generic.Packets.Op (.run state) at op
    cases op <;> obtain ⟨_,rfl⟩ := step <;> rfl

theorem mode_fixed (visit : Reachable code i j) : j.2.mode = i.2.mode := by
  induction visit with
  | start => rfl
  | step _ h ih => exact (mode_step h).trans ih

theorem Safe.defined {row : BIR.Generic.Instruction} (safe : Safe p.code i)
    (visit : Reachable p.code i (.run s,w)) (hit : BIR.Generic.fetch p.code (BIR.Generic.point s) = some row) :
    Defined p s w row := by
  constructor
  · intro payload req
    have openRow : BIR.Generic.dispatch p.code (.run s,w) = BIR.Generic.Packets.Op.request payload := by
      simp only [BIR.Generic.dispatch,hit,req]; rfl
    -- An open packet permits an unsupported exit, so universal safety
    -- rules it out even if some particular reply happens to return.
    have step := BIR.Generic.request_step openRow ⟨.exit .unsupported,w.memory.heap,[],[]⟩
    obtain ⟨out,h⟩ := safe s .unsupported _ (.step visit step)
    cases out <;> contradiction
  · intro stop
    obtain ⟨out,h⟩ := safe s .unsupported _ (.step visit ((BIR.Generic.tick_iff hit w stop).mpr rfl))
    cases out <;> contradiction
  · intro stop
    obtain ⟨out,h⟩ := safe s (.proofGap row.origin) _
      (.step visit ((BIR.Generic.tick_iff hit w stop).mpr rfl))
    cases out <;> contradiction

theorem source_local (safe : Safe p.code (initial p ns)) : Local p (initial p ns) := by
  intro s w visit words l _ _ row hit dest stmt low
  exact ⟨mode_fixed visit,effect_step hit (lowered (safe.defined visit hit) words dest low)⟩

theorem refinement (h : emit p = some bytes) (args : Admissible p ns)
    (safe : Safe p.code (initial p ns)) :
    ∃ t, ∃ b : Boundaries p.code, start bytes runName (ns.map raw) = some t ∧
      b.cut t (initial p ns) ∧
      (∀ u, Path Step t (rank t+1) u →
        ∃ k j, Path (edge p.code) (initial p ns) (k+1) j ∧ b.aligned u j) ∧
      ∀ o, Eventually (must (edge p.code)) (fun j => sourceOut j o) (initial p ns) →
        Eventually (must Step) (fun u => targetOut u o) t := by
  obtain ⟨m,t,_,ok,init,rel⟩ := launch h args
  let b := boundaries ok (source_local safe)
  have cut : b.cut t (initial p ns) := ⟨.start,rel⟩
  exact ⟨t,b,init,cut,fun _ => b.progress cut,fun _ => b.exact_result cut⟩

theorem total_safe (run : Eventually (must (edge code)) (fun j => sourceOut j o) i) :
    Safe code i := by
  have suffix {j} (visit : Reachable code i j) :
      Eventually (must (edge code)) (fun j => sourceOut j o) j := by
    induction visit with
    | start => exact run
    | step _ move ih =>
      cases ih with
      | done _ out => exact False.elim (source_final out move)
      | step _ _ h tail => exact tail _ (h.2 _ move)
  intro s e w visit
  cases suffix visit with
  | done _ out => exact ⟨o,out⟩
  | step _ _ h _ =>
    obtain ⟨_,r,_⟩ := h.1
    exact nomatch r

-- This statement also applies to programs with no terminating run.
-- The rank bound restarts at every aligned pair, including in a callee.
theorem nonstuttering (h : emit p = some bytes) (args : Admissible p ns)
    (safe : Safe p.code (initial p ns)) :
    ∃ t, ∃ b : Boundaries p.code, start bytes runName (ns.map raw) = some t ∧
      b.aligned t (initial p ns) ∧
      ∀ u j, b.aligned u j →
        ((∃ o, sourceOut j o ∧ targetOut u o) ∨ ∃ u', Step u u') ∧
        ∀ z, Path Step u (rank u+1) z →
          ∃ n k, Path (edge p.code) j (n+1) k ∧ b.aligned z k := by
  obtain ⟨t,b,init,cut,_⟩ := refinement h args safe
  refine ⟨t,b,init,.inl cut,?_⟩
  intro u j rel
  refine ⟨?_,fun _ => Ground.progress b.bridge rel⟩
  rcases b.casesAt rel with done|⟨_,_,_,seg,_⟩
  · exact .inl done
  · exact .inr (segment_live seg)

theorem preserve (h : emit p = some bytes) (args : Admissible p ns)
    (run : Eventually (must (edge p.code)) (fun j => sourceOut j o) (initial p ns)) :
    ∃ t, start bytes runName (ns.map raw) = some t ∧
      Eventually (must Step) (fun u => targetOut u o) t := by
  obtain ⟨t,_,init,_,_,transfer⟩ := refinement h args (total_safe run)
  exact ⟨t,init,transfer o run⟩

def observes (e : BIR.Generic.Exit) (o : Answer) :=
  ∀ s w, sourceOut (.stop s e,w) o

theorem execution_total {e : BIR.Generic.Exit} (run : Execution code i e) (out : observes e o) :
    Eventually (must (edge code)) (fun j => sourceOut j o) i := by
  induction run with
  | done => exact .done _ (out _ _)
  | @tick s w c mem _ tick _ ih =>
    refine .step _ (fun j => j = (c,{w with memory := mem})) ⟨?_,?_⟩ (fun _ eq => eq.symm ▸ ih out)
    · unfold edge BIR.Generic.Step; rw [tick]; exact ⟨_,(),rfl⟩
    · intro j step
      unfold edge BIR.Generic.Step at step
      rw [tick] at step
      obtain ⟨_,rfl⟩ := step; rfl

theorem returned {n : Nat} (h : emit p = some bytes) (args : Admissible p ns)
    (run : Execution p.code (initial p ns) (.returned (.word n))) :
    ∃ t, start bytes runName (ns.map raw) = some t ∧
      Eventually (must Step) (fun u => n < 2^64 ∧ u.control = .returned [raw n]) t :=
  preserve (o := .returned n) h args (execution_total run (fun _ _ => rfl))

theorem trapped {k : Nat} {origin : BIR.Origin} {caller : Option Nat}
    (h : emit p = some bytes) (args : Admissible p ns)
    (run : Execution p.code (initial p ns) (.trap k origin caller)) :
    ∃ t, start bytes runName (ns.map raw) = some t ∧
      Eventually (must Step) (fun u => ∃ a f, u.trapOK 0 ⟨k,a,f⟩ = true) t :=
  preserve (o := .trap k) h args (execution_total run (fun _ _ => rfl))

def compile (source : Bytes) := (readProgram source).bind emit

theorem compiled (ok : compile source = some bytes) :
    ∃ image p m, BIR.Generic.V31.decodeModule source = some image ∧
      readProgram source = some p ∧ p.entry = image.entry ∧ p.code = image.image.code ∧
      emit p = some bytes ∧ p.build = some m ∧ encode m = some bytes ∧
      decode bytes = some m ∧ m.validated = true := by
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m,built,enc,dec,valid,_⟩ := emitted h
  obtain ⟨image,decoded,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨image,_,m,decoded,read,rfl,rfl,h,built,enc,dec,valid⟩

end Oath.Wasm.Structural
