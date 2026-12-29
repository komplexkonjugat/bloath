import Oath.Wasm.Heap.Launch

/- Forward simulation of the open entry. A resource failure has to be
   witnessed by a zero decision on a reached request. The source machine
   has no such exit, so exact correspondence additionally requires funding
   those requests. Neither theorem assumes a target execution bound. -/
namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR.Generic (Config Execution Reachable)
open Oath.Ground (Eventually must Path)
set_option backward.match.sparseCases false

def Funded (host : Service) (start : State) :=
  ∀ c r ls tail q, Chain host start (callSite c r ls tail q) → q.valid → host q ≠ some 0

variable {host : Service} {p : Program} {g : Image} {bs source : Bytes}
  {mem : Memory} {ns : List Nat} {s t u : State} {i j : Config} {o : Answer}
  {e : BIR.Generic.Exit}

theorem unique_owner {c : Site} {ls : Locals} {d : Map} {values : BIR.Generic.Values}
    {x y : BIR.Loc} {v v' : Vec} (live : Live d c ls mem values)
    (a : d.get x = some (.vec v)) (b : d.get y = some (.vec v')) : x = y :=
  Option.some.inj ((live.vec a).1.symm.trans (live.vec b).1)

theorem moved {d : Map} {x y : BIR.Loc} {v : Vec} {q : Line} {take : Bool}
    (owner : d.owner = some x) (get : d.get x = some (.vec v))
    (low : lower d (.copy y x take) = some q) :
    take = true ∧ ∃ after, q.after = some after ∧ after.owner = some y ∧
      after.get y = some (.vec v) ∧ after.get x = none := by
  obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp low
  cases Option.some.inj (hit.symm.trans get)
  obtain ⟨⟨free,move⟩,eq⟩ := guarded rest
  cases eq
  have ne : x ≠ y := fun eq => free (eq ▸ owner)
  have yes : take = true := move rfl
  subst take
  exact ⟨rfl,_,rfl,rfl,by simp [Map.put],by simp [Map.put,Map.erase,ne]⟩

theorem dropped {d : Map} {slot : Nat} {v : Vec} (owner : d.owner = some (.slot slot))
    (get : d.vec slot = some v) :
    ∃ after, lower d (.drop slot) = some (call after (freeArgs v) 2 (set d.top)) ∧
      after.owner = none ∧ after.get (.slot slot) = none ∧ after.vec slot = none := by
  have hit : (d.erase (.slot slot)).bump.get (.slot slot) = none := by
    simp [Map.bump,Map.erase]
  refine ⟨(d.erase (.slot slot)).bump,?_,?_,hit,?_⟩
  · change dropSlot d slot = _
    unfold dropSlot
    rw [Map.vector get]; rfl
  · simp [Map.bump,Map.erase,owner]
  · unfold Map.vec
    rw [hit]; rfl

theorem Chain.path (h : Chain host t u) : ∃ n, Path (Step host) t (n+1) u := by
  induction h with
  | one step => exact ⟨0,.more .nil step⟩
  | join _ _ first last =>
    obtain ⟨n,a⟩ := first
    obtain ⟨m,b⟩ := last
    exact ⟨n+1+m,Ground.join (n := n+1) (m := m+1) a b⟩

theorem Denied.extend (h : Denied host t u) (prefixPath : s = t ∨ Chain host s t) :
    Denied host s u := by
  obtain ⟨fail,c,r,ls,tail,q,path,rest⟩ := h
  refine ⟨fail,c,r,ls,tail,q,?_,rest⟩
  rcases prefixPath with rfl|a
  · exact path
  · exact .join a path

theorem Funded.granted (h : Funded host t) : ¬Denied host t u := by
  rintro ⟨_,c,r,ls,tail,q,path,ok,zero,_⟩
  exact h c r ls tail q path ok zero

theorem Final.out (h : Final p mem t j) (src : sourceOut j o) : targetOut t o := by
  cases h with
  | word _ _ _ out =>
    cases o <;> try contradiction
    cases src; exact out
  | trap _ trap _ _ _ =>
    cases o <;> try contradiction
    cases src; exact ⟨_,_,trap⟩

-- A successful return writes only the literal and heap arenas. Even a
-- trap leaves the caller's `[16,65536)` and the stack pages intact.
theorem Final.protected (h : Final p mem t j) :
    ∃ m, t.store.memory = some m ∧ ∀ x, (16 ≤ x ∧ x < literals) ∨ heapStop ≤ x →
      m.read x = mem.read x := by
  cases h with
  | word hit patch =>
    exact ⟨_,hit,fun _ miss => patch.outside _ (miss.imp And.right id)⟩
  | trap _ _ hit patch trap =>
    refine ⟨_,hit,fun x miss => ?_⟩
    have high : 16 ≤ x := miss.elim And.left (Nat.le_trans (by decide))
    exact (trap.outside _ (.inr high)).trans (patch.outside _ (miss.imp And.right id))

theorem preserve (contract : Contract host) (safe : Safe p.code i)
    (start : Matches p mem t i)
    (run : Eventually (must (edge p.code)) (fun k => sourceOut k o) i) :
    Eventually (must (Step host)) (fun u => Denied host t u ∨
      ∃ j, Reachable p.code i j ∧ sourceOut j o ∧ Final p mem u j) t := by
  let goal := fun u => Denied host t u ∨ ∃ j, Reachable p.code i j ∧ sourceOut j o ∧ Final p mem u j
  suffices ∀ j, Eventually (must (edge p.code)) (fun k => sourceOut k o) j →
      ∀ u, (t = u ∨ Chain host t u) → Reachable p.code i j → Matches p mem u j →
        Eventually (must (Step host)) goal u from this _ run t (.inl rfl) .start start
  intro j total
  induction total with
  | done j out =>
    rintro u _ visit (final|⟨_,_,rfl,_⟩)
    · exact .done _ (.inr ⟨_,visit,out,final⟩)
    · cases o <;> contradiction
  | step j post move _ ih =>
    rintro u prior visit (final|⟨s,w,rfl,live⟩)
    · obtain ⟨_,reply,_⟩ := move.1
      cases final <;> exact nomatch reply
    obtain ⟨v,path,fail|⟨k,step,matched⟩⟩ := advance contract safe visit live
    · exact path.follow (.done _ (.inl (fail.extend prior)))
    · exact path.follow (ih k (move.2 _ step) v (.inr (prior.elim (fun eq => eq.symm ▸ path)
        (fun a => a.join path))) (.step visit step) matched)

theorem refinement (h : emit g = some bs) (args : Admissible g mem ns) (contract : Contract host)
    (safe : Safe g.p.code (Structural.initial g.p ns)) :
    ∃ t, startWith bs mem ns = some t ∧ Matches g.p mem t (Structural.initial g.p ns) ∧
      (∀ u j, Reachable g.p.code (Structural.initial g.p ns) j → Matches g.p mem u j →
        Final g.p mem u j ∨ Advances host g.p mem u j) ∧
      ∀ o, Eventually (must (edge g.p.code)) (fun k => sourceOut k o) (Structural.initial g.p ns) →
        Eventually (must (Step host)) (fun u => Denied host t u ∨
          ∃ j, Reachable g.p.code (Structural.initial g.p ns) j ∧ sourceOut j o ∧ Final g.p mem u j) t := by
  obtain ⟨t,init,start⟩ := launch h args
  refine ⟨t,init,start,?_,fun _ => preserve contract safe start⟩
  rintro u j visit (final|⟨_,_,rfl,live⟩)
  · exact .inl final
  · exact .inr (advance contract safe visit live)

theorem map_goal {goal next : State → Prop} (run : Eventually (must (Step host)) goal t)
    (f : ∀ u, goal u → next u) : Eventually (must (Step host)) next t := by
  induction run with
  | done u h => exact .done _ (f _ h)
  | step _ _ move _ ih => exact .step _ _ move ih

theorem execution (h : emit g = some bs) (args : Admissible g mem ns) (contract : Contract host)
    (run : Execution g.p.code (Structural.initial g.p ns) e) (out : observes e o) :
    ∃ t, startWith bs mem ns = some t ∧
      Eventually (must (Step host)) (fun u => Denied host t u ∨ targetOut u o) t := by
  obtain ⟨t,init,start⟩ := launch h args
  have total := execution_total run out
  refine ⟨t,init,map_goal (preserve contract (total_safe total) start total) ?_⟩
  rintro u (denied|⟨_,_,src,final⟩)
  · exact .inl denied
  · exact .inr (final.out src)

theorem exact_result (h : emit g = some bs) (args : Admissible g mem ns) (contract : Contract host)
    (init : startWith bs mem ns = some t) (funded : Funded host t)
    (run : Execution g.p.code (Structural.initial g.p ns) e) (out : observes e o) :
    Eventually (must (Step host)) (fun u => targetOut u o) t := by
  obtain ⟨_,hit,total⟩ := execution h args contract run out
  cases Option.some.inj (hit.symm.trans init)
  exact map_goal total (fun _ result => result.resolve_left funded.granted)

theorem correspondence (read : readProgram source = some g) (built : compile source = some bs)
    (args : Admissible g mem ns) (contract : Contract host) :
    ∃ m target t, BIR.Generic.V31.decodeModule source = some m ∧
      g.p.entry = m.entry ∧ g.p.code = m.image.code ∧
      encode target = some bs ∧ decode bs = some target ∧ target.validated ∧
      startWith bs mem ns = some t ∧
      ∀ e o, Execution m.image.code (Structural.initial g.p ns) e → observes e o →
        Eventually (must (Step host)) (fun u => Denied host t u ∨ targetOut u o) t ∧
        (Funded host t → Eventually (must (Step host)) (fun u => targetOut u o) t) := by
  obtain ⟨m,_,target,dec,reader,id,code,h,enc,decoded,valid⟩ := compiled built
  cases Option.some.inj (reader.symm.trans read)
  obtain ⟨t,init,_⟩ := launch h args
  refine ⟨m,target,t,dec,id,code,enc,decoded,valid,init,?_⟩
  rw [← code]
  intro e o run out
  obtain ⟨_,hit,total⟩ := execution h args contract run out
  cases Option.some.inj (hit.symm.trans init)
  exact ⟨total,fun funded => exact_result h args contract hit funded run out⟩

end Oath.Wasm.Structural.Heap
