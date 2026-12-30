import Oath.Source.Aggregate.Correspondence

namespace Oath.Source.Aggregate
open BIR.Generic (World fetch execute word enter finish terminalExit bufferView)
open Control (world tick)
set_option backward.match.sparseCases false

variable {q : Context} {w : World} {fn : Nat} {s : Store} {ss : Saved} {rs : Stack}
  {hs : Heads} {x : Inputs} {vs : BIR.Generic.Values} {fs : Facts} {b : State}
  {i : BIR.Generic.Instruction} {k : Nat}

theorem perform_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Holds x fs) (hit : fetch q.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) {op : Op} {r : Wiring} (row : i.action = r.action op)
    (origin : i.origin = some o) (read : (r.inputs op).map s.get = args.map some)
    (just : r.inferred = false ∨ justified fs op args = true)
    (next : walk q k fn hs (s.write (r.output op) (apply op args)) ss (remember fs op args) (tail ()) = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) (.perform o op args tail root)) b) :
    After q w b (config w fn s vs rs) := by
  obtain ⟨out,run,edge⟩ := Option.bind_eq_some_iff.mp edge
  have safe : r.inferred = true → ∀ j, out ≠ .error j := by
    rintro inf j rfl
    rcases just with off|ok
    · rw [off] at inf; contradiction
    · exact justified_sound facts ok j run
  have exec := operation (s := machine fn s vs rs) (fits.reads read) run safe row
    q.code w.mode (world w rs).memory
  cases out with
  | ok v =>
    cases edge
    rw [answer,← apply_eval run] at exec
    exact ⟨_,.one (tick (w := world w rs) hit plain exec),
      .live bound (fits.write _ _ none) stack (remember_sound facts run) next⟩
  | error j =>
    cases edge
    rw [answer,finish] at exec
    exact ⟨_,.one (tick (w := world w rs) hit plain exec),.done ⟨machine fn s vs rs,.trap j i.origin,
      by simp only [world,Control.restored],
      by rw [origin],rfl,i,hit,origin⟩⟩

theorem jump_sound (ih : Sound q w (walk q k)) (bound : Bound q hs) (fits : Fits x s vs)
    (stack : Suspended x ss rs) (facts : Holds x fs)
    (hop : Control.Hop q.code (config w fn s vs rs) (config w fn (s.goto j) vs rs))
    (ok : jump (walk q k) fn hs s ss fs t j = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  cases t with
  | loop label env body =>
    simp only [jump] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨sn,aligned⟩ := checks
      cases ss <;> try contradiction
      cases stack; cases edge
      let head := Header.mk fn label j (env.map Prod.fst) (carry env fs) (body ())
      exact ⟨_,.one hop,.live (hs := head::hs) (s := head.store) (.cons bound ok)
        (fits.transfer aligned j) .nil (facts.carry env) ok⟩
  | again label env =>
    simp only [jump] at ok
    split at ok <;> try contradiction
    next h rest found =>
      split at ok
      · next eq =>
        subst j
        simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,empty⟩,align⟩,keep⟩ := ok
        cases ss <;> try contradiction
        cases stack
        obtain ⟨back,heads,n,head⟩ := bound.reenter found
        simp only [Edge,step,back,List.map_nil,pure,Option.some.injEq] at edge
        subst b
        have valid : Holds (substitute x env) h.facts := fun f m => facts.carry env f (keep f m)
        exact ⟨_,.one hop,.live (hs := h::rest) (s := h.store) heads (fits.transfer align _)
          .nil valid head⟩
      · exact .before hop (ih bound (fits.jump j) stack facts ok edge)
  | _ => exact .before hop (ih bound (fits.jump j) stack facts ok edge)

theorem number_word (h : number v = some n) : v = .word n := by
  cases v <;> cases h; rfl

theorem branch_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Holds x fs) (hit : fetch q.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) (act : i.action = .branch c y n)
    (read : s.get (.reg c) = some v)
    (left : walk q k fn hs (s.goto y) ss (.test v::fs) (yes ()) = true)
    (right : walk q k fn hs (s.goto n) ss fs (no ()) = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) (.test v yes no)) b) :
    After q w b (config w fn s vs rs) := by
  obtain ⟨a,readWord,edge⟩ := Option.bind_eq_some_iff.mp edge
  have val := number_word readWord
  ·
    have get : word (machine fn s vs rs) c = some a := by
      simp only [word,machine,frame,fits read,val]; rfl
    split at edge
    · next e =>
      subst a; cases edge
      exact ⟨_,.one (tick (st := machine fn s vs rs) (w := world w rs)
        (c := .run ((machine fn s vs rs).goto y)) (m := (world w rs).memory) hit plain
        (by simp only [execute,act,get,ite_true])),.live bound (fits.jump _) stack (facts.add (f := .test v) val) left⟩
    · split at edge <;> try contradiction
      next e =>
        subst a; cases edge
        exact ⟨_,.one (tick (st := machine fn s vs rs) (w := world w rs)
          (c := .run ((machine fn s vs rs).goto n)) (m := (world w rs).memory) hit plain
          (by simp [execute,act,get])),.live bound (fits.jump _) stack facts right⟩

theorem dispatch_cases (arms : List (Nat × Nat)) (a z : Nat) (test : Option Nat → Nat → Bool)
    (all : (arms.all fun (t,j) => test (some t) j) = true) (other : test none z = true) :
    test (if (arms.map Prod.fst).any (fun j => a == j) then some a else none)
      ((arms.lookup a).getD z) = true := by
  induction arms with
  | nil => exact other
  | cons p arms ih =>
    obtain ⟨t,j⟩ := p
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp only [List.map_cons,List.any_cons,List.lookup]
    cases e : a == t with
    | true => cases Nat.eq_of_beq_eq_true e; exact all.1
    | false => exact ih all.2

theorem switch_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Holds x fs) (hit : fetch q.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) (act : i.action = .switch c arms z)
    (read : s.get (.reg c) = some v)
    (all : (arms.all fun (tag,j) => walk q k fn hs (s.goto j) ss fs (next (some tag))) = true)
    (fallback : walk q k fn hs (s.goto z) ss fs (next none) = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id)
      (.switch v (arms.map Prod.fst) next)) b) : After q w b (config w fn s vs rs) := by
  obtain ⟨a,readWord,edge⟩ := Option.bind_eq_some_iff.mp edge
  have val := number_word readWord
  ·
    cases edge
    have get : word (machine fn s vs rs) c = some a := by
      simp only [word,machine,frame,fits read,val]; rfl
    let j := (arms.lookup a).getD z
    refine ⟨_,.one (tick (st := machine fn s vs rs) (w := world w rs)
      (c := .run ((machine fn s vs rs).goto j)) (m := (world w rs).memory) hit plain
      (by simp only [execute,act,get,j])),.live (k := k) bound (fits.jump j) stack facts ?_⟩
    exact dispatch_cases arms a z (fun tag b => walk q k fn hs (s.goto b) ss fs (next tag)) all fallback

end Oath.Source.Aggregate
