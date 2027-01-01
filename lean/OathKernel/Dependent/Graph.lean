import OathKernel.Dependent.Cuts
import OathKernel.Dependent.Modules

/- A checked vertex is consumed once per declaration, in the order of the
   relocated graph. All local proofs matter, even if the final frame never
   refers to an earlier one. No axiom, grant, or prior verdict is an input. -/
namespace OathKernel.Dependent
open GraphCheck
open Oath (Term Module Terms Graph)

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

variable {r : Registry} {E : Oath.Env}

def declaration (ok : r.OK) (v : PrefixOK E) (name : String) (visible : Bool) (A body : Term) :
    Oath.Run (PLift (Checks E body A)) := do
  match pos : r.net[E.length]? with
  | none => failure
  | some x =>
    let c ← obligations v A body
    discharge c name visible A body x (ok.2 _ x pos).good

def declarations (ok : r.OK) (slots : Slots) {E : Oath.Env} (v : PrefixOK E) :
    (ds : Module) → (ps : List Terms) → Oath.Checked (Derives slots E ds ps)
  | [],[] => pure ⟨E,.done⟩
  | [],_::_ => failure
  | d :: ds,ps => do
    Oath.tick
    match a : localTable slots E.length d.statement with
    | none => failure
    | some A =>
      match vis : d.definition with
      | some body =>
        match b : localTable slots E.length body with
        | none => failure
        | some t =>
          let c ← declaration ok v d.name true A t
          let rest ← declarations ok slots (E := E ++ [⟨A,t,true⟩]) (.extend v c.down) ds ps
          return ⟨rest.val,.defn vis a b c.down rest.property⟩
      | none =>
        match e : ps with
        | [] => failure
        | p::qs =>
          match b : localTable slots E.length p with
          | none => failure
          | some t =>
            let c ← declaration ok v d.name false A t
            let rest ← declarations ok slots (E := E ++ [⟨A,t,false⟩]) (.extend v c.down) ds qs
            return ⟨rest.val,by rw [e]; exact .thm vis a b c.down rest.property⟩

def blocks (ok : r.OK) (s : Layout) {E : Oath.Env} (v : PrefixOK E) :
    (g : Graph) → Oath.Checked (Linked s E g)
  | [] => if done : s.complete = true then pure ⟨E,.done done⟩ else failure
  | p::ps => do
    match ready : s.next p E.length with
    | none => failure
    | some (slots,u) =>
      let a ← declarations ok slots v p.spec p.proofs
      let z ← blocks ok u (a.property.valid v) ps
      return ⟨z.val,.part ready a.property z.property⟩

-- This meter bounds reconstruction independently of the proof graph's exact row/tick
-- receipt. The graph and individual tables retain their structural caps.
def interpret (g : Graph) (e : Evidence) (ok : e.reg.OK) :
    Oath.Run (PLift (GraphDerivable g)) := do
  if small : Dependent.bounded g = true then
    guard (e.plan.parts.map (fun p => (p.deps,p.frames.length)) =
      g.map (fun p => (p.deps,p.spec.length)))
    let a ← blocks ok {} .start g
    guard (a.val.length = e.reg.net.size)
    return ⟨small,a.val,a.property⟩
  failure

def replay (g : Graph) (budget : Nat) (pin proof : Bytes) :
    Option { e : Evidence // checkGraph budget pin proof = some e ∧
      e.residual = [] ∧ GraphDerivable g } := do
  match h : checkGraph budget pin proof with
  | none => none
  | some e =>
    if closed : e.residual = [] then
      let (d,_) ← (interpret g e (graph_sound h).2.1.valid.good.replay).run Graph.maxFuel
      return ⟨e,h,closed,d.down⟩
    none

theorem replay_sound {g : Graph} {pin proof : Bytes} {budget : Nat}
    (h : (replay g budget pin proof).isSome = true) :
    GraphDerivable g ∧ ∃ e, checkGraph budget pin proof = some e ∧
      e.residual = [] ∧ e.state.batch.ticks ≤ budget := by
  obtain ⟨⟨e,eq,closed,d⟩,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨d,e,eq,closed,(graph_sound eq).2.2.1⟩

end OathKernel.Dependent
