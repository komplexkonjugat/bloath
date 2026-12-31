import Oath.Wasm.Emit
import Oath.Ground.Total

/- A segment contains one or more genuine typed steps. Only its last
   instruction may increase the remaining code size (a loop back edge or
   a call). Include suspended code, but never count the restart copy. -/
namespace Oath.Wasm.Structural
open Oath.BIR.Generic (Config Code)
set_option backward.match.sparseCases false

def weight (f : Frame) := f.code.length + (f.labels.map (·.after.length)).sum

def rank (s : State) : Nat :=
  match s.control with
  | .run f fs => weight f + (fs.map weight).sum
  | _ => 0

inductive Segment : State → State → Prop where
  | last : issue s = some (.tick t) → Segment s t
  | more : issue s = some (.tick u) → rank u < rank s → Segment u t → Segment s t

theorem tick_exact {s t : State} (h : issue s = some (.tick t)) (u : State) :
    Step s u ↔ u = t := by
  constructor
  · rintro ⟨p,hp,next⟩
    cases Option.some.inj (hp.symm.trans h)
    cases next
    rfl
  · rintro rfl
    exact ⟨_,h,.tick⟩

theorem segment_live {s t : State} (h : Segment s t) : ∃ u, Step s u := by
  cases h with
  | last e | more e _ _ => exact ⟨_,_,e,.tick⟩

def edge (p : Code) := BIR.Generic.Step (BIR.Generic.dispatch p)

inductive Answer where
  | returned (n : Nat)
  | trap (kind : Nat)
  deriving DecidableEq

def sourceOut (c : Config) (o : Answer) : Prop :=
  match c.1,o with
  | .stop _ (.returned (.word a)),.returned b => a = b
  | .stop _ (.trap a ..),.trap b => a = b
  | _,_ => False

def targetOut (s : State) : Answer → Prop
  | .returned n => n < 2^64 ∧ s.control = .returned [word .i64 n]
  | .trap k => ∃ o f, s.trapOK 0 ⟨k,o,f⟩ = true

theorem source_final {p : Code} {i j : Config} {o : Answer} (h : sourceOut i o) :
    ¬edge p i j := by
  obtain ⟨ctl,w⟩ := i
  cases ctl with
  | run => cases o <;> contradiction
  | stop => rintro ⟨r,_⟩; exact nomatch r

theorem target_final {s t : State} {o : Answer} (h : targetOut s o) : ¬Step s t := by
  cases o with
  | trap =>
    obtain ⟨_,_,ok⟩ := h
    exact poisoned_terminal (trap_record ok).1
  | returned =>
    obtain ⟨_,ret⟩ := h
    rintro ⟨p,ok,_⟩
    have d := (issued ok).2.1
    unfold dispatch at d
    split at d
    · contradiction
    · rw [ret] at d; contradiction

-- A boundary is a pair of machine states at a BIR instruction or at
-- final observation. Interior target steps defer the pending source edge.
structure Boundaries (p : Code) where
  cut : State → Config → Prop
  advance : ∀ {s i}, cut s i → (∃ o, sourceOut i o ∧ targetOut s o) ∨
    ∃ j t, edge p i j ∧ Segment s t ∧ cut t j

namespace Boundaries
variable {p : Code} (b : Boundaries p)

def aligned (s : State) (i : Config) :=
  b.cut s i ∨ ∃ j t, edge p i j ∧ Segment s t ∧ b.cut t j

theorem casesAt {s : State} {i : Config} (h : b.aligned s i) :
    (∃ o, sourceOut i o ∧ targetOut s o) ∨ ∃ j t, edge p i j ∧ Segment s t ∧ b.cut t j :=
  h.elim b.advance Or.inr

def bridge : Ground.Link Step (edge p) where
  rel := b.aligned
  rank s _ := rank s
  next := by
    intro s u i rel e
    rcases b.casesAt rel with ⟨o,_,out⟩ | ⟨j,t,src,seg,done⟩
    · exact False.elim (target_final out e)
    cases seg with
    | last eq =>
      cases (tick_exact eq u).mp e
      exact ⟨1,j,.more .nil src,.inl done,fun z => nomatch z⟩
    | more eq drop tail =>
      cases (tick_exact eq u).mp e
      exact ⟨0,i,.nil,.inr ⟨j,t,src,tail,done⟩,fun _ => drop⟩

theorem progress {s t : State} {i : Config} (h : b.cut s i)
    (path : Ground.Path Step s (rank s + 1) t) :
    ∃ k j, Ground.Path (edge p) i (k+1) j ∧ b.aligned t j :=
  Ground.progress b.bridge (.inl h) path

theorem exact_result {s : State} {i : Config} {o : Answer} (h : b.cut s i)
    (run : Ground.Eventually (Ground.must (edge p)) (fun j => sourceOut j o) i) :
    Ground.Eventually (Ground.must Step) (fun t => targetOut t o) s := by
  refine Ground.transfer b.bridge (fun j => sourceOut j o) _
    (fun h => source_final h) ?_ ?_ (.inl h) run
  · intro x j rel out
    rcases b.casesAt rel with ⟨other,src,tgt⟩ | ⟨_,_,e,_⟩
    · have eq : o = other := by
        unfold sourceOut at out src
        split at out <;> try contradiction
        all_goals
          rename_i eq
          rw [eq] at src
          cases other <;> first | contradiction | exact congrArg _ (out.symm.trans src)
      exact .done _ (eq.symm ▸ tgt)
    · exact False.elim (source_final out e)
  · rintro x j rel ⟨_,e⟩
    rcases b.casesAt rel with ⟨_,out,_⟩ | ⟨_,_,_,seg,_⟩
    · exact False.elim (source_final out e)
    · exact .inr (segment_live seg)

end Boundaries
end Oath.Wasm.Structural
