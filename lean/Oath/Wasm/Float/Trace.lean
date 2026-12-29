import Oath.Wasm.Float.Rows

/- A scalar conditional can end in two arms of pure transfers (including
   jumps to a common return). Resolve both references statically and use
   an integer select. No computation in either arm is speculated. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (Action Code Config Datum World Instruction Wide point fetch)
open Ground (Path Eventually must)
open Linear (Seq)
open Heap (Atom Known successor)
set_option backward.match.sparseCases false

def arm (p : Code) : Nat → BIR.Generic.Site → Map → Option Atom
  | 0,_,_ => none
  | fuel+1,k,d => do
    let row ← fetch p k
    match row.action with
    | .ret r => d.arg 64 r
    | a =>
      let next ← pass d a
      arm p fuel (successor k next.jump) next.map

structure Body where
  count : Nat
  code : Seq

def Returns (p : Code) (i : Config) (a : Nat) :=
  ∃ n j, Path (Wide p) i n j ∧ sourceOut j (.returned a)

def Terminates (p : Code) (i : Config) :=
  Eventually (must (Wide p)) (fun j => ∃ a, a < 2^64 ∧ sourceOut j (.returned a)) i

def Unique (p : Code) (i : Config) (a : Nat) :=
  Terminates p i ∧ ∀ z, Returns p i z ↔ z = a

variable {p : Code} {s u : BIR.Generic.State} {w : World} {row : Instruction}
  {d : Map} {c : Site} {ls : Locals} {a z fuel r y n : Nat} {x : Atom}

theorem first_return {α : Type} {pred : α → Prop} {out : α → Config}
    (step : ∀ j, Wide p (.run s,w) j ↔ ∃ i, pred i ∧ j = out i) :
    Returns p (.run s,w) z ↔ ∃ i, pred i ∧ Returns p (out i) z := by
  constructor
  · rintro ⟨_,j,path,stop⟩
    rcases Ground.first path with ⟨_,rfl⟩|⟨k,_,edge,tail⟩
    · contradiction
    · obtain ⟨i,hi,rfl⟩ := (step k).mp edge
      exact ⟨_,hi,_,_,tail,stop⟩
  · rintro ⟨i,hi,_,j,path,stop⟩
    exact ⟨_,j,Ground.join (.more .nil ((step _).mpr ⟨i,hi,rfl⟩)) path,stop⟩

theorem terminates_step {α : Type} {pred : α → Prop} {out : α → Config}
    (step : ∀ j, Wide p (.run s,w) j ↔ ∃ i, pred i ∧ j = out i)
    (enabled : ∃ i, pred i) (tail : ∀ i, pred i → Terminates p (out i)) :
    Terminates p (.run s,w) := by
  obtain ⟨i,h⟩ := enabled
  refine .step _ (Wide p (.run s,w)) ⟨⟨_,(step _).mpr ⟨_,h,rfl⟩⟩,fun _ e => e⟩ ?_
  intro j edge
  obtain ⟨k,hk,rfl⟩ := (step _).mp edge
  exact tail k hk

theorem Unique.before {j : Config} (step : ∀ i, Wide p (.run s,w) i ↔ i = j)
    (tail : Unique p j a) : Unique p (.run s,w) a := by
  have hit : ∀ i, Wide p (.run s,w) i ↔ ∃ _ : Unit, True ∧ i = j :=
    fun i => (step i).trans ⟨fun e => ⟨(),trivial,e⟩,fun ⟨_,_,e⟩ => e⟩
  refine ⟨terminates_step (out := fun _ => j) hit ⟨(),trivial⟩ (fun _ _ => tail.1),fun z => ?_⟩
  exact (first_return (out := fun _ => j) hit).trans
    ⟨fun ⟨_,_,h⟩ => (tail.2 _).mp h,fun eq => ⟨(),trivial,(tail.2 _).mpr eq⟩⟩

theorem returning (hit : fetch p (point s) = some row) (act : row.action = .ret r)
    (read : s.frame.get (.reg r) = some (.word a)) (small : a < 2^64)
    (root : s.saved = []) (w : World) : Unique p (.run s,w) a := by
  have step := BIR.Generic.top_return hit act read root w
  refine Unique.before (fun j => Iff.trans
    ⟨Wide.ordinary hit (by rw [act]; rfl),Wide.canonical⟩ (step j))
    ⟨.done _ ⟨a,small,rfl⟩,?_⟩
  intro z
  constructor
  · rintro ⟨_,j,path,stop⟩
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,_⟩
    · exact Eq.symm (show a = z from stop)
    · cases edge with
      | canonical edge => obtain ⟨reply,_⟩ := edge; exact nomatch reply
  · rintro rfl; exact ⟨0,_,.nil,rfl⟩

theorem arm_ok (h : Live d c ls s.frame.get) (root : s.saved = [])
    (ok : arm p fuel (point s) d = some x) (w : World) :
    ∃ a, Known c ls d.top x a ∧ Unique p (.run s,w) a := by
  induction fuel generalizing s d with
  | zero => contradiction
  | succ fuel ih =>
    rw [arm] at ok
    obtain ⟨row,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · next r act =>
      obtain ⟨a,read,rep⟩ := h.scalar rest
      exact ⟨_,rep.1,returning hit act read rep.2 root w⟩
    · obtain ⟨_,go,tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨top,u,step,pc,saved,live⟩ := pass_ok hit h go w
      rw [← pc] at tail
      obtain ⟨a,known,uniq⟩ := ih live (saved.trans root) tail
      rw [top] at known
      exact ⟨_,known,Unique.before step uniq⟩

theorem branch_ok {m z : Atom} (hit : fetch p (point s) = some row)
    (act : row.action = .branch r y n) (h : Live d c ls s.frame.get) (root : s.saved = [])
    (mask : d.arg 1 r = some m)
    (yes : arm p fuel (successor (point s) (some y)) d = some x)
    (no : arm p fuel (successor (point s) (some n)) d = some z) (w : World) :
    ∃ a, Unique p (.run s,w) a ∧ Exact c ls [] (select m x z) ls [raw a] := by
  obtain ⟨bit,read,v⟩ := h.arg mask
  obtain ⟨a,va,left⟩ := arm_ok (s := s.goto y) h root yes w
  obtain ⟨b,vb,right⟩ := arm_ok (s := s.goto n) h root no w
  refine ⟨_,?_,select_bits v.1 va vb v.2⟩
  have load := (BIR.Generic.operand_iff.mp read).1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ v.2) with rfl|rfl
  · exact Unique.before (ordinary hit (by rw [act]; rfl) (by simp [BIR.Generic.execute,act,load])) right
  · exact Unique.before (ordinary hit (by rw [act]; rfl) (by simp [BIR.Generic.execute,act,load])) left

end Oath.Wasm.Structural.Float
