import Oath.Wasm.LLVM.Sound
import Oath.Wasm.Progress

/- A segment commits at least one source instruction. Its interior
   consists of deterministic, typed target instructions. A backedge can
   reset the rank only when the corresponding source path is committed. -/
namespace Oath.Wasm.LLVM.Loops
open Ground (Path Link Steps)
open BIR.Generic (Code Config Wide)
set_option backward.match.sparseCases false

def advance (p : Code) : Config → Option Config
  | (.stop ..,_) => none
  | (.run s,w) =>
    match (BIR.Generic.dispatch p (.run s,w) : BIR.Generic.Packets.Op (.run s)) with
    | .tick c m => some (c,{w with memory := m})
    | _ => none

def Tick (p : Code) (i j : Config) := advance p i = some j

theorem tick_wide {p i j} (h : Tick p i j) : Wide p i j := by
  obtain ⟨c,w⟩ := i
  cases c with
  | stop => contradiction
  | run s =>
    rw [Tick,advance] at h
    cases eq : (BIR.Generic.dispatch p (.run s,w) : BIR.Generic.Packets.Op (.run s)) <;>
      rw [eq] at h <;> try contradiction
    cases h
    apply Wide.canonical
    unfold BIR.Generic.Step
    rw [eq]
    exact ⟨(),rfl⟩

theorem wide_path {p i j n} (h : Path (Tick p) i n j) : Path (Wide p) i n j := by
  induction h with
  | nil => exact .nil
  | more _ step ih => exact .more ih (tick_wide step)

-- A nonrecursive handler can add a suspended frame. Charge its body
-- against the call instruction. The verifier checks each actual drop.
def rank (limit : Nat) (s : State) :=
  match s.control with
  | .run f [] => (limit+1)*Structural.weight f
  | .run f (caller::_) => (limit+1)*Structural.weight caller + Structural.weight f
  | _ => 0

inductive Segment (limit : Nat) : State → State → Prop where
  | last : issue s = some (.tick t) → Segment limit s t
  | more : issue s = some (.tick u) → rank limit u < rank limit s →
      Segment limit u t → Segment limit s t

abbrev Rel := State → Config → Prop

def Visit (limit : Nat) (p : Code) (cut : Rel) (s : State) (i : Config) :=
  ∃ t j n, Segment limit s t ∧ Path (Tick p) i (n+1) j ∧ cut t j

structure Simulation (p : Code) (goal : Rel) where
  limit : Nat
  cut : Rel
  next : ∀ {s i}, cut s i → (s.stopped ∧ goal s i) ∨ Visit limit p cut s i

namespace Simulation
variable {p : Code} {goal : Rel} (a : Simulation p goal)

def link : Link Step (Tick p) where
  rel s i := (s.stopped ∧ goal s i) ∨ Visit a.limit p a.cut s i
  rank s _ := rank a.limit s
  next := by
    rintro s u i (⟨done,_⟩|⟨t,j,n,seg,path,cut⟩) e
    · exact False.elim (GroundProgress.stopped done e)
    cases seg with
    | last eq =>
      cases (Structural.tick_exact eq u).mp e
      exact ⟨_,j,path,a.next cut,fun h => nomatch h⟩
    | more eq drop tail =>
      cases (Structural.tick_exact eq u).mp e
      exact ⟨0,i,.nil,.inr ⟨t,j,n,tail,path,cut⟩,fun _ => drop⟩

theorem execution {s i t n} (init : a.cut s i) (path : Path Step s n t) (done : t.stopped) :
    ∃ k j, Path (Wide p) i k j ∧ goal t j := by
  obtain ⟨k,j,src,r,_⟩ := Ground.track a.link (a.next init) path
  rcases r with ⟨_,out⟩|⟨_,_,_,seg,_⟩
  · exact ⟨_,_,wide_path src,out⟩
  · cases seg with
    | last e | more e _ _ => exact False.elim (GroundProgress.stopped done ⟨_,e,.tick⟩)

theorem progress {s i t} (init : a.cut s i)
    (path : Path Step s (rank a.limit s+1) t) :
    ∃ k j, Path (Tick p) i (k+1) j ∧ a.link.rel t j :=
  Ground.progress a.link (a.next init) path

-- Finite prefixes alone would not select a coherent stream of replies.
-- All the source edges used here are ticks. Compute the unique next
-- state from dispatch and use the unbounded prefixes to justify it.
def Infinite (p : Code) (i : Config) := ∀ n, ∃ m j, n ≤ m ∧ Path (Tick p) i m j

theorem tail {i} (h : Infinite p i) : ∃ j, Tick p i j ∧ Infinite p j := by
  obtain ⟨_,_,pos,path⟩ := h 1
  rcases Ground.first path with ⟨z,_⟩|⟨j,_,e,_⟩
  · rw [z] at pos; contradiction
  refine ⟨j,e,?_⟩
  intro n
  obtain ⟨m,k,le,v⟩ := h (n+1)
  have suffix {r y} (q : Path (Tick p) i r y) : r = 0 ∨ ∃ l, r = l+1 ∧ Path (Tick p) j l y := by
    induction q with
    | nil => exact .inl rfl
    | more left hit ih =>
      right
      rcases ih with z|⟨l,rfl,w⟩
      · subst_vars
        cases left
        have eq := Option.some.inj (Eq.trans (Eq.symm e) hit)
        exact ⟨0,rfl,eq ▸ Ground.Path.nil⟩
      · exact ⟨_,rfl,.more w hit⟩
  rcases suffix v with rfl|⟨l,rfl,w⟩
  · exact False.elim (Nat.not_succ_le_zero _ le)
  exact ⟨_,_,Nat.le_of_succ_le_succ le,w⟩

def matchTick (p : Code) : Ground.Matcher Step (Wide p) (fun _ i => Infinite p i) (fun _ _ => 0) :=
  fun {_ _ i} h _ =>
    match eq : advance p i with
    | none => False.elim (by obtain ⟨_,e,_⟩ := tail h; unfold Tick at e; rw [eq] at e; contradiction)
    | some j => ⟨j,.more .nil (tick_wide eq),by
      obtain ⟨_,e,r⟩ := tail h
      cases Option.some.inj (Eq.trans (Eq.symm eq) e)
      exact ⟨r,fun z => nomatch z⟩⟩

theorem divergence {run : Nat → State} {i} (init : a.cut (run 0) i)
    (steps : ∀ n, Step (run n) (run (n+1))) :
    ∃ src : Nat → Config, src 0 = i ∧ ∀ n, Wide p (src n) (src (n+1)) := by
  have prefixPath (n r : Nat) : Path Step (run n) r (run (n+r)) := by
    induction r with
    | zero => exact .nil
    | succ r ih => exact .more ih (steps _)
  have inf : Infinite p i := by
    have grow (k : Nat) : ∃ n m j, k ≤ m ∧ Path (Tick p) i m j ∧ a.link.rel (run n) j := by
      induction k with
      | zero => exact ⟨0,0,i,Nat.zero_le _,.nil,a.next init⟩
      | succ k ih =>
        obtain ⟨n,m,j,le,path,r⟩ := ih
        obtain ⟨d,y,w,h⟩ := Ground.progress a.link r (prefixPath n _)
        exact ⟨_,_,_,Nat.succ_le_succ (Nat.le_trans le (Nat.le_add_right _ d)),Ground.join path w,h⟩
    intro k
    obtain ⟨_,_,_,le,path,_⟩ := grow k
    exact ⟨_,_,le,path⟩
  obtain ⟨src,_,start,edges,_⟩ := Ground.forever (a := Step) (b := Wide p)
    (Link.ofMatcher (matchTick p)) (matchTick p)
    (fun _ => ([] : List Unit)) (fun _ => []) (fun _ => rfl) run (s := i) inf steps
  exact ⟨_,start,edges⟩

end Simulation
end Oath.Wasm.LLVM.Loops
