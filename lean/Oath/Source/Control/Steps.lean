import Oath.Source.Control.Correspondence

/- A source step accounts for a nonempty finite segment of the actual
   Wide relation. Every edge in that segment is enabled and unique.
   The proof tracks the original world through arbitrarily many calls. -/
namespace Oath.Source.Control
open Scalar (Value Inputs Store Facts Holds)
open BIR.Generic (Code World Config Memory Values Datum Exit Wide execute fetch point word tick_iff)
set_option backward.match.sparseCases false

def depth (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => (depth m n).enter

theorem restored (m : Memory) (n) : (depth m n).unwind = m.unwind := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [depth,← ih]
    generalize depth m n = u
    cases u with
    | mk _ _ callers => cases callers <;> rfl

def world (w : World) (ss : Saved) : World := {w with memory := depth w.memory ss.length}

def machine (d : Definition) (s : Store) (vs : Values) (ss : Saved) : BIR.Generic.State :=
  ⟨d.id,frame s vs,ss⟩

def config (w : World) (d : Definition) (s : Store) (vs : Values) (ss : Saved) : Config :=
  (.run (machine d s vs ss),world w ss)

theorem Fits.word (h : Fits x s vs) (read : s.get (.reg r) = some v) (d ss) :
    word (machine d s vs ss) r = some (v.eval x) := by
  rw [BIR.Generic.word,show (machine d s vs ss).frame.get = vs from rfl,h read]; rfl

def located (q : Context) (fn : Symbol) (id : Nat) :=
  ∃ l, q.layouts.lookup fn = some l ∧ l.layout.entry = id

-- A denied invocation has no reported origin. A nested requires
-- failure reports the caller's origin. In both cases also preserve
-- the failing instruction's origin at the physical stopping point.
def Post (q : Context) (w : World) (o : Outcome) (j : Config) : Prop :=
  ∃ st e, j = (.stop st e,{w with memory := w.memory.unwind}) ∧
    match o with
    | .returned n => e = .returned (.word n) ∧ st.saved = []
    | .denied origin => e = .denied ∧ st.saved = [] ∧ w.mode = .contract ∧
        ∃ i, fetch q.code (point st) = some i ∧ i.origin = some origin ∧ i.action = .trap 4
    | .trap k fn origin blame =>
      located q fn st.id ∧ (∃ i, fetch q.code (point st) = some i ∧ i.origin = some origin) ∧
      match blame with
      | none => e = .trap k (some origin)
      | some (caller,site) => k = 4 ∧ ∃ c rest,
          st.saved = c::rest ∧ located q caller c.id ∧ e = .trap 4 (some site) (some c.id) ∧
          ∃ i, fetch q.code ⟨c.id,c.frame.block,c.frame.pc⟩ = some i ∧ i.origin = some site

inductive Related (q : Context) (w : World) : State → Config → Prop where
  | live {d : Definition} {hs s vs x facts cs ss t} :
      Admitted q d → Bound q d hs → Fits x s vs → Holds x facts →
      Stack q d.f.result cs ss → Checked q d hs s facts t →
      Related q w (.run d.fn x (loops hs) cs t) (config w d s vs ss)
  | done {o j} : Post q w o j → Related q w (.stop o) j

-- This total function is used only to exhibit an infinite path without
-- a choice principle. Hop certifies that its value really is a Wide edge.
def advance (p : Code) (j : Config) : Config :=
  match j with
  | (.stop ..,_) => j
  | (.run st,w) =>
    match fetch p (point st) with
    | none => j
    | some i =>
      match execute p w.mode st w.memory i with
      | .tick c m => (c,{w with memory := m})
      | _ => j

structure Hop (p : Code) (i j : Config) : Prop where
  edge : Wide p i j
  unique : ∀ {u}, Wide p i u → u = j
  value : advance p i = j

theorem tick (hit : fetch p (point st) = some i) (ordinary : i.action.floating = false)
    (exec : execute p w.mode st w.memory i = .tick c m) :
    Hop p (.run st,w) (c,{w with memory := m}) := by
  exact ⟨.canonical ((tick_iff hit w exec).mpr rfl),
    fun e => (tick_iff hit w exec).mp (Wide.ordinary hit ordinary e),
    by simp only [advance,hit,exec]⟩

inductive Segment (p : Code) : Config → Config → Prop where
  | one : Hop p i j → Segment p i j
  | more : Hop p i k → Segment p k j → Segment p i j

def Progress (q : Context) (w : World) (a : State) (i : Config) :=
  ∃ b j, Edge q.db w.mode a b ∧ Segment q.code i j ∧ Related q w b j

theorem Progress.before (hop : Hop q.code i k) (p : Progress q w a k) : Progress q w a i := by
  obtain ⟨b,j,e,seg,r⟩ := p
  exact ⟨b,j,e,.more hop seg,r⟩

def Sound (q : Context) (w : World) (d : Definition) (hs : Heads) (x : Inputs)
    (cs : List Caller) (ss : Saved) (go : Go) :=
  ∀ {s vs facts t forks}, Fits x s vs → Holds x facts → go forks hs s facts t = true →
    Progress q w (.run d.fn x (loops hs) cs t) (config w d s vs ss)

theorem jump_sound (ih : Sound q w d hs x cs ss (walk q d k))
    (a : Admitted q d) (heads : Bound q d hs)
    (stack : Stack q d.f.result cs ss) (h : Fits x s vs) (factsOk : Holds x facts)
    (hop : Hop q.code (config w d s vs ss) (config w d (s.goto j) vs ss))
    (ok : jump q d (walk q d k) forks hs s facts t j = true) :
    Progress q w (.run d.fn x (loops hs) cs t) (config w d s vs ss) := by
  cases t with
  | loop label names args body =>
    simp only [jump] at ok
    split at ok
    · exact .before hop (ih (h.jump _) factsOk ok)
    split at ok <;> try contradiction
    next pins _ =>
      obtain ⟨aligned,pass⟩ := Bool.and_eq_true_iff.mp ok
      let head := Header.mk label j pins (body ())
      have checked : Checked q d (head::hs) (headerStore head) [] head.body := ⟨_,_,pass⟩
      exact ⟨_,_,rfl,.one hop,.live (s := headerStore head) (facts := []) a (.cons heads checked) (h.transfer aligned j)
        (fun _ _ m => nomatch m) stack checked⟩
  | again label args =>
    simp only [jump] at ok
    split at ok <;> try contradiction
    next head rest found =>
      split at ok
      · next eq =>
        subst j
        obtain ⟨bound,checked⟩ := heads.reenter found
        refine ⟨_,_,?_,.one hop,.live (s := headerStore head) (facts := []) (x := substitute x args)
          a bound (h.transfer ok head.block)
          (fun _ _ m => nomatch m) stack checked⟩
        rw [Edge,step,rewind_sound found]; rfl
      · exact .before hop (ih (h.jump _) factsOk ok)
  | _ => exact .before hop (ih (h.jump _) factsOk ok)

end Oath.Source.Control
