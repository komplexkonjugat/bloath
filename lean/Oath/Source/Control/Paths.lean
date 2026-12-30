import Oath.Source.Control.Simulation

/- The validator depth counts instructions until a join or call.
   The following results have no bound on paths or stack depth. -/
namespace Oath.Source.Control
open BIR.Generic (World Code Config Wide)
open Ground (Eventually must)
set_option backward.match.sparseCases false

theorem Segment.path (seg : Segment p i j) :
    ∃ n, Ground.Path (Wide p) i (n+1) j := by
  induction seg with
  | one hop => exact ⟨0,.more .nil hop.edge⟩
  | more hop _ ih =>
    obtain ⟨n,rest⟩ := ih
    exact ⟨1+n,Ground.join (n := 1) (.more .nil hop.edge) rest⟩

theorem Segment.total (seg : Segment p i j) (endPoint : Eventually (must (Wide p)) goal j) :
    Eventually (must (Wide p)) goal i := by
  induction seg with
  | one hop =>
    exact .step _ _ ⟨⟨_,hop.edge⟩,fun _ e => e⟩ fun _ e => (hop.unique e).symm ▸ endPoint
  | more hop _ ih =>
    exact .step _ _ ⟨⟨_,hop.edge⟩,fun _ e => e⟩ fun _ e => (hop.unique e).symm ▸ ih endPoint

theorem match_edge (valid : validates q = true) (rel : Related q w a i)
    (edge : Edge q.db w.mode a b) : ∃ j, Segment q.code i j ∧ Related q w b j := by
  cases a with
  | stop => contradiction
  | run =>
    obtain ⟨_,_,e,seg,r⟩ := progress valid rel
    cases Option.some.inj (e.symm.trans edge)
    exact ⟨_,seg,r⟩

def link (valid : validates q = true) (w : World) :
    Ground.Link (Edge q.db w.mode) (Wide q.code) where
  rel := Related q w
  rank := fun _ _ => 0
  next rel edge := by
    obtain ⟨_,seg,r⟩ := match_edge valid rel edge
    obtain ⟨_,path⟩ := seg.path
    exact ⟨_,_,path,r,fun h => nomatch h⟩

theorem forward (valid : validates q = true) (rel : Related q w a i)
    (path : Ground.Path (Edge q.db w.mode) a n b) :
    ∃ m j, Ground.Path (Wide q.code) i m j ∧ Related q w b j := by
  obtain ⟨m,j,p,r,_⟩ := Ground.track (link valid w) rel path
  exact ⟨m,j,p,r⟩

theorem termination (valid : validates q = true) (rel : Related q w a i)
    (path : Ground.Path (Edge q.db w.mode) a n (.stop o)) :
    Eventually (must (Wide q.code)) (Post q w o) i := by
  suffices ∀ {b m}, Ground.Path (Edge q.db w.mode) a m b →
      (∀ j, Related q w b j → Eventually (must (Wide q.code)) (Post q w o) j) →
      Eventually (must (Wide q.code)) (Post q w o) i by
    apply this path
    intro j r
    cases r with | done h => exact .done _ h
  intro b m p
  induction p with
  | nil => exact fun last => last _ rel
  | more _ e ih =>
    intro last
    apply ih
    intro j r
    obtain ⟨_,seg,next⟩ := match_edge valid r e
    exact seg.total (last _ next)

-- A target prefix can end in the middle of a source step. In this
-- case the remaining suffix must lead to the same synchronized point.
def Covered (q : Context) (w : World) (a : State) (i : Config) :=
  ∃ n b, Ground.Path (Edge q.db w.mode) a n b ∧
    (Related q w b i ∨ ∃ j, Segment q.code i j ∧ Related q w b j)

theorem Segment.tail (seg : Segment q.code i j) (r : Related q w b j)
    (e : Wide q.code i k) : Related q w b k ∨ ∃ u, Segment q.code k u ∧ Related q w b u := by
  cases seg with
  | one hop => rw [hop.unique e]; exact .inl r
  | more hop rest => rw [hop.unique e]; exact .inr ⟨_,rest,r⟩

theorem cover (valid : validates q = true) (rel : Related q w a i)
    (path : Ground.Path (Wide q.code) i m j) : Covered q w a j := by
  induction path with
  | nil => exact ⟨0,a,.nil,.inl rel⟩
  | more _ e ih =>
    obtain ⟨n,b,p,r⟩ := ih
    rcases r with r|⟨_,seg,finish⟩
    · cases b with
      | run =>
        obtain ⟨_,_,edge,seg,finish⟩ := progress valid r
        exact ⟨_,_,.more p edge,seg.tail finish e⟩
      | stop =>
        cases r with
        | done h =>
          obtain ⟨_,_,rfl,_⟩ := h
          exact False.elim (Scalar.stopped e)
    · exact ⟨_,_,p,seg.tail finish e⟩

theorem every_stop (valid : validates q = true) (rel : Related q w a i)
    (path : Ground.Path (Wide q.code) i m (.stop st e,u)) :
    ∃ n o, Ground.Path (Edge q.db w.mode) a n (.stop o) ∧ Post q w o (.stop st e,u) := by
  obtain ⟨_,_,p,r⟩ := cover valid rel path
  rcases r with r|⟨_,seg,_⟩
  · cases r with | done h => exact ⟨_,_,p,h⟩
  · cases seg with
    | one hop | more hop _ => exact False.elim (Scalar.stopped hop.edge)

def Infinite {α : Type} (r : α → α → Prop) (i : α) : Prop :=
  ∃ run : Nat → α, run 0 = i ∧ ∀ n, r (run n) (run (n+1))

private theorem generate {α : Type} {r : α → α → Prop} {i : α} (next : α → α)
    (live : ∀ {n j}, Ground.Path r i n j → r j (next j)) : Infinite r i := by
  let run : Nat → α := Nat.rec i (fun _ x => next x)
  have reach (n : Nat) : Ground.Path r i n (run n) := by
    induction n with
    | zero => exact .nil
    | succ k ih => exact .more ih (live ih)
  exact ⟨run,rfl,fun n => live (reach n)⟩

def NoExit (q : Context) (w : World) (a : State) :=
  ∀ {n o}, Ground.Path (Edge q.db w.mode) a n (.stop o) → False

theorem divergent_runs (valid : validates q = true) (rel : Related q w a i)
    (never : NoExit q w a) : Infinite (Edge q.db w.mode) a ∧ Infinite (Wide q.code) i := by
  constructor
  · apply generate (fun s => (step q.db w.mode s).getD s)
    intro n b path
    cases b with
    | stop => exact False.elim (never path)
    | run =>
      obtain ⟨_,_,_,r⟩ := forward valid rel path
      obtain ⟨_,_,edge,_⟩ := progress valid r
      unfold Edge at edge ⊢
      rw [edge]; rfl
  · apply generate (advance q.code)
    intro m j path
    obtain ⟨n,b,p,r⟩ := cover valid rel path
    have seg : ∃ k, Segment q.code j k := by
      rcases r with r|⟨_,seg,_⟩
      · cases b with
        | stop => exact False.elim (never p)
        | run =>
          obtain ⟨_,_,_,seg,_⟩ := progress valid r
          exact ⟨_,seg⟩
      · exact ⟨_,seg⟩
    obtain ⟨_,s⟩ := seg
    cases s with
    | one hop | more hop _ => rw [hop.value]; exact hop.edge

private theorem finite_source (path : Ground.Path (Edge db mode) a n b) :
    Eventually (must (Edge db mode)) (· = b) a := by
  suffices ∀ {j k}, Ground.Path (Edge db mode) a k j →
      Eventually (must (Edge db mode)) (· = b) j →
      Eventually (must (Edge db mode)) (· = b) a from this path (.done _ rfl)
  intro j k p
  induction p with
  | nil => exact id
  | more _ e ih =>
    intro rest
    apply ih
    exact .step _ _ ⟨⟨_,e⟩,fun _ f => f⟩ fun _ f => (Option.some.inj (e.symm.trans f)) ▸ rest

private theorem exclusive {α : Type} {r : α → α → Prop} {goal : α → Prop} {i : α}
    (stop : ∀ {x y}, goal x → r x y → False)
    (finite : Eventually (must r) goal i) (inf : Infinite r i) : False := by
  induction finite with
  | done _ h =>
    obtain ⟨run,rfl,edges⟩ := inf
    exact stop h (edges 0)
  | step _ _ h _ ih =>
    obtain ⟨run,rfl,edges⟩ := inf
    exact ih _ (h.2 _ (edges 0)) ⟨fun n => run (n+1),rfl,fun n => edges (n+1)⟩

theorem divergence (valid : validates q = true) (rel : Related q w a i) :
    Infinite (Edge q.db w.mode) a ↔ Infinite (Wide q.code) i := by
  constructor
  · intro inf
    refine (divergent_runs valid rel ?_).2
    intro n o p
    exact exclusive (by rintro _ _ rfl e; contradiction) (finite_source p) inf
  · intro inf
    refine (divergent_runs valid rel ?_).1
    intro n o p
    exact exclusive (by rintro _ _ ⟨_,_,rfl,_⟩ e; exact Scalar.stopped e)
      (termination valid rel p) inf

end Oath.Source.Control
