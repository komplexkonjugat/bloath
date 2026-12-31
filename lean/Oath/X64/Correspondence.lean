import Oath.X64.Activation

/- A local translation check and its lifting to the two unmodified step
   relations. Only the monitor has a stack of snapshots and a countdown.
   The target of the ranked link is Machine itself. -/
namespace Oath.X64.Structural
open Oath.BIR.Generic (Config)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

structure Cursor where
  machine : Machine
  source : Config
  frames : Frames
  left : Nat

def Image.sync (e : Image) (bound : Nat) (c : Cursor) : Option (Config × Nat) := do
  match e.site c.machine.core.pc with
  | none => guard (0 < c.left); return (c.source,c.left-1)
  | some k =>
    guard (cut e c.machine c.frames.stack c.source k)
    return (← sourceStep e.program c.source,bound)

def Image.advance (e : Image) (bound : Nat) (c : Cursor) : Option Cursor := do
  guard (c.machine.core.pc ≠ e.stop)
  let (i,n) ← e.sync bound c
  let m ← exactStep c.machine
  let stack ← frames e c.frames c.machine m
  return ⟨m,i,stack,n⟩

def Image.Edge (e : Image) (bound : Nat) (c d : Cursor) :=
  e.advance bound c = some d

-- This relation stops exactly at the external return PC. It does not
-- consult the source, restrict machine replies or exclude stuck states.
def Image.Step (e : Image) (m out : Machine) :=
  m.core.pc ≠ e.stop ∧ Machine.Step m out

variable {e : Image} {c d : Cursor} {bound : Nat}

theorem transition (ok : e.Edge bound c d) :
    must e.Step c.machine (· = d.machine) ∧ exactStep c.machine = some d.machine ∧
    frames e c.frames c.machine d.machine = some d.frames ∧
    ((e.site c.machine.core.pc = none ∧ d.source = c.source ∧ d.left < c.left) ∨
      ∃ k, e.site c.machine.core.pc = some k ∧
        cut e c.machine c.frames.stack c.source k = true ∧
        must (Source e.program) c.source (· = d.source) ∧ d.left = bound ∧
        sourceStep e.program c.source = some d.source) := by
  simp only [Image.Edge,Image.advance,guard] at ok
  split at ok
  · next live =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨i,n⟩,sync,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,move,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,stack,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨⟨_,edge⟩,all⟩ := instruction move
    refine ⟨⟨⟨_,live,edge⟩,fun y step => all y step.2⟩,move,stack,?_⟩
    simp only [Image.sync,guard] at sync
    split at sync
    · next no =>
      split at sync
      · next pos => cases sync; exact .inl ⟨no,rfl,Nat.sub_lt pos Nat.zero_lt_one⟩
      · contradiction
    · next k point =>
      split at sync
      · next matchAt =>
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp sync
        obtain ⟨_,step,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact .inr ⟨k,point,matchAt,tick step,rfl,step⟩
      · contradiction
  · contradiction

-- A single local obligation. The bound is per interval between sites,
-- independent of the number of loop iterations or recursive invocations.
def Image.Ready (e : Image) (bound : Nat) (c : Cursor) :=
  c.left ≤ bound ∧ ((∃ r, finish e c.frames c.machine c.source = some r) ∨
    ∃ d, e.Edge bound c d)

def Image.Safe (e : Image) (bound : Nat) (c : Cursor) :=
  ∀ n d, Path (e.Edge bound) c n d → e.Ready bound d

theorem invariant {inv : Cursor → Prop} (start : inv c)
    (localCheck : ∀ x, inv x → e.Ready bound x)
    (preserve : ∀ x y, inv x → e.Edge bound x y → inv y) :
    e.Safe bound c := by
  intro n d path
  apply localCheck
  induction path with
  | nil => exact start
  | more _ step ih => exact preserve _ _ ih step

theorem Image.Safe.here (safe : e.Safe bound c) : e.Ready bound c :=
  safe 0 _ .nil

theorem Image.Safe.after (safe : e.Safe bound c) (step : e.Edge bound c d) :
    e.Safe bound d :=
  fun _ _ path => safe _ _ (Ground.join (.more .nil step) path)

-- Count silent instructions to the next cut or the external return.
-- Recompute the rank from actual machine execution. No instrumentation
-- and no projected BIR state are needed on the target side.
def Image.distance (e : Image) : Nat → Machine → Nat
  | 0,_ => 0
  | fuel+1,m =>
    if m.core.pc = e.stop ∨ (e.site m.core.pc).isSome then 0
    else match exactStep m with
      | some t => e.distance fuel t + 1
      | none => 0

theorem distance_stable (safe : e.Safe bound c) (a : c.left ≤ x) (b : c.left ≤ y) :
    e.distance x c.machine = e.distance y c.machine := by
  suffices ∀ z c, e.Safe bound c → c.left < z → ∀ x y, c.left ≤ x → c.left ≤ y →
      e.distance x c.machine = e.distance y c.machine from
    this _ c safe (Nat.lt_succ_self _) x y a b
  clear safe a b
  intro z
  induction z with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ z ih =>
    intro cur good lt x y lo hi
    by_cases atCut : cur.machine.core.pc = e.stop ∨ (e.site cur.machine.core.pc).isSome
    · cases x <;> cases y <;> simp only [Image.distance,ite_eq_left atCut]
    rcases good.here.2 with ⟨r,stop⟩ | ⟨next,edge⟩
    · obtain ⟨eq,h⟩ := finished stop
      exact False.elim (atCut (.inl (eq.symm ▸ h.pc)))
    obtain ⟨_,move,_,silent|⟨k,hit,_⟩⟩ := transition edge
    · have drop := silent.2.2
      have lower := Nat.lt_of_lt_of_le drop lo
      have upper := Nat.lt_of_lt_of_le drop hi
      cases x with
      | zero => exact False.elim (Nat.not_lt_zero _ lower)
      | succ x =>
        cases y with
        | zero => exact False.elim (Nat.not_lt_zero _ upper)
        | succ y =>
          simp only [Image.distance,ite_eq_right atCut,move]
          rw [ih next (good.after edge) (Nat.lt_of_lt_of_le drop (Nat.le_of_lt_succ lt))
            x y (Nat.le_of_lt_succ lower) (Nat.le_of_lt_succ upper)]
    · exact False.elim (atCut (.inr (Option.isSome_iff_exists.mpr ⟨k,hit⟩)))

theorem rank_drop (safe : e.Safe bound c) (edge : e.Edge bound c d)
    (silent : e.site c.machine.core.pc = none) :
    e.distance bound d.machine < e.distance bound c.machine := by
  obtain ⟨⟨⟨_,live,_⟩,_⟩,move,_,h⟩ := transition edge
  rcases h with ⟨_,_,lt⟩ | ⟨_,hit,_⟩
  · have le := Nat.lt_of_lt_of_le lt safe.here.1
    cases bound with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ n =>
      have eq := distance_stable (safe.after edge) (Nat.le_of_lt le) (Nat.le_of_lt_succ le)
      rw [eq,Image.distance,ite_eq_right (not_or.mpr
        ⟨live,by rw [silent]; exact Bool.false_ne_true⟩),move]
      exact Nat.lt_succ_self _
  · rw [hit] at silent; contradiction

def Image.related (e : Image) (bound : Nat) (m : Machine) (i : Config) :=
  ∃ c, e.Safe bound c ∧ c.machine = m ∧ c.source = i

theorem enabled (safe : e.Safe bound c) (live : c.machine.core.pc ≠ e.stop) :
    ∃ d, e.Edge bound c d := by
  rcases safe.here.2 with ⟨r,stop⟩ | more
  · obtain ⟨eq,h⟩ := finished stop
    exact False.elim (live (by rw [← eq]; exact h.pc))
  · exact more

theorem simulate (safe : e.Safe bound c) (target : e.Step c.machine out) :
    ∃ d, e.Edge bound c d ∧ e.Safe bound d ∧ d.machine = out ∧
      ((d.source = c.source ∧ e.distance bound out < e.distance bound c.machine) ∨
        Source e.program c.source d.source) := by
  obtain ⟨d,edge⟩ := enabled safe target.1
  obtain ⟨all,_,_,cases⟩ := transition edge
  have eq := all.2 _ target
  subst out
  refine ⟨_,edge,safe.after edge,rfl,?_⟩
  rcases cases with ⟨no,eq,_⟩ | ⟨_,_,_,next,_⟩
  · exact .inl ⟨eq,rank_drop safe edge no⟩
  · obtain ⟨j,h⟩ := next.1
    exact .inr (next.2 j h ▸ h)

def Image.link (e : Image) (bound : Nat) : Ground.Link e.Step (Source e.program) where
  rel := e.related bound
  rank m _ := e.distance bound m
  next := by
    rintro _ _ _ ⟨c,safe,rfl,rfl⟩ step
    obtain ⟨d,_,ok,eq,h⟩ := simulate safe step
    rcases h with ⟨same,drop⟩ | move
    · exact ⟨0,c.source,.nil,⟨d,ok,eq,same⟩,fun _ => drop⟩
    · exact ⟨1,d.source,.more .nil move,⟨d,ok,eq,rfl⟩,fun z => False.elim (Nat.succ_ne_zero _ z)⟩

theorem progress (safe : e.Safe bound c)
    (path : Path e.Step c.machine (e.distance bound c.machine+1) out) :
    ∃ n j, Path (Source e.program) c.source (n+1) j ∧ e.related bound out j :=
  Ground.progress (e.link bound) (s := c.source) ⟨c,safe,rfl,rfl⟩ path

end Oath.X64.Structural
