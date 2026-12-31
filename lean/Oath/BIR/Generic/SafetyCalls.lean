import Oath.BIR.Generic.SafetyProducts
import Oath.BIR.Generic.Calls

/- A read-only summary checks an acyclic scalar body from fresh parameter
   ranges. On return the caller knows only the width. Intermediate states
   remain actual linked machine states, including nested continuations. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

structure Closure where
  code : Code
  entry : Nat
  readOnly : V31.Summaries

def callArgs (a : Abstract) : List Binding → Option (Loc → Cell)
  | [] => some (fun _ => none)
  | arg::args => do
    let .leaf (.word width) := arg.type | none
    guard (arg.path = [] ∧ width ≤ 64)
    let i ← a.get arg.src
    guard (i.hi < 2^width)
    let rest ← callArgs a args
    guard (rest (.slot arg.slot)).isNone
    return fun x => if x = .slot arg.slot then some (full ⟨width,false⟩) else rest x

def arguments (get : Loc → Cell) : Abstract := {get}

theorem callArgs_sound {get : Loc → Cell} (sat : Satisfies a s m) (ok : callArgs a args = some get) :
    ∃ vs, bindArgs s args = some vs ∧ (∀ x, get x = none → vs x = none) ∧
      ∀ x i, get x = some i → ∃ n, vs x = some (.word n) ∧ i.Mem n := by
  induction args generalizing get with
  | nil => cases ok; exact ⟨_,rfl,fun _ _ => rfl,fun _ _ bad => nomatch bad⟩
  | cons arg args ih =>
    rw [callArgs] at ok
    split at ok <;> try contradiction
    next width ty =>
      obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,read,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,small,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨more,tail,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,free,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨vs,bound,absent,live⟩ := ih tail
      have empty := absent _ (Option.isNone_iff_eq_none.mp (passed free))
      have val := sat.live _ _ read
      have lt := Nat.lt_of_le_of_lt val.2.2 (passed small)
      let n := raw m s arg.src
      refine ⟨fun x => if x = .slot arg.slot then some (.word n) else vs x,?_,?_,?_⟩
      · have accepts : arg.type.accepts (.word n) = true := by
          rw [ty]
          exact decide_eq_true lt
        simp [bindArgs,projectField,(passed valid).1,val.1,Datum.readPath,guard,accepts,bound,empty,
          show raw m s arg.src = n from rfl]
      · intro x h
        dsimp only at h ⊢
        split at h
        · contradiction
        · next ne => exact (ite_eq_right ne).trans (absent _ h)
      · intro x j h
        dsimp only at h ⊢
        split at h
        · next eq =>
          cases h
          exact ⟨n,ite_eq_left eq,full_mem (t := ⟨width,false⟩) lt⟩
        · next ne => rw [ite_eq_right ne]; exact live _ _ h

theorem callEntry {get : Loc → Cell} (sat : Satisfies a s m) (ok : callArgs a args = some get) (d g : Nat) :
    ∃ vs, bindArgs s args = some vs ∧ Satisfies (arguments get) (enter s d g vs) m.enter := by
  obtain ⟨vs,bound,_,live⟩ := callArgs_sound sat ok
  refine ⟨vs,bound,?_,(fun _ bad => nomatch bad),fun _ => rfl,
    (fun _ bad => nomatch bad),fun _ _ bad => nomatch bad⟩
  intro x i h
  obtain ⟨n,read,mem⟩ := live _ _ h
  have val : raw m.enter (enter s d g vs) x = n := by simp [raw,enter,read,amount]
  rw [Live,val]
  exact ⟨read,mem⟩

def returnEffect (d width : Nat) := simple d (full ⟨width,false⟩)

def calleeEffect (a : Abstract) (act : Action) :=
  evaluate a (act matches .guard ..) act

def Guarded (p : Code) (s : State) (m : Memory) :=
  ∀ i c mode, fetch p (point s) = some i → i.action = .guard c mode →
    Precondition c s m ∧ Maximum c mode s

theorem calleeEffect_sound {i : Instruction} {w : World} (sat : Satisfies a s w.memory)
    (hit : fetch p (point s) = some i) (ok : calleeEffect a i.action = some e) :
    Guarded p s w.memory ∧ i.action.floating = false ∧ Advances p w s i e := by
  have guard : Guarded p s w.memory := by
    intro j c mode got act
    cases Option.some.inj (hit.symm.trans got)
    have pass := (evaluate_sound (w := w) (ins := i) sat ok p).1
    obtain ⟨_,_,eq,pre⟩ := pass (by rw [act])
    cases eq.symm.trans act
    refine ⟨pre,?_⟩
    rintro n rfl
    rw [act] at ok
    cases c <;> try contradiction
    next d ty op x y =>
      change arithmetic a true d ty op x y (.indexMax n) = some e at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      simp at rest
  refine ⟨guard,?_,?_⟩
  · cases h : i.action <;> rw [h] at ok <;> first | rfl | contradiction
  cases act : i.action with
  | guard c mode =>
    have pre := (guard i c mode hit act).1
    rcases (evaluate_sound (w := w) (ins := i) sat ok p).2 with good|⟨reason,bad⟩
    · exact good
    obtain ⟨⟨t,m⟩,run⟩ := pre
    rw [act] at ok
    cases c <;> try contradiction
    next d ty op x y =>
      change arithmetic a true d ty op x y mode = some e at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      dsimp only at rest
      split at rest
      · next allow =>
        rcases allow.1 with rfl|rfl <;>
          simp only [execute,act,checked,checked.resolve,run,finish] at bad <;> cases bad
      · contradiction
  | _ =>
    apply assign_sound sat _ p
    rw [act] at ok ⊢
    all_goals exact ok

-- Each nested invocation is checked at its own type, independent of
-- caller bounds. A path cannot revisit an ancestor, including the root.
def Closure.accepts (c : Closure) (parents : List Nat) (g : Nat) (args : List Binding) :=
  g != c.entry && !parents.contains g && c.readOnly.lookup g == some args.length

def helper (c : Closure) : Nat → List Nat → Site → Abstract → Nat → Bool
  | 0,_,_,_,_ => false
  | fuel+1,parents,k,a,width =>
    decide (k.definition ≠ c.entry) && (fetch c.code k).any fun i =>
      match i.action with
      | .ret r => (a.get (.reg r)).any fun v => decide (v.hi < 2^width)
      | .direct d bits g args _ =>
        c.accepts parents g args && (callArgs a args).any (fun get =>
          helper c fuel (g::parents) ⟨g,0,0⟩ (arguments get) bits) &&
          helper c fuel parents (nextSite k) ((returnEffect d bits).update a (full ⟨bits,false⟩)) width
      | other => (calleeEffect a other).any fun e =>
          helper c fuel parents (nextSite k) (e.update a e.range) width

-- A finite derivation includes every intermediate visit, including the
-- return instruction. No environment action can enter this derivation.
inductive During (c : Closure) (post : State → World → Prop) : State → World → Prop
  | resumed : post s w → During c post s w
  | inside (away : s.id ≠ c.entry) (safe : Guarded c.code s w.memory)
      (tick : ∀ j, Wide c.code (.run s,w) j ↔ j = (.run t,u))
      (later : During c post t u) : During c post s w

variable {c : Closure} {s : State} {w : World} {post next : State → World → Prop}

theorem During.bind (run : During c post s w) (after : ∀ t u, post t u → During c next t u) :
    During c next s w := by
  induction run with
  | resumed h => exact after _ _ h
  | inside away safe tick _ ih => exact .inside away safe tick ih

theorem During.entry (run : During c post s w) (root : s.id = c.entry) : post s w := by
  cases run with
  | resumed h => exact h
  | inside away => exact False.elim (away root)

theorem WideTick (hit : fetch p (point s) = some i) (plain : i.action.floating = false)
    (tick : ∀ j, Step (dispatch p) (.run s,w) j ↔ j = result) :
    ∀ j, Wide p (.run s,w) j ↔ j = result :=
  fun j => ⟨fun run => (tick j).mp (run.ordinary hit plain),fun eq => .canonical ((tick j).mpr eq)⟩

def Returned (caller : State) (world : World) (d width : Nat) (t : State) (u : World) :=
  ∃ n, n < 2^width ∧ t = write caller d n ∧ u = world

theorem nonGuard (hit : fetch p (point s) = some i) (absent : ∀ c mode, i.action ≠ .guard c mode) :
    Guarded p s m := by
  intro j c mode read act
  cases Option.some.inj (hit.symm.trans read)
  exact False.elim (absent c mode act)

theorem helper_sound {parent : State} {world : World}
    (ok : helper c fuel parents (point s) a width)
    (sat : Satisfies a s world.memory.enter)
    (stack : s.saved = ⟨parent.id,parent.frame,dst⟩::parent.saved) :
    During c (Returned parent world dst width) s {world with memory := world.memory.enter} := by
  induction fuel generalizing s a parents parent world dst width with
  | zero => contradiction
  | succ fuel ih =>
    let u := {world with memory := world.memory.enter}
    obtain ⟨away,row⟩ := Bool.and_eq_true_iff.mp ok
    have ne : s.id ≠ c.entry := of_decide_eq_true away
    obtain ⟨i,hit,rest⟩ := (Option.any_eq_true ..).mp row
    split at rest
    · next r act =>
      obtain ⟨v,get,small⟩ := (Option.any_eq_true ..).mp rest
      have live := sat.live _ _ get
      refine .inside ne (nonGuard hit (by rw [act]; exact fun _ _ h => nomatch h))
        (WideTick hit (by rw [act]; rfl) (return_step hit act live.1 stack u)) (.resumed ?_)
      exact ⟨_,Nat.lt_of_le_of_lt live.2.2 (of_decide_eq_true small),rfl,rfl⟩
    · next d bits g args bytes act =>
      obtain ⟨left,tail⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨_,get,child⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp left).2
      obtain ⟨vs,bound,entry⟩ := callEntry sat get d g
      refine .inside ne (nonGuard hit (by rw [act]; exact fun _ _ h => nomatch h))
        (WideTick hit (by rw [act]; rfl) (call_step hit act bound u)) ?_
      have sub := ih (parent := s) (world := u) (dst := d) (s := enter s d g vs)
        (parents := g::parents) child entry rfl
      apply sub.bind
      rintro _ _ ⟨n,lt,rfl,rfl⟩
      have fits := full_mem (t := ⟨bits,false⟩) lt
      have value : (returnEffect d bits).Valid u.memory s n := simple_valid fits
      exact ih (s := write s d n) (parents := parents) tail
        (Effect.sound sat value (decide_eq_true ⟨Nat.le_refl _,Nat.le_refl _⟩)) stack
    · next other =>
      obtain ⟨e,get,tail⟩ := (Option.any_eq_true ..).mp rest
      obtain ⟨guard,plain,n,run,value⟩ := calleeEffect_sound (w := u) sat hit get
      refine .inside ne guard (WideTick hit plain (fun _ => tick_iff hit u run)) ?_
      exact ih (s := e.write.apply s n) (parents := parents) tail
        (Effect.sound sat value (decide_eq_true ⟨Nat.le_refl _,Nat.le_refl _⟩)) stack

def callStep (c : Closure) (a : Facts) (d width g : Nat) (args : List Binding) (z : Interval) :
    Option Facts := do
  guard (c.accepts [] g args)
  let get ← callArgs a.base args
  guard (helper c c.code.length [g] ⟨g,0,0⟩ (arguments get) width)
  guard ((full ⟨width,false⟩).within z)
  return a.setWord {dst := .reg d} z

theorem callStep_sound {a : Facts} (h : Holds a s w.memory) (hit : fetch c.code (point s) = some i)
    (act : i.action = .direct d width g args bytes) (ok : callStep c a d width g args z = some b)
    (move : Wide c.code (.run s,w) (.run t,u)) :
    During c (fun t u => point t = nextSite (point s) ∧ t.saved = s.saved ∧ Holds b t u.memory) t u := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,verified,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,sub,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨vs,bound,entry⟩ := callEntry h.sat get d g
  cases (call_step hit act bound w _).mp (move.ordinary hit (by rw [act]; rfl))
  have run := helper_sound (c := c) (fuel := c.code.length) (parents := [g]) (parent := s)
    (world := w) (dst := d) (width := width) (s := enter s d g vs) (passed verified) entry rfl
  apply run.bind
  rintro _ _ ⟨n,small,rfl,rfl⟩
  exact .resumed ⟨rfl,rfl,h.setWord (w := {dst := .reg d})
    (Interval.weaken (full_mem (t := ⟨width,false⟩) small) (passed sub))
    (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad)⟩

end Oath.BIR.Generic.Safety
