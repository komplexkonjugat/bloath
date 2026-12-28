import Oath.BIR.Generic.SafetyCalls

/- The same scan checks every row. A guard always goes through the
   scalar or memory rule. No effect or call row can become an edit. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

def Facts.released (a : Facts) (slot : Nat) : Facts :=
  {base := forget a.base (.slot slot)
   data := fun x => if x = .slot slot then none else a.data x}

theorem Holds.released {a : Facts} (h : Holds a s m) (slot : Nat) :
    Holds (a.released slot) (release s slot) m := by
  refine ⟨release_sound h.sat slot,?_,fun _ bad => nomatch bad⟩
  intro x i hit
  simp only [Facts.released] at hit
  split at hit
  · contradiction
  · next ne =>
    obtain ⟨v,get,good⟩ := h.values x i hit
    exact ⟨v,by simp [release,ne,get],good⟩

-- Scalar checks only overwrite the result register. Transport the
-- other fields unchanged, even if a later projection follows a guard.
-- Memory operations keep only their independently framed base facts.
def guarded (a : Facts) (act : Action) (z : Interval) (selected : Bool) : Option Facts := do
  let base ← transfer a.base act z selected
  match evaluate a.base selected act with
  | some e => return a.install e.write base none
  | none => return .plain base

def ordinary (a : Facts) (act : Action) (z : Interval) : Option Facts :=
  match products a z act with
  | some b => some b
  | none => guarded a act z false

def effect (c : Closure) (a : Facts) (z : Interval) : Action → Option Facts
  | .fp d op => floatStep a d op z
  | .simd d ty op _ => simdStep a d ty op z
  | .direct d width g args _ => callStep c a d width g args z
  | .drop slot => some (a.released slot)
  | act => ordinary a act z

def advanceFacts (c : Closure) (a : Facts) (act : Action) (z : Interval) (selected : Bool) : Option Facts := do
  let b ← if selected then guarded a act z true else effect c a z act
  guard (z.lo ≤ z.hi ∧ z.hi < 2^64 ∧ b.base.differences.length ≤ 1024)
  return b

variable {a b : Facts} {c : Closure} {s : State} {w : World} {i : Instruction}

theorem guarded_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (ok : guarded a i.action z selected = some b) :
    Discharged selected i.action s w.memory ∧
      ∀ t u, Step (dispatch p) (.run s,w) (.run t,u) →
        point t = nextSite (point s) ∧ t.saved = s.saved ∧ Holds b t u.memory := by
  obtain ⟨_,move,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨pass,after⟩ := transfer_sound (w := w) h.sat hit move
  refine ⟨pass,fun t u step => ?_⟩
  obtain ⟨site,saved,live⟩ := after t u step
  refine ⟨site,saved,?_⟩
  split at rest
  · next e ev =>
    cases rest
    rcases (evaluate_sound (w := w) (ins := i) h.sat ev p).2 with ⟨v,run,_⟩|⟨_,run⟩
    · cases (tick_iff hit w run).mp step
      exact h.install live (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)
    · cases (tick_iff hit w run).mp step
  · cases rest; exact live.plain

theorem ordinary_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (plain : i.action.floating = false) (ok : ordinary a i.action z = some b) : Next p s w b := by
  unfold ordinary at ok
  split at ok
  · next _ good => cases ok; exact products_sound h hit good
  · exact fun t u step => (guarded_sound h hit ok).2 t u (step.ordinary hit plain)

def Continuation (s : State) (b : Facts) (t : State) (u : World) :=
  point t = nextSite (point s) ∧ t.saved = s.saved ∧ Holds b t u.memory

theorem effect_sound (h : Holds a s w.memory) (hit : fetch c.code (point s) = some i)
    (ok : effect c a z i.action = some b) (move : Wide c.code (.run s,w) (.run t,u)) :
    During c (Continuation s b) t u := by
  unfold effect at ok
  split at ok
  · next _ _ act => exact .resumed (floatStep_sound h hit act ok t u move)
  · next _ _ _ _ act => exact .resumed (simdStep_sound h hit act ok t u move)
  · next _ _ _ _ _ act => exact callStep_sound h hit act ok move
  · next slot act =>
    cases ok
    cases ((drop_frame hit act w).1 _).mp (move.ordinary hit (by rw [act]; rfl))
    exact .resumed ⟨rfl,rfl,h.released slot⟩
  · next notFp notSimd _ _ =>
    have plain : i.action.floating = false := by
      cases eq : i.action <;> first | rfl | exact False.elim (notFp _ _ eq) |
        exact False.elim (notSimd _ _ _ _ eq)
    exact .resumed (ordinary_sound h hit plain ok t u move)

theorem selected_transfer (ok : advanceFacts c a act z true = some b) :
    transfer a.base act z true = some b.base := by
  obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  change guarded a act z true = some _ at get
  obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp get
  split at rest <;> cases rest <;> exact read

theorem advanceFacts_sound (h : Holds a s w.memory) (hit : fetch c.code (point s) = some i)
    (ok : advanceFacts c a i.action z selected = some b) :
    Discharged selected i.action s w.memory ∧
      ∀ t u, Wide c.code (.run s,w) (.run t,u) → During c (Continuation s b) t u := by
  cases selected with
  | false =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨(fun bad => nomatch bad),fun _ _ => effect_sound h hit get⟩
  | true =>
    obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨safe,next⟩ := guarded_sound (selected := true) h hit get
    obtain ⟨_,_,act,_⟩ := safe rfl
    refine ⟨safe,fun t u step => ?_⟩
    exact .resumed (next t u (step.ordinary hit (by rw [act]; rfl)))

-- An open request includes replies changing the whole state. It has
-- no normal successor in the closed transfer checker.
theorem external_refused (c : Closure) (a : Facts) (z : Interval) (bytes : List Nat) (selected : Bool) :
    advanceFacts c a (.effect bytes) z selected = none := by cases selected <;> rfl

end Oath.BIR.Generic.Safety
