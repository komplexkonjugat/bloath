import Oath.Ground.Gate

/- The consumer freezes GroundGate.Key, including both BIR pairs and
   their ordered requests, before calling the optimized producer. Only
   the key crosses the retry boundary. Both destinations start empty:
   producers return values, never names in a shared output directory. -/
namespace Oath.Ground.GroundFallback
open GroundGate (Key Route)

structure Driver (File Hint Proof : Type) where
  source : Key → Bool
  fast : Key → File → Hint → Bool
  emit : Key → Option (File × Proof)
  structural : Key → File → Proof → Bool

abbrev Offer (File Hint : Type) := Key → Option (File × Hint)

structure Decision (File : Type) where
  source : Bool
  sent : Option Key
  output : Option (Route × File)

variable {File Hint Proof : Type} {d : Driver File Hint Proof}
  {k : Key} {offer : Offer File Hint} {r : Route} {b : File}

def optimized (d : Driver File Hint Proof) (k : Key) (offer : Offer File Hint) : Option File := do
  let (file,hint) ← offer k
  if d.fast k file hint then some file else none

def retry (d : Driver File Hint Proof) (k : Key) : Option (Route × File) := do
  let (file,proof) ← d.emit k
  if d.structural k file proof then some (.structural,file) else none

def route (d : Driver File Hint Proof) (k : Key) (offer : Offer File Hint) : Decision File :=
  if d.source k then
    match optimized d k offer with
    | some file => ⟨true,none,some (.llvm,file)⟩
    | none => ⟨true,some k,retry d k⟩
  else ⟨false,none,none⟩

def due (d : Driver File Hint Proof) (k : Key) (offer : Offer File Hint) : Bool :=
  d.source k && (optimized d k offer).isNone

theorem dispatch (d : Driver File Hint Proof) (k : Key) (offer : Offer File Hint) :
    (route d k offer).source = d.source k ∧
    (route d k offer).sent = if due d k offer then some k else none := by
  cases a : d.source k <;> cases b : optimized d k offer <;> simp [route,due,a,b]

theorem blocked (no : d.source k = false) :
    route d k offer = ⟨false,none,none⟩ := by simp [route,no]

theorem fallback (bad : due d k offer = true) :
    route d k offer = ⟨true,some k,retry d k⟩ := by
  obtain ⟨yes,miss⟩ := Bool.and_eq_true_iff.mp bad
  simp only [route,yes,ite_true,Option.isNone_iff_eq_none.mp miss]

theorem noCarry {other : Offer File Hint}
    (a : due d k offer = true) (b : due d k other = true) :
    route d k offer = route d k other := (fallback a).trans (fallback b).symm

theorem retried : retry d k = some (r,b) ↔
    r = .structural ∧ ∃ proof, d.emit k = some (b,proof) ∧ d.structural k b proof = true := by
  cases e : d.emit k with
  | none => simp [retry,e]
  | some pair =>
    obtain ⟨file,proof⟩ := pair
    constructor
    · simp only [retry,e,bind,Option.bind]
      split
      · intro same; cases same; exact ⟨rfl,_,rfl,by assumption⟩
      · intro same; contradiction
    · rintro ⟨rfl,f,same,valid⟩
      cases same
      simp [retry,e,valid]

theorem failed (bad : due d k offer = true)
    (failure : ∀ file proof, d.emit k = some (file,proof) → d.structural k file proof = false) :
    route d k offer = ⟨true,some k,none⟩ := by
  rw [fallback bad]
  cases e : retry d k with
  | none => rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,_,emitted,pass⟩ := retried.mp e
    exact False.elim (Bool.false_ne_true ((failure _ _ emitted).symm.trans pass))

theorem publication {G : Key → Route → File → Prop}
    (fast : ∀ k b h, d.fast k b h = true → G k .llvm b)
    (slow : ∀ k b f, d.structural k b f = true → G k .structural b)
    (out : (route d k offer).output = some (r,b)) :
    d.source k = true ∧ G k r b ∧
      (due d k offer = true → r = .structural ∧
        ∃ f, d.emit k = some (b,f) ∧ d.structural k b f = true) := by
  cases a : d.source k with
  | false => rw [blocked a] at out; contradiction
  | true =>
    refine ⟨rfl,?_,fun bad => retried.mp (by rw [fallback bad] at out; exact out)⟩
    cases e : optimized d k offer with
    | none =>
      rw [fallback (d := d) (k := k) (offer := offer) (by simp [due,a,e])] at out
      obtain ⟨rfl,_,_,ok⟩ := retried.mp out
      exact slow _ _ _ ok
    | some x =>
      simp only [route,a,ite_true,e,Option.some.injEq,Prod.mk.injEq] at out
      obtain ⟨rfl,rfl⟩ := out
      obtain ⟨⟨file,h⟩,_,hit⟩ := Option.bind_eq_some_iff.mp e
      dsimp only at hit
      split at hit
      · cases hit; exact fast _ _ h (by assumption)
      · contradiction

-- A producer can be absent. Total coverage therefore needs, and is
-- implied by, structural emission and acceptance for this exact key.
theorem coverage :
    (∀ offer, ∃ r b, (route d k offer).output = some (r,b)) ↔
    d.source k = true ∧ ∃ b f, d.emit k = some (b,f) ∧ d.structural k b f = true := by
  constructor
  · intro all
    obtain ⟨_,b,hit⟩ := all (fun _ => none)
    cases a : d.source k with
    | false => rw [blocked a] at hit; contradiction
    | true =>
      simp only [route,a,ite_true,optimized,bind,Option.bind] at hit
      exact ⟨rfl,b,(retried.mp hit).2⟩
  · rintro ⟨yes,b,f,built,valid⟩ offer
    cases e : optimized d k offer with
    | some x => exact ⟨.llvm,x,by simp [route,yes,e]⟩
    | none =>
      refine ⟨.structural,b,?_⟩
      simp only [route,yes,ite_true,e]
      exact retried.mpr ⟨rfl,f,built,valid⟩

end Oath.Ground.GroundFallback
