import Oath.BIR.Generic.SafetyFlow

/- A packet determines every reply, but a successful floating instruction
   also offers writes. Retain the action itself, including destinations,
   consumption and lane count, when comparing those offers. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

def outlet (p : Code) (s : State) : Option Action := do
  let i ← fetch p (point s)
  if i.action.floating then some i.action else none

theorem outlet_rewrite (p : Code) (ks : List Site) (s : State) :
    outlet (rewrite p ks) s = outlet p s := by
  simp only [outlet,fetch_rewrite]
  cases fetch p (point s) with
  | none => rfl
  | some i =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,select]
    split
    · obtain ⟨act,rest⟩ := i
      cases act with
      | guard c b => cases b <;> rfl
      | _ => rfl
    · rfl

inductive WriteChoice (s : State) : Action → Datum → Datum → State → Prop
  | scalar (ok : op.eval s = some a) (choice : FP.Op.Choice op a b) :
      WriteChoice s (.fp d op) (.word a) (.word b) (s.write d (.word b) op.kill)
  | lanes (ok : t.eval s op = some v) (choice : Simd.Choice t op v u) :
      WriteChoice s (.simd d t op bytes) v u (s.write d u op.kill)

def Offers (p : Code) (i : Config) (op : Action) (v u : Datum) (j : Config) :=
  ∃ s w t, i = (.run s,w) ∧ outlet p s = some op ∧
    WriteChoice s op v u t ∧ j = (.run t,w)

theorem wide_iff :
    Wide p i j ↔ Step (dispatch p) i j ∨ ∃ op v u, Offers p i op v u j := by
  constructor
  · intro step
    cases step with
    | canonical h => exact .inl h
    | scalar hit act ok choice =>
      exact .inr ⟨_,_,_,_,_,_,rfl,by simp only [outlet,hit,Option.bind_eq_bind,Option.bind_some,act]; rfl,
        .scalar ok choice,rfl⟩
    | @lanes _ _ d t op bytes _ _ _ hit act ok choice =>
      exact .inr ⟨.simd d t op bytes,_,_,_,_,_,rfl,
        by simp only [outlet,hit,Option.bind_eq_bind,Option.bind_some,act]; rfl,
        .lanes ok choice,rfl⟩
  · rintro (step|⟨op,v,u,s,w,t,rfl,out,write,rfl⟩)
    · exact .canonical step
    obtain ⟨row,hit,h⟩ := Option.bind_eq_some_iff.mp out
    split at h
    · have act := Option.some.inj h
      cases write with
      | scalar ok choice => exact .scalar hit act ok choice
      | lanes ok choice => exact .lanes hit act ok choice
    · contradiction

-- A common policy can only restrict writes already offered by Wide.
-- The canonical packet and every external reply are always available.
abbrev Policy := Config → Action → Datum → Datum → Prop

namespace Policy

def fixed : Policy := fun _ _ _ _ => False

def payload (accept : Config → FP → Nat → Prop) : Policy := fun i op a b =>
  match op, a, b with
  | .fp _ f, .word x, .word y => x = y ∨ ∃ t, f.arithmetic = some t ∧ accept i t y
  | .simd _ t .., .word x, .word y => x = y ∨ accept i t.format y
  | .simd _ t .., .lanes _ xs, .lanes _ ys =>
    Paired (fun x y => x = y ∨ accept i t.format y) xs ys
  | _, _, _ => a = b

def canonical (f : FP) (z : Nat) := ∃ neg, z = f.sign neg f.nan

-- The target supplies the narrowing decision or operand list at each
-- production. Transport, including bitcasts, cannot make a new choice.
def web (only : Config → FP → Bool) : Policy :=
  payload fun i f z => if only i f then canonical f z else Quiet f z

def linux (args : Config → FP → List Nat) : Policy :=
  payload fun i f z => canonical f z ∨ ∃ a ∈ args i f, f.infinity < f.mag a ∧
    z = f.sign (f.negative a) (if f.nan ≤ f.mag a then f.mag a else f.mag a + 2^(f.fraction-1))

def moves (policy : Option Policy) (p : Code) (i j : Config) : Prop :=
  match policy with
  | none => Wide p i j
  | some allow => Step (dispatch p) i j ∨ ∃ op v u, Offers p i op v u j ∧ allow i op v u

theorem packet (policy : Option Policy) (h : Step (dispatch p) i j) : moves policy p i j := by
  cases policy
  · exact Wide.canonical h
  · exact .inl h

theorem wide (h : moves policy p i j) : Wide p i j := by
  cases policy
  · exact h
  · rcases h with step|⟨op,v,u,offered,_⟩
    · exact .canonical step
    · exact wide_iff.mpr (.inr ⟨op,v,u,offered⟩)

theorem fixed_iff : moves (some fixed) p i j ↔ Step (dispatch p) i j := by
  simp [moves,fixed]

end Policy

abbrev Transition := Config → Config → Prop

theorem Visits.lift {step other : Transition} (h : Visits step e i)
    (sub : ∀ {i j}, step i j → other i j) : Visits other e i := by
  induction h with
  | start => exact .start
  | step _ move ih => exact .step ih (sub move)

theorem Visits.packet (h : Reachable p e i) (policy : Option Policy) :
    Visits (Policy.moves policy p) e i := by
  induction h with
  | start => exact .start
  | step _ move ih => exact .step ih (Policy.packet _ move)

theorem Visits.fixed (h : Visits (Policy.moves (some Policy.fixed) p) e i) : Reachable p e i := by
  induction h with
  | start => exact .start
  | step _ move ih => exact .step ih (Policy.fixed_iff.mp move)

def Forever (step : Transition) (entry : Config) (run : Nat → Config) :=
  run 0 = entry ∧ ∀ n, step (run n) (run (n+1))

theorem Forever.visit {step : Transition} (h : Forever step entry run) (n) :
    Visits step entry (run n) := by
  induction n with
  | zero => rw [h.1]; exact .start
  | succ n ih => exact .step ih (h.2 n)

structure EquivalentWide (p q : Code) (e : Config) (policy : Option Policy := none) : Prop where
  visits : ∀ i, Visits (Policy.moves policy q) e i ↔ Visits (Policy.moves policy p) e i
  packets : ∀ i, Visits (Policy.moves policy p) e i → dispatch q i = dispatch p i
  outlets : ∀ s, outlet q s = outlet p s
  choices : ∀ i op v u j, Offers q i op v u j ↔ Offers p i op v u j
  infinite : ∀ run, Forever (Policy.moves policy q) e run ↔ Forever (Policy.moves policy p) e run
  attribution : ∀ s kind o, blame q s kind o = blame p s kind o

variable {p q : Code} {e : Config} {policy : Option Policy}

theorem equivalentWide_of_packets
    (packets : ∀ i, Visits (Policy.moves policy p) e i → dispatch q i = dispatch p i)
    (slots : ∀ s, outlet q s = outlet p s)
    (blameEq : ∀ s kind o, blame q s kind o = blame p s kind o) :
    EquivalentWide p q e policy := by
  have choices (i op v u j) : Offers q i op v u j ↔ Offers p i op v u j := by
    simp only [Offers,slots]
  have step (i) (seen : Visits (Policy.moves policy p) e i) (j) :
      Policy.moves policy q i j ↔ Policy.moves policy p i j := by
    have same : Step (dispatch q) i j ↔ Step (dispatch p) i j := by
      unfold Step
      rw [packets i seen]
    cases policy <;> simp only [Policy.moves,wide_iff,same,choices]
  have visits (i) : Visits (Policy.moves policy q) e i ↔ Visits (Policy.moves policy p) e i := by
    constructor
    · intro h
      induction h with
      | start => exact .start
      | step _ move ih => exact .step ih ((step _ ih _).mp move)
    · intro h
      induction h with
      | start => exact .start
      | step prev move ih => exact .step ih ((step _ prev _).mpr move)
  exact ⟨visits,packets,slots,choices,fun _ => ⟨fun h => ⟨h.1,fun n =>
    (step _ ((visits _).mp (h.visit n)) _).mp (h.2 n)⟩,fun h => ⟨h.1,fun n =>
    (step _ (h.visit n) _).mpr (h.2 n)⟩⟩,blameEq⟩

theorem EquivalentWide.restrict (h : EquivalentWide p q e) (allow : Policy) :
    EquivalentWide p q e (some allow) :=
  equivalentWide_of_packets (fun _ seen => h.packets _ (seen.lift Policy.wide))
    h.outlets h.attribution

theorem EquivalentWide.targets (h : EquivalentWide p q e) (only args) :
    EquivalentWide p q e (some (Policy.web only)) ∧
    EquivalentWide p q e (some (Policy.linux args)) :=
  ⟨h.restrict _,h.restrict _⟩

theorem EquivalentWide.denied (h : EquivalentWide p q e policy) (s w) :
    Visits (Policy.moves policy q) e (.stop s .denied,w) ↔
      Visits (Policy.moves policy p) e (.stop s .denied,w) := h.visits _

theorem EquivalentWide.replies (h : EquivalentWide p q e policy)
    (visit : Visits (Policy.moves policy p) e (.run s,w)) (bytes : List Nat) (r : Reply) :
    let j := ((r.resolve w.memory).1.next s,
      World.mk (r.update w.memory) (.interaction (point s) bytes r.events::w.history) w.mode)
    (dispatch q (.run s,w) = Packets.Op.request bytes ∧ Policy.moves policy q (.run s,w) j) ↔
    (dispatch p (.run s,w) = Packets.Op.request bytes ∧ Policy.moves policy p (.run s,w) j) := by
  intro j
  have same := h.packets _ visit
  exact ⟨fun a => ⟨same.symm.trans a.1,Policy.packet _ (request_step (same.symm.trans a.1) r)⟩,
         fun a => ⟨same.trans a.1,Policy.packet _ (request_step (same.trans a.1) r)⟩⟩

theorem simultaneousWide (safe : ∀ i, Visits (Policy.moves policy p) e i → Safe p ks i) :
    Equivalent p (rewrite p ks) e ∧ EquivalentWide p (rewrite p ks) e policy :=
  ⟨simultaneous (safe _ .start),equivalentWide_of_packets
    (fun _ visit => at_visit (safe _ visit) .start) (outlet_rewrite p ks) (blame_rewrite p ks)⟩

theorem Safe.after (h : Safe p ks e) (seen : Reachable p e i) : Safe p ks i := by
  intro k mem s w visit
  obtain ⟨path,site⟩ := visit
  have along {j} (r : Reachable p i j) : Reachable p e j := by
    induction r with
    | start => exact seen
    | step _ move ih => exact .step ih move
  exact h _ mem _ _ ⟨along path,site⟩

theorem Safe.fixed (h : Safe p ks e) :
    Equivalent p (rewrite p ks) e ∧ EquivalentWide p (rewrite p ks) e (some Policy.fixed) :=
  simultaneousWide fun _ seen => h.after seen.fixed

namespace Batch

variable {image : V31.Image} {rs : List Request} {roots : Config → Prop}

def Covers (p : Code) (rs : List Request) (roots : Config → Prop) (policy : Option Policy := none) :=
  ∀ e, roots e → Keeps (Policy.moves policy p) (Guards rs) e

theorem Exact.prefix_safe (bytes : Exact image rs src dst)
    (proof : Keeps (Policy.moves policy image.code) (Guards rs) e)
    (seen : Visits (Policy.moves policy image.code) e i) : Safe image.code (sites rs) i := by
  apply bytes.safe
  intro r mem s w visit
  have along {j} (h : Reachable image.code i j) : Visits (Policy.moves policy image.code) e j := by
    induction h with
    | start => exact seen
    | step _ move ih => exact .step ih (Policy.packet _ move)
  exact proof _ (along visit.1) r mem visit.2

-- One original, one physical union, one candidate for every entry. With
-- policy = none this includes every Wide prefix, even after an open reply.
theorem sound (h : validate rs src dst = true)
    (auth : ∀ p, V31.decode src = some p → Exact p rs src dst → Covers p.code rs roots policy) :
    ∃ p q, V31.decode src = some p ∧ V31.decode dst = some q ∧ Exact p rs src dst ∧
      q = candidate p rs ∧ ∀ e, roots e → Equivalent p.code q.code e ∧ EquivalentWide p.code q.code e policy := by
  obtain ⟨p,hp,hq,bytes⟩ := validated h
  exact ⟨p,_,hp,hq,bytes,rfl,fun e root =>
    simultaneousWide fun _ => bytes.prefix_safe (auth p hp bytes e root)⟩

-- The original canonical proposition is the fixed-policy specialization.
theorem canonical_sound (h : validate rs src dst = true)
    (auth : ∀ p, V31.decode src = some p → Authorized p.code rs entry) :
    ∃ p q, V31.decode src = some p ∧ V31.decode dst = some q ∧ Exact p rs src dst ∧
      q = candidate p rs ∧ Equivalent p.code q.code entry := by
  have coverage (p : V31.Image) (old : V31.decode src = some p) (_ : Exact p rs src dst) :
      Covers p.code rs (· = entry) (some Policy.fixed) := by
    rintro _ rfl ⟨ctl,w⟩ seen
    cases ctl with
    | stop => exact True.intro
    | run s => exact fun r mem site => auth p old r mem s w ⟨seen.fixed,site⟩
  obtain ⟨p,q,hp,hq,bytes,edit,all⟩ := sound h coverage
  exact ⟨p,q,hp,hq,bytes,edit,(all _ rfl).1⟩

end Batch
end Oath.BIR.Generic
