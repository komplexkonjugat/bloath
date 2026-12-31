import Oath.Source.Compose.Refinement

/- Keep the exact original for attribution. Batch validates the physical
   edit; the consumer separately discharges its guards at every reachable
   site from the release roots. Only unrestricted Wide coverage suffices. -/
namespace Oath.Source.Compose
open BIR.Generic
open Ground (Eventually must)
open Ground.GroundGate (Pair Key)

variable {p q : Code} {i j : Config} {α : Type} {a : Invocation α}

theorem step_iff (h : EquivalentWide p q i) (seen : Visits (Wide p) i j) (k) :
    Wide q j k ↔ Wide p j k := by
  have same : BIR.Generic.Step (dispatch q) j k ↔ BIR.Generic.Step (dispatch p) j k := by
    unfold BIR.Generic.Step
    rw [h.packets j seen]
  simp only [BIR.Generic.wide_iff,same,h.choices]

theorem paths (h : EquivalentWide p q i) :
    Ground.Path (Wide q) i n j ↔ Ground.Path (Wide p) i n j := by
  have track {r : Code} {m k} (path : Ground.Path (Wide r) i m k) : Visits (Wide r) i k := by
    induction path with
    | nil => exact .start
    | more _ e ih => exact .step ih e
  constructor
  · intro path
    induction path with
    | nil => exact .nil
    | more _ e ih => exact .more ih ((step_iff h (track ih) _).mp e)
  · intro path
    induction path with
    | nil => exact .nil
    | more prev e ih => exact .more ih ((step_iff h (track prev) _).mpr e)

theorem termination (h : EquivalentWide p q i) (run : Eventually (must (Wide p)) goal j)
    (seen : Visits (Wide p) i j) : Eventually (must (Wide q)) goal j := by
  induction run with
  | done _ hit => exact .done _ hit
  | step x _ move _ ih =>
    obtain ⟨k,e⟩ := move.1
    refine .step x (Wide p x) ⟨⟨k,(step_iff h seen k).mpr e⟩,fun y => (step_iff h seen y).mp⟩ ?_
    exact fun y edge => ih y (move.2 y edge) (.step seen edge)

theorem transfer (h : EquivalentWide p q a.entry) (old : Agrees p a) : Agrees q a where
  termination := fun stop => termination h (old.termination stop) .start
  forward := by
    intro o result
    obtain ⟨n,k,path,obs⟩ := old.forward o result
    exact ⟨n,k,(paths h).mpr path,obs⟩
  backward := fun live _ _ _ _ path => old.backward live ((paths h).mp path)
  divergence := by
    intro live
    rw [old.divergence live]
    exact ⟨fun ⟨run,e⟩ => ⟨run,(h.infinite run).mpr e⟩,
      fun ⟨run,e⟩ => ⟨run,(h.infinite run).mp e⟩⟩

def edit (pair : Pair) : Ground.Check Bytes Bytes Unit :=
  fun src dst _ => decide (src = pair.original ∧ dst = pair.candidate) &&
    Batch.validate pair.requests src dst

def release (s : Selection) (pair : Pair) : Bool :=
  Ground.link stage (edit pair) s pair.candidate (pair.original,[],())

def Guards (pair : Pair) (roots : Config → Prop) :=
  ∀ m, V31.decode pair.original = some m → Batch.Exact m pair.requests pair.original pair.candidate →
    Batch.Covers m.code pair.requests roots

def Released (pair : Pair) (roots : Config → Prop) (s : Selection) (dst : Bytes) :=
  ∃ m plan target, V31.decodeModule pair.original = some m ∧ Binds s m plan ∧
    V31.decodeModule dst = some target ∧ dst = pair.candidate ∧
    Batch.Exact m.image pair.requests pair.original dst ∧
    target.image = Batch.candidate m.image pair.requests ∧
    Refines m plan m.image.code ∧ Refines m plan target.image.code roots ∧
    ∀ e, roots e → EquivalentWide m.image.code target.image.code e

variable {pair : Pair} {roots : Config → Prop}

theorem compose (guards : Guards pair roots) :
    Ground.Upon (Ground.Accepted (Ground.link stage (edit pair))) (Released pair roots) := by
  refine Ground.compose sound (q := fun src dst => src = pair.original ∧ dst = pair.candidate ∧
    Ground.GroundGate.Preserved pair roots) ?_ ?_
  · rintro src dst ⟨_,ok⟩
    obtain ⟨same,pass⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
    exact ⟨rfl,rfl,Batch.sound pass guards⟩
  · rintro s _ _ ⟨m,plan,decode,bound,old⟩ ⟨rfl,rfl,_,_,src,dst,exactEdit,eq,all⟩
    have original : V31.decode pair.original = some m.image := by rw [V31.decode,decode]; rfl
    cases Option.some.inj (original.symm.trans src)
    obtain ⟨target,actual,rfl⟩ := Option.map_eq_some_iff.mp dst
    exact ⟨m,plan,target,decode,bound,actual,rfl,exactEdit,eq,old,
      fun read root => transfer (all _ root).2 (old read trivial),fun e root => (all e root).2⟩

theorem release_sound (ok : release s pair = true) (guards : Guards pair roots) :
    Released pair roots s pair.candidate :=
  compose guards _ _ ⟨(pair.original,[],()),ok⟩

-- A target replay supplies its own entry, package descriptors and leaf.
-- Select the target pair, never the host verification pair.
def forKey (k : Key) (entry : Symbol) (ds : Files) (leaf : Ground.GroundGate.Leaf) : Bool :=
  decide (leaf ∈ k.leaves) && (fromKey k entry ds).any fun s => release s leaf.release

theorem key_sound (ok : forKey k entry ds leaf = true) (guards : Guards leaf.release roots) :
    leaf ∈ k.leaves ∧ ∃ s, fromKey k entry ds = some s ∧
      Released leaf.release roots s leaf.release.candidate := by
  obtain ⟨member,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,found,pass⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨of_decide_eq_true member,s,found,release_sound pass guards⟩

end Oath.Source.Compose
