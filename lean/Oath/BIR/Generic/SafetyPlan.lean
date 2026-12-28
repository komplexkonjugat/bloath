import Oath.BIR.Generic.SafetyTransfer

/- The consumer fixes the code, parameter types, block lengths and target
   coordinates. A candidate supplies one cut per block and one result per
   instruction. It has no list of predecessors or live blocks to trust. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

structure Layout where
  slots : Nat
  cells : List Integer
  deriving DecidableEq

def Layout.cell (l : Layout) : Loc → Option Integer
  | .slot i => if i < l.slots then Wire.itemAt l.cells i else none
  | .reg i => Wire.itemAt l.cells (l.slots+i)

def Layout.fits (l : Layout) (x : Loc) (z : Interval) :=
  (l.cell x).any fun t => decide (z.lo ≤ z.hi ∧ z.hi < t.modulus)

-- A result annotation has the destination width, even on a cast or a
-- Boolean comparison. Operand signedness belongs to the decoded action.
def Layout.row (l : Layout) (z : Interval) : Action → Bool
  | .literal d _ | .baked d _ => l.fits (.reg d) z
  | .copy d x _ => l.fits d z && decide (l.cell d = l.cell x)
  | .cast d t u x => l.fits (.reg d) z &&
      decide (l.cell (.reg x) = some t ∧ l.cell (.reg d) = some u)
  | .complement d n x => l.fits (.reg d) z &&
      decide (l.cell (.reg d) = l.cell (.reg x)) && (l.cell (.reg x)).any (·.bits == n)
  | .negWrap d t x => l.fits (.reg d) z &&
      decide (l.cell (.reg x) = some t ∧ l.cell (.reg d) = some t)
  | .binary d t tag x y =>
      let u := if 21 ≤ tag ∧ tag ≤ 26 then ⟨1,false⟩ else t
      l.fits (.reg d) z && decide (l.cell (.reg d) = some u ∧
        l.cell (.reg x) = some t ∧ l.cell (.reg y) = some t)
  | .guard (.arithmetic d t _ x y) _ => l.fits (.reg d) z &&
      decide (l.cell (.reg d) = some t ∧ l.cell (.reg x) = some t ∧ l.cell (.reg y) = some t)
  | _ => false

structure FrameCode where
  code : Code
  entry : Nat
  layout : Layout
  params : List (Loc × Integer)
  lengths : List Nat

structure Plan where
  layout : Layout
  heads : List Head
  results : List (List Interval)
  sites : List Site

def FrameCode.initial (p : FrameCode) : Abstract :=
  {get := fun x => (p.params.lookup x).map full}

def FrameCode.Input (p : FrameCode) (s : State) :=
  point s = ⟨p.entry,0,0⟩ ∧ s.saved = [] ∧
  ∀ x t, p.params.lookup x = some t → ∃ v, s.frame.get x = some (.word v) ∧ v < t.modulus

theorem initialized {p : FrameCode} (input : p.Input s) : Satisfies p.initial s := by
  refine ⟨?_,(fun _ bad => nomatch bad),fun _ => rfl,fun _ bad => nomatch bad⟩
  intro x i h
  obtain ⟨t,ty,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v,get,lt⟩ := input.2.2 _ _ ty
  have val : raw s x = v := by rw [raw,get]; rfl
  rw [Live,val]
  exact ⟨get,full_mem lt⟩

def Head.valid (l : Layout) (h : Head) : Bool :=
  h.values.all (fun (x,i) => l.fits x i) &&
  decide ((h.values.map Prod.fst).Pairwise (· ≠ ·)) &&
  decide (h.differences.length ≤ 64) && h.differences.all fun d =>
    (h.start.get d.lower).isSome && (h.start.get d.upper).isSome &&
    decide (d.lower ≠ d.upper ∧ d.gap < 2^64)

def Plan.head (pl : Plan) (b : Nat) := Wire.itemAt pl.heads b
def Plan.resultsAt (pl : Plan) (b : Nat) := Wire.itemAt pl.results b
def Plan.selected (pl : Plan) (k : Site) := decide (k ∈ pl.sites)

def Plan.cover (pl : Plan) (a : Abstract) (b : Nat) :=
  (pl.head b).any (covers_state a)

def Plan.branch (pl : Plan) (a : Abstract) (c : Nat) (yes : Bool) (b : Nat) :=
  (pl.head b).any (cover_edge a c yes)

def Plan.exits (pl : Plan) (a : Abstract) : Action → Bool
  | .jump b => pl.cover a b
  | .branch c y n => (a.get (.reg c)).any (fun i => i.hi ≤ 1) &&
      pl.branch a c true y && pl.branch a c false n
  | .switch x cases fallback => (a.get (.reg x)).isSome && pl.cover a fallback &&
      cases.all fun (_,b) => pl.cover a b
  | .ret r => (a.get (.reg r)).isSome
  | .trap _ | .interrupt => true
  | _ => false

-- Only an instruction in the body can be selected. A terminal branch
-- checks both edges even if their targets coincide.
def scan (p : FrameCode) (pl : Plan) : Site → Abstract → List Interval → Bool
  | k,a,[] => !pl.selected k && (fetch p.code k).any fun i => pl.exits a i.action
  | k,a,z::zs =>
    (fetch p.code k).any fun i =>
      p.layout.row z i.action &&
      (transfer a i.action z (pl.selected k)).any fun b =>
        scan p pl (nextSite k) b zs

def block (p : FrameCode) (pl : Plan) (b : Nat) :=
  (pl.head b).any fun h => (pl.resultsAt b).any fun zs =>
    h.valid p.layout && decide (Wire.itemAt p.lengths b = some zs.length) &&
    scan p pl ⟨p.entry,b,0⟩ h.start zs

def FrameCode.target (p : FrameCode) (k : Site) :=
  decide (k.definition = p.entry) && (Wire.itemAt p.lengths k.block).any (k.pc < ·) &&
    (fetch p.code k).any (fun i => i.action matches .guard (.arithmetic ..) .checked)

def earlier (k j : Site) : Prop := k.block < j.block ∨ k.block = j.block ∧ k.pc < j.pc
instance (k j : Site) : Decidable (earlier k j) := by unfold earlier; infer_instance

def check (p : FrameCode) (targets : List Site) (pl : Plan) : Bool :=
  decide (pl.layout = p.layout ∧ pl.sites = targets ∧ targets.Pairwise earlier ∧
    pl.heads.length = p.lengths.length ∧ pl.results.length = p.lengths.length) &&
  targets.all p.target && pl.cover p.initial 0 &&
  (List.range pl.heads.length).all (block p pl)

variable {p : FrameCode} {pl : Plan} {s : State} {targets : List Site}

theorem metadata (ok : check p targets pl) :
    pl.layout = p.layout ∧ pl.sites = targets ∧ targets.Pairwise earlier ∧
    pl.heads.length = p.lengths.length ∧ pl.results.length = p.lengths.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem checked_blocks (ok : check p targets pl) (h : pl.head b = some cut) :
    ∃ zs, pl.resultsAt b = some zs ∧ scan p pl ⟨p.entry,b,0⟩ cut.start zs := by
  have bound {xs : List Head} {i : Nat} (hit : Wire.itemAt xs i = some cut) : i < xs.length := by
    induction xs generalizing i with
    | nil => contradiction
    | cons _ xs ih =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (ih (i := i) hit)
  have all := (Bool.and_eq_true_iff.mp ok).2
  have pass := List.all_eq_true.mp all b (List.mem_range.mpr (bound h))
  obtain ⟨head,get,rest⟩ := (Option.any_eq_true ..).mp pass
  cases Option.some.inj (get.symm.trans h)
  obtain ⟨zs,read,valid⟩ := (Option.any_eq_true ..).mp rest
  exact ⟨zs,read,(Bool.and_eq_true_iff.mp valid).2⟩

-- This derivation ties each intermediate abstract state to the actual
-- block head, exact prefix of fetched rows and checked result suffix.
inductive Prefix (p : FrameCode) (pl : Plan) : Site → Abstract → List Interval → Prop
  | head : pl.head b = some h → pl.resultsAt b = some zs →
      Prefix p pl ⟨p.entry,b,0⟩ h.start zs
  | row : Prefix p pl k a (z::zs) → fetch p.code k = some i →
      transfer a i.action z (pl.selected k) = some a' →
      Prefix p pl (nextSite k) a' zs

theorem Prefix.definition (pre : Prefix p pl k a zs) : k.definition = p.entry := by
  induction pre with
  | head => rfl
  | row _ _ _ ih => exact ih

theorem Prefix.scanned (pre : Prefix p pl k a zs) (ok : check p targets pl) :
    scan p pl k a zs := by
  induction pre with
  | head read results =>
    obtain ⟨_,hit,pass⟩ := checked_blocks ok read
    cases Option.some.inj (hit.symm.trans results)
    exact pass
  | row _ hit move ih =>
    rw [scan,hit,Option.any_some] at ih
    have tail := (Bool.and_eq_true_iff.mp ih).2
    rw [move,Option.any_some] at tail
    exact tail

def Invariant (p : FrameCode) (pl : Plan) (s : State) :=
  s.saved = [] ∧ ∃ a zs, Prefix p pl (point s) a zs ∧ Satisfies a s ∧ scan p pl (point s) a zs

theorem Invariant.head (inv : Invariant p pl s) (first : s.frame.pc = 0) :
    ∃ h, pl.head s.frame.block = some h ∧ Satisfies h.start s := by
  obtain ⟨_,a,zs,pre,sat,_⟩ := inv
  generalize eq : point s = k at pre
  cases pre with
  | head read _ =>
    have same := congrArg Site.block eq
    exact ⟨_,by rw [show s.frame.block = _ from same]; exact read,sat⟩
  | row =>
    have same := congrArg Site.pc eq
    simp only [point,nextSite,first] at same
    contradiction

theorem enter_head (ok : check p targets pl) (site : point s = ⟨p.entry,b,0⟩)
    (root : s.saved = []) (hit : pl.head b = some h) (sat : Satisfies h.start s) :
    Invariant p pl s := by
  obtain ⟨zs,get,pass⟩ := checked_blocks ok hit
  refine ⟨root,_,zs,?_,sat,?_⟩
  · rw [site]; exact .head hit get
  · rw [site]; exact pass

theorem start (ok : check p targets pl) (input : p.Input s) : Invariant p pl s := by
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨h,hit,sub⟩ := (Option.any_eq_true ..).mp cover
  exact enter_head ok input.1 input.2.1 hit (covers_state_sound (initialized input) sub)

end Oath.BIR.Generic.Safety
