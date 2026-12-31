import Oath.BIR.Generic.SafetyArms

/- The consumer fixes the code, parameter types, block lengths and target
   coordinates. A candidate supplies one cut per block and one result per
   instruction. It has no list of predecessors or live blocks to trust. -/
namespace Oath.BIR.Generic.Safety

set_option backward.match.sparseCases false

structure CellType where
  elem : Integer
  kind : Option Container := none
  aggregate : Option Nat := none
  deriving DecidableEq

def CellType.scalar (t : CellType) :=
  if t.kind.isNone && t.aggregate.isNone then some t.elem else none

structure Layout where
  slots : Nat
  cells : List CellType
  deriving DecidableEq

def Layout.atLoc (l : Layout) : Loc → Option CellType
  | .slot i => if i < l.slots then Wire.itemAt l.cells i else none
  | .reg i => Wire.itemAt l.cells (l.slots+i)

def Layout.cell (l : Layout) (x : Loc) := (l.atLoc x).bind CellType.scalar
def Layout.kind (l : Layout) (x : Loc) := (l.atLoc x).bind CellType.kind

def Layout.data (l : Layout) (x : Loc) := ((l.atLoc x).bind CellType.aggregate).isSome

def Layout.fits (l : Layout) (x : Loc) (z : Interval) :=
  (l.cell x).any fun t => decide (z.lo ≤ z.hi ∧ z.hi < t.modulus)

def Layout.container (l : Layout) (x : Loc) (k : Container) :=
  (l.atLoc x).any fun t =>
    decide (t.kind = some k ∧ t.elem.bits = k.width ∧ 0 < k.width ∧ k.width ≤ 64)

def Layout.extent (l : Layout) (x : Loc) (k : Container) (z : Interval) :=
  l.container x k && decide (z.lo ≤ z.hi ∧ z.hi < 2^64) &&
    k.extent.all fun n => decide (z.lo = n ∧ z.hi = n)

def Layout.element (l : Layout) (x : Loc) (k : Container) (r : Nat) :=
  l.container x k && decide (l.cell (.reg r) = (l.atLoc x).map CellType.elem)

def Layout.index (l : Layout) (ix : Nat) := decide (l.cell (.reg ix) = some ⟨64,false⟩)

def Layout.indexed (l : Layout) (k : Container) (slot ix r : Nat) (load : Bool) (z : Interval) :=
  l.index ix && l.element (.slot slot) k r &&
    if load then l.fits (.reg r) z else l.extent (.slot slot) k z

-- A result annotation has the destination width, even on a cast or a
-- Boolean comparison. Operand signedness belongs to the decoded action.
def Layout.row (l : Layout) (z : Interval) : Action → Bool
  | .literal d _ | .baked d _ => l.fits (.reg d) z
  | .copy d x _ => decide (l.atLoc d = l.atLoc x) &&
      (l.fits d z || (l.data d && decide (z = ⟨0,0⟩)) ||
        (l.kind d).any fun k => l.extent d k z)
  | .fp d op => l.fits d z && (l.cell d).any (·.bits == op.width)
  | .simd d ty (.reduceAdd _) _ => l.fits d z && (l.cell d).any (·.bits == ty.format.width)
  | .simd d _ _ _ => (l.data d || (l.kind d).isSome) && decide (z = ⟨0,0⟩)
  | .direct d width .. => l.fits (.reg d) z && (l.cell (.reg d)).any (·.bits == width)
  | .make d .. => l.data (.reg d) && decide (z = ⟨0,0⟩)
  | .array d (some w) rs => l.container (.reg d) (.seq ⟨w,.owned rs.length⟩) && decide (z = ⟨0,0⟩)
  | .extract d .. | .variantRead d .. | .enumTag d .. => l.fits (.reg d) z
  | .update slot .. => l.data (.slot slot) && decide (z = ⟨0,0⟩)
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
  | .guard (.load r s ix t) _ => l.indexed (.seq t) s ix r true z
  | .guard (.store s ix r t) _ => l.indexed (.seq t) s ix r false z
  | .guard (.bufGet r s ix w u) _ => l.indexed (.buf w u) s ix r true z
  | .guard (.bufSet s ix r w u) _ => l.indexed (.buf w u) s ix r false z
  | .fill d n src w =>
    let c := Container.seq ⟨w,.owned n⟩
    l.extent (.reg d) c z && l.element (.reg d) c src
  | .empty d (.word w) => l.extent (.reg d) (.buf w false) z
  | .resize (.filled d count src w) =>
    l.index count && l.extent (.reg d) (.buf w false) z && l.element (.reg d) (.buf w false) src
  | .resize (.push slot src w) =>
    l.extent (.slot slot) (.buf w false) z && l.element (.slot slot) (.buf w false) src
  | .guard (.bufPop d slot w) _ =>
    l.element (.slot slot) (.buf w false) d && l.fits (.reg d) z
  | .resize (.truncate slot len w) => l.index len && l.extent (.slot slot) (.buf w false) z
  | .length d slot (some t) =>
    l.container (.slot slot) (.seq t) && l.index d && l.fits (.reg d) z
  | .bufLen d slot (.word w) shared =>
    l.container (.slot slot) (.buf w shared) && l.index d && l.fits (.reg d) z
  | .bufField d slot (.word w) shared =>
    l.container (.slot slot) (.buf w shared) && l.container (.reg d) (.buf w false) &&
      decide ((l.atLoc (.slot slot)).map CellType.elem = (l.atLoc (.reg d)).map CellType.elem ∧ z = ⟨0,0⟩)
  | .drop slot => (l.atLoc (.slot slot)).isSome && decide (z = ⟨0,0⟩)
  | _ => false

structure FrameCode where
  code : Code
  entry : Nat
  layout : Layout
  params : List (Loc × CellType)
  lengths : List Nat
  details : List Details := []
  readOnly : V31.Summaries := []

def FrameCode.closure (p : FrameCode) : Closure := ⟨p.code,p.entry,p.readOnly⟩
def FrameCode.needs (p : FrameCode) (b : Nat) := (Wire.itemAt p.details b).getD []
def FrameCode.cut (p : FrameCode) (b : Nat) (h : Head) : Facts :=
  {base := h.start, data := fun x => (p.needs b).lookup x}

structure Plan where
  layout : Layout
  heads : List Head
  results : List (List Interval)
  sites : List Site
  inferred : Bool := false

def Container.initial (k : Container) : Object :=
  ⟨k,match k.extent with | some n => ⟨n,n⟩ | none => full ⟨64,false⟩⟩

theorem Typed.initial (ty : Typed m x k v) : k.initial.length.Mem (amount m v) := by
  cases ty with
  | owned => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | slice size extent _ =>
    rcases extent with rfl|rfl
    · exact full_mem (t := ⟨64,false⟩) size
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | buffer size _ => exact full_mem (t := ⟨64,false⟩) size
  | sequenceLoan live extent _ =>
    obtain ⟨_,read,size,_⟩ := Memory.region_iff.mp live
    simp only [amount,read,Option.map_some,Option.getD_some]
    rcases extent with rfl|rfl
    · exact full_mem (t := ⟨64,false⟩) size
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | bufferLoan live _ =>
    obtain ⟨_,read,size,_⟩ := Memory.region_iff.mp live
    simp only [amount,read,Option.map_some,Option.getD_some]
    exact full_mem (t := ⟨64,false⟩) size

def FrameCode.initial (p : FrameCode) : Abstract :=
  {get := fun x => ((p.params.lookup x).bind CellType.scalar).map full
   objects := fun x => ((p.params.lookup x).bind CellType.kind).map Container.initial}

def FrameCode.Input (p : FrameCode) (s : State) (m : Memory) (stack : List (Saved Datum) := []) :=
  point s = ⟨p.entry,0,0⟩ ∧ s.saved = stack ∧
  (∀ x t, (p.params.lookup x).bind CellType.scalar = some t →
    ∃ v, s.frame.get x = some (.word v) ∧ v < t.modulus) ∧
  (∀ x k, (p.params.lookup x).bind CellType.kind = some k →
    ∃ v, s.frame.get x = some v ∧ Typed m x k v) ∧
  Matches s (fun x => (p.needs 0).lookup x)

theorem initialized {p : FrameCode} (input : p.Input s m stack) : Satisfies p.initial s m := by
  refine ⟨?_,(fun _ bad => nomatch bad),fun _ => rfl,(fun _ bad => nomatch bad),?_⟩
  · intro x i h
    obtain ⟨t,ty,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,get,lt⟩ := input.2.2.1 _ _ ty
    have val : raw m s x = v := by rw [raw,get]; rfl
    rw [Live,val]
    exact ⟨get,full_mem lt⟩
  · intro x b h
    obtain ⟨k,ty,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v,get,typed⟩ := input.2.2.2.1 _ _ ty
    exact ⟨⟨v,get,typed⟩,by rw [raw,get]; exact typed.initial⟩

def Abstract.available (a : Abstract) (x : Loc) := (a.get x).isSome || (a.objects x).isSome

def Head.valid (l : Layout) (h : Head) : Bool :=
  h.values.all (fun (x,i) => l.fits x i) &&
  h.objects.all (fun (x,b) => l.extent x b.kind b.length) &&
  decide ((h.values.map Prod.fst ++ h.objects.map Prod.fst).Pairwise (· ≠ ·)) &&
  decide (h.differences.length ≤ 64) && h.differences.all fun d =>
    h.start.available d.lower && h.start.available d.upper &&
    decide (d.lower ≠ d.upper ∧ d.gap < 2^64)

def Plan.head (pl : Plan) (b : Nat) := Wire.itemAt pl.heads b
def Plan.resultsAt (pl : Plan) (b : Nat) := Wire.itemAt pl.results b
def Plan.selected (pl : Plan) (k : Site) := decide (k ∈ pl.sites)

def Plan.cover (pl : Plan) (a : Abstract) (b : Nat) :=
  (pl.head b).any (covers_state a)

def Plan.branch (pl : Plan) (p : FrameCode) (a : Facts) (c : Nat) (yes : Bool) (b : Nat) :=
  (pl.head b).any (cover_edge a.base c yes) && coversData a.data (p.needs b)

def Plan.destination (pl : Plan) (p : FrameCode) (a : Abstract) (data : Loc → Option Info) (b : Nat) :=
  pl.cover a b && coversData data (p.needs b)

def Plan.exits (pl : Plan) (p : FrameCode) (a : Facts) : Action → Bool
  | .jump b => pl.destination p a.base a.data b
  | .branch c y n => (a.base.get (.reg c)).any (fun i => i.hi ≤ 1) &&
      pl.branch p a c true y && pl.branch p a c false n
  | .switch x cases fallback => (a.base.get (.reg x)).isSome &&
      pl.destination p a.base a.data fallback &&
      cases.all fun (k,b) => pl.destination p a.base (a.active x k) b
  | .ret r => (a.base.get (.reg r)).isSome || (a.data (.reg r)).isSome
  | .trap _ | .interrupt => true
  | _ => false

-- Only an instruction in the body can be selected. A terminal branch
-- checks both edges even if their targets coincide.
def scan (p : FrameCode) (pl : Plan) : Site → Facts → List Interval → Bool
  | k,a,[] => !pl.selected k && (fetch p.code k).any fun i => pl.exits p a i.action
  | k,a,z::zs =>
    (fetch p.code k).any fun i =>
      p.layout.row z i.action &&
      (advanceFacts p.closure a i.action z (pl.selected k)).any fun b =>
        scan p pl (nextSite k) b zs

def block (p : FrameCode) (pl : Plan) (b : Nat) :=
  (pl.head b).any fun h => (pl.resultsAt b).any fun zs =>
    h.valid p.layout && decide (Wire.itemAt p.lengths b = some zs.length) &&
    scan p pl ⟨p.entry,b,0⟩ (p.cut b h) zs

def existing : Bounds → Bool
  | .checked => false
  | .proved | .indexMax _ => true

def FrameCode.target (p : FrameCode) (pl : Plan) (k : Site) :=
  decide (k.definition = p.entry) && (Wire.itemAt p.lengths k.block).any (k.pc < ·) &&
    (fetch p.code k).any fun i => match i.action with
      | .guard _ mode => decide (existing mode = pl.inferred)
      | _ => false

def earlier (k j : Site) : Prop := k.block < j.block ∨ k.block = j.block ∧ k.pc < j.pc
instance (k j : Site) : Decidable (earlier k j) := by unfold earlier; infer_instance

def FrameCode.guardFree (p : FrameCode) :=
  !p.code.any fun (k,i) => k.definition == p.entry && (i.action matches .guard ..)

def check (p : FrameCode) (targets : List Site) (pl : Plan) : Bool :=
  (!targets.isEmpty || (!pl.inferred && p.guardFree)) &&
  decide (pl.layout = p.layout ∧ pl.sites = targets ∧ targets.Pairwise earlier ∧
    pl.heads.length = p.lengths.length ∧ pl.results.length = p.lengths.length) &&
  targets.all (p.target pl) && pl.cover p.initial 0 &&
  (List.range pl.heads.length).all (block p pl)

variable {p : FrameCode} {pl : Plan} {s : State} {targets : List Site}

theorem metadata (ok : check p targets pl) :
    pl.layout = p.layout ∧ pl.sites = targets ∧ targets.Pairwise earlier ∧
    pl.heads.length = p.lengths.length ∧ pl.results.length = p.lengths.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1).2

theorem checked_blocks (ok : check p targets pl) (h : pl.head b = some cut) :
    ∃ zs, pl.resultsAt b = some zs ∧ scan p pl ⟨p.entry,b,0⟩ (p.cut b cut) zs := by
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
inductive Prefix (p : FrameCode) (pl : Plan) : Site → Facts → List Interval → Prop
  | head : pl.head b = some h → pl.resultsAt b = some zs →
      Prefix p pl ⟨p.entry,b,0⟩ (p.cut b h) zs
  | row : Prefix p pl k a (z::zs) → fetch p.code k = some i →
      advanceFacts p.closure a i.action z (pl.selected k) = some a' →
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

def Invariant (p : FrameCode) (pl : Plan) (s : State) (m : Memory) (stack : List (Saved Datum) := []) :=
  s.saved = stack ∧ ∃ a zs, Prefix p pl (point s) a zs ∧ Holds a s m ∧ scan p pl (point s) a zs

theorem Invariant.head (inv : Invariant p pl s m) (first : s.frame.pc = 0) :
    ∃ h, pl.head s.frame.block = some h ∧ Satisfies h.start s m := by
  obtain ⟨_,a,zs,pre,sat,_⟩ := inv
  generalize eq : point s = k at pre
  cases pre with
  | head read _ =>
    have same := congrArg Site.block eq
    exact ⟨_,by rw [show s.frame.block = _ from same]; exact read,sat.sat⟩
  | row =>
    have same := congrArg Site.pc eq
    simp only [point,nextSite,first] at same
    contradiction

theorem enter_head (ok : check p targets pl) (site : point s = ⟨p.entry,b,0⟩)
    (root : s.saved = stack) (hit : pl.head b = some h) (sat : Satisfies h.start s m)
    (values : Matches s (fun x => (p.needs b).lookup x)) :
    Invariant p pl s m stack := by
  obtain ⟨zs,get,pass⟩ := checked_blocks ok hit
  refine ⟨root,p.cut b h,zs,?_,⟨sat,values,fun _ bad => nomatch bad⟩,?_⟩
  · rw [site]; exact .head hit get
  · rw [site]; exact pass

theorem start (ok : check p targets pl) (input : p.Input s m stack) : Invariant p pl s m stack := by
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨h,hit,sub⟩ := (Option.any_eq_true ..).mp cover
  exact enter_head ok input.1 input.2.1 hit (covers_state_sound (initialized input) sub) input.2.2.2.2

end Oath.BIR.Generic.Safety
