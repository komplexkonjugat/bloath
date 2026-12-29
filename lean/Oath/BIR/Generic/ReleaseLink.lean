import Oath.BIR.Generic.ReleaseDomain
import Oath.BIR.Generic.ImmutableEdits

/- A release may change platform, add export names and switch Report to
   Library. Compare every frame on both sides of its export field, including
   ownership, solved effects and origins. Keep all tables before the frames,
   even unused pool entries. Absolute edit coordinates come from each link. -/
namespace Oath.BIR.Opt.Release
open Generic
set_option backward.match.sparseCases false

abbrev Bytes := List Nat
abbrev Edge := Generic.Site × Nat

structure Roster where
  owners : List Nat
  names : List V31.Named
  callers : List Edge
  exports : List Export
  deriving DecidableEq

def Roster.symbols (r : Roster) := r.exports.map fun e => (e.id,e.symbol)

def symbols (m : V31.Module) := m.frames.filterMap fun f =>
  f.fn.tail.exportName.map (f.fn.id,·)

def callers (m : V31.Module) : List Edge :=
  m.frames.flatMap fun f => f.fn.blocks.flatMap fun b =>
    b.rows.zipIdx.filterMap fun (row,pc) =>
      match row.op with
      | .Call _ g _ => some (⟨f.fn.id,b.id,pc⟩,g)
      | _ => none

def resolved (code : Code) : List Edge :=
  code.filterMap fun (k,i) => match i.action with
    | .direct _ _ g .. => some (k,g)
    | _ => none

-- This link profile has no additional entry points through service tables,
-- indirect calls, foreign callbacks or a nonempty C ABI plan.
def closed (f : V31.Function) : Bool :=
  f.tail.services.isEmpty && f.blocks.all fun b => b.rows.all fun row =>
    match row.op with
    | .MakeFn .. | .MakeStackFn .. | .CallFn .. | .CCall .. => false
    | _ => true

def exportAt (m : V31.Module) (n : V31.Named) : Option Export := do
  let [f] := m.frames.filter (·.fn.id == n.1) | none
  guard (!n.2.isEmpty && n.2.length ≤ 128 && n.2.all (fun c => 32 ≤ c && c < 127))
  guard ((f.fn.params.map V31.Parameter.slot).Pairwise (· ≠ ·))
  return ⟨n.1,n.2,← f.fn.params.mapM (parameter m f.fn)⟩

def inventory (m : V31.Module) (exports : List V31.Named) : Option Roster := do
  let owners := m.frames.map (·.fn.id)
  let edges := callers m
  guard (m.abi != .program && m.arenaCapacity == 0 && !m.usesArena && !m.usesProcess &&
    m.services.isEmpty && m.runtime.isEmpty && m.frames.all (fun f => closed f.fn) &&
    m.consts.all (fun c => closed c.init && (Recursion.targets c.init).isEmpty) &&
    m.library.all (fun p => p.namePrefix.isEmpty && p.exports.isEmpty &&
      p.handles.isEmpty && p.enums.isEmpty))
  guard (m.refs.Nodup ∧ (m.names.map Prod.fst).Nodup ∧ (m.names.map Prod.snd).Nodup ∧
    (exports.map Prod.fst).Nodup ∧ (exports.map Prod.snd).Nodup ∧ (exports.map Prod.fst).contains m.entry ∧
    edges = resolved m.image.code ∧ m.strings = ((symbols m).map Prod.snd ++ [m.target]).eraseDups)
  guard (owners.all fun i => (m.names.lookup i).any (fun name => !name.isEmpty))
  guard ((symbols m).all (fun n => exports.contains n))
  return ⟨owners,m.names,edges,← exports.mapM (exportAt m)⟩

-- The linked reader has already checked minimal unsigned LEB128 and a
-- frame size of at most 2^29. Its range starts *after* this length.
def lengthBytes (n : Nat) :=
  if n < 128 then 1 else if n < 2^14 then 2 else if n < 2^21 then 3 else if n < 2^28 then 4 else 5

def tables (src : Bytes) (m : V31.Module) : Option Bytes := do
  let first ← m.frames.head?
  let stop := first.range.first - lengthBytes (first.range.stop - first.range.first)
  let header : Wire.Read Unit := do
    [66,73,82,1,32].forM Wire.expect
    let _ ← V31.string
    let _ ← V31.entryAbi
    let _ ← Wire.u64
    Wire.expect 0
    let _ ← Wire.uint
    let _ ← V31.bit
    let _ ← V31.bit
    let _ ← V31.vector V31.string
  let (_,rest) ← header.run src
  let start := src.length - rest.length
  guard (start < stop)
  return rest.take (stop-start)

def body (src : Bytes) (f : V31.FunctionFrame) :=
  let t := f.fn.tail
  (f.fn.id,(src.drop f.range.first).take (t.exportStart-f.range.first),
    (src.drop t.exportStop).take (f.range.stop-t.exportStop))

structure Link (r : Roster) (host : Bytes) (arch : Platform)
    (src before : Bytes) (a b : V31.Module) : Prop where
  original : a.target = host
  platform : b.target = arch.name
  library : b.abi = .library
  entry : a.entry = b.entry
  exports : symbols b = r.symbols
  sourceMap : inventory a r.symbols = some r
  releaseMap : inventory b r.symbols = some r
  present : (tables src a).isSome
  constants : tables src a = tables before b
  frames : a.frames.map (body src) = b.frames.map (body before)
  relative : Immutable.relative a.image.code = Immutable.relative b.image.code

def matchesLink (r : Roster) (host : Bytes) (arch : Platform)
    (src before : Bytes) (a b : V31.Module) :=
  decide (a.target = host ∧ b.target = arch.name ∧ b.abi = .library ∧ a.entry = b.entry ∧
    symbols b = r.symbols ∧ inventory a r.symbols = some r ∧ inventory b r.symbols = some r ∧
    (tables src a).isSome ∧ tables src a = tables before b ∧
    a.frames.map (body src) = b.frames.map (body before) ∧
    Immutable.relative a.image.code = Immutable.relative b.image.code)

theorem matched (ok : matchesLink r host arch src before a b) :
    Link r host arch src before a b := by
  obtain ⟨x,y,z,e,s,m,n,h,t,f,k⟩ := of_decide_eq_true ok
  exact ⟨x,y,z,e,s,m,n,h,t,f,k⟩

-- Keep the logical coordinate, check, frame and origin. Batch.validate
-- recovers every target span and checks the corresponding original byte.
def relocate (p : V31.Image) (r : Batch.Request) : Batch.Request :=
  {r with fields := ((fetch p.code r.site).map Instruction.fields).getD []}

def verify (r : Roster) (host : Bytes) (arch : Platform) (rs : List Batch.Request)
    (src dst before after : Bytes) :=
  (V31.decodeModule src).any fun a => (V31.decodeModule before).any fun b =>
    matchesLink r host arch src before a b && Batch.validate rs src dst &&
    Batch.validate (rs.map (relocate b.image)) before after &&
    (V31.decodeModule dst).any fun c => (V31.decodeModule after).any fun d =>
      matchesLink r host arch dst after c d

structure Bound (r : Roster) (host : Bytes) (arch : Platform) (rs : List Batch.Request)
    (src dst before after : Bytes) (a b : V31.Module) : Prop where
  source : V31.decodeModule src = some a
  release : V31.decodeModule before = some b
  linked : Link r host arch src before a b
  checked : Batch.validate rs src dst
  relocated : Batch.validate (rs.map (relocate b.image)) before after
  candidates : ∃ c d, V31.decodeModule dst = some c ∧ V31.decodeModule after = some d ∧
    Link r host arch dst after c d

theorem verified (ok : verify r host arch rs src dst before after) :
    ∃ a b, Bound r host arch rs src dst before after a b := by
  obtain ⟨a,hs,h⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨b,hb,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨edits,link⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨left,second⟩ := Bool.and_eq_true_iff.mp edits
  obtain ⟨same,first⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨c,hc,h⟩ := (Option.any_eq_true ..).mp link
  obtain ⟨d,hd,h⟩ := (Option.any_eq_true ..).mp h
  exact ⟨a,b,hs,hb,matched same,first,second,c,d,hc,hd,matched h⟩

-- The caller supplies the measurement function and independently expected
-- digests. Equality of measurements never replaces either byte check.
abbrev Measure := Bytes → Bytes

structure Receipt where
  platform : Platform
  original : Bytes
  candidate : Bytes
  deriving DecidableEq

def measure (hash : Measure) (arch : Platform) (before after : Bytes) : Receipt :=
  ⟨arch,hash before,hash after⟩

def Receipt.valid (p : Receipt) :=
  [p.original,p.candidate].all fun bs => bs.length == 32 && bs.all (· < 256)

def replay (hash : Measure) (r : Roster) (host : Bytes) (arch : Platform)
    (rs : List Batch.Request) (src dst before after : Bytes) : Option Receipt :=
  let pin := measure hash arch before after
  if verify r host arch rs src dst before after && pin.valid then some pin else none

def check (hash : Measure) (pin : Receipt) (r : Roster) (host : Bytes) (arch : Platform)
    (rs : List Batch.Request) (src dst before after : Bytes) :=
  decide (replay hash r host arch rs src dst before after = some pin)

variable {hash : Measure} {pin : Receipt}

theorem checked (ok : check hash pin r host arch rs src dst before after) :
    measure hash arch before after = pin ∧ pin.valid ∧ verify r host arch rs src dst before after := by
  have h := of_decide_eq_true ok
  dsimp only [replay] at h
  split at h
  · next valid =>
      cases Option.some.inj h
      obtain ⟨v,h⟩ := Bool.and_eq_true_iff.mp valid
      exact ⟨rfl,h,v⟩
  · contradiction

theorem wrong_digest (mismatch : hash before ≠ pin.original ∨ hash after ≠ pin.candidate) :
    check hash pin r host arch rs src dst before after = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := (checked ok).1
  exact mismatch.elim (fun h => h (congrArg Receipt.original eq))
    (fun h => h (congrArg Receipt.candidate eq))

-- A consumer shipping both targets pins two original/candidate pairs.
-- Refuse equal digests explicitly, without postulating hash injectivity.
def paired (hash : Measure) (pins : Platform → Receipt) (r : Roster) (host : Bytes)
    (rs : List Batch.Request) (src dst : Bytes) (images : Platform → Bytes × Bytes) :=
  decide ((pins .web).original ≠ (pins .linux).original ∧
    (pins .web).candidate ≠ (pins .linux).candidate) &&
  [Platform.web,.linux].all fun t =>
    check hash (pins t) r host t rs src dst (images t).1 (images t).2

theorem paired_checked (ok : paired hash pins r host rs src dst images) :
    (pins .web).original ≠ (pins .linux).original ∧
    (pins .web).candidate ≠ (pins .linux).candidate ∧
    ∀ t, check hash (pins t) r host t rs src dst (images t).1 (images t).2 := by
  obtain ⟨diff,both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true diff
  exact ⟨a,b,fun t => List.all_eq_true.mp both t (by cases t <;> simp)⟩

end Oath.BIR.Opt.Release
