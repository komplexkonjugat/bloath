import OathKernel.BIR.Execution
import OathKernel.JobAdapter

/- The consumer chooses literal links, names, ABI, typed domain, witness and
   observation. This slice accepts one by-value scalar, full raw input range,
   an ordinary return and no calls out of the selected packet machine. -/
namespace OathKernel.BIR
open Oath.BIR Oath.BIR.Generic
set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

inductive B where
  | u8 | u16 | u32 | u64 | i64 | bool
  deriving DecidableEq

def B.ty : B → Ty
  | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64
  | .i64 => .i64 | .bool => .bool

def B.bound (b : B) := 2^b.ty.width

def B.atom : B → Entry.Atom
  | .bool => .boolean
  | b => .number ⟨b.ty.width,decide (b = .i64)⟩

def B.tag : B → UInt8
  | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .i64 => 65

structure Link where
  name : Bytes
  bytes : Bytes
  deriving DecidableEq

structure BaseKey where
  platform : Bytes
  original : Link
  input : B
  result : B
  domain : Range
  witness : Nat
  provider : Option Bytes := none
  deriving DecidableEq

inductive Role where
  | base
  | pair (candidate : Link)
  | point (candidate : Link) (input expected observed : Nat)
  deriving DecidableEq

structure Review where
  key : BaseKey
  role : Role
  deriving DecidableEq

def raw (b : Bytes) := b.map UInt8.toNat

def Review.other (r : Review) : Link :=
  match r.role with
  | .base => r.key.original
  | .pair l | .point l .. => l

def Review.request (r : Review) : Reference.Request :=
  ⟨raw r.key.original.name,raw r.other.name,r.key.input.ty,r.key.result.ty,r.key.domain,r.key.witness⟩

-- Each entry of linked is separately length delimited by the Subject
-- vector. A reference and an implementation never share a role tag.
def octets (n : Nat) : Bytes := (List.range 8).map (fun i => UInt8.ofNat (n / 256^i))

def Review.subject (r : Review) : Subject :=
  let k := r.key
  let extra := match r.role with
    | .base => []
    | _ => [2 :: r.other.name,3 :: r.other.bytes]
  let obs := match r.role with
    | .base => [0]
    | .pair _ => [1]
    | .point _ x l u => [2] ++ octets x ++ octets l ++ octets u
  ⟨.bir33 (1 :: k.platform),k.original.name,
    [0 :: k.original.name,1 :: k.original.bytes] ++ extra,
    k.original.bytes,[],r.other.bytes,r.other.bytes,
    k.input.tag :: (octets k.domain.lo ++ octets k.domain.hi ++ octets k.witness),
    k.result.tag :: obs,k.provider.elim [] (1 :: ·)⟩

-- Only canonical scalar pool nodes can be loaded. Recompile the named
-- definitions with the same v33 pool and compare their raw words. A trap,
-- a missing initializer, a conflicting root or a blob cannot pass.
def pool (m : V31.Module) : V31.Pool :=
  ⟨m.types,m.structs,V31.plainTypes m.types (V31.nominals m.types m.structs m.enums),m.pool⟩

def scalarNode : V31.ConstNode → Option (V31.Kind × Nat)
  | .boolean b => some (.boolean,b.toNat)
  | .scalar (.number t) n => some (.number t,n)
  | _ => none

def named (m : V31.Module) (c : V31.ConstDef) : Option Nat := do
  let some (.value root) := c.baked | none
  let val ← (c.summary (pool m)).value
  let (k,v) ← scalarNode (← V31.nth m.pool root)
  let t ← Scalar.typeOf k
  if V31.nth m.types c.ty = some k ∧ v < 2^t.width ∧
      val.eval.bind Datum.asWord = some v then some v else none

def constants (m : V31.Module) := m.consts.all fun c => (named m c).isSome

theorem named_exact (ok : named m c = some v) :
    ∃ root k t init, c.baked = some (.value root) ∧
      (c.summary (pool m)).value = some init ∧ init.eval.bind Datum.asWord = some v ∧
      (V31.nth m.pool root).bind scalarNode = some (k,v) ∧
      V31.nth m.types c.ty = some k ∧ Scalar.typeOf k = some t ∧ v < 2^t.width := by
  unfold named at ok
  cases baked : c.baked with
  | none => rw [baked] at ok; contradiction
  | some cv =>
    rw [baked] at ok
    cases cv <;> try contradiction
    obtain ⟨init,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨node,pos,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨k,n⟩,word,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,ty,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next good =>
      cases ok
      exact ⟨_,_,_,_,rfl,read,good.2.2,by rw [pos]; exact word,good.1,ty,good.2.1⟩
    contradiction

structure Side where
  image : V31.Module
  layout : Scalar.Layout
  slot : Nat

def signature (k : BaseKey) : Entry.Signature :=
  ⟨.report,raw k.platform,[⟨.value,k.input.atom⟩],k.result.atom⟩

def select (k : BaseKey) (link : Link) : Option Side := do
  let m ← V31.decodeModule (raw link.bytes)
  let l ← Scalar.layout m (raw link.name)
  let some (slot,_) := l.params.head? | none
  if Entry.select m (raw link.name) = some (signature k) ∧
      l.params = [(slot,k.input.ty)] ∧ l.result = k.result.ty ∧
      l.entry = m.entry ∧ constants m then some ⟨m,l,slot⟩ else none

structure Selected (k : BaseKey) (link : Link) (s : Side) : Prop where
  decoded : V31.decodeModule (raw link.bytes) = some s.image
  entry : Entry.select s.image (raw link.name) = some (signature k)
  layout : Scalar.layout s.image (raw link.name) = some s.layout
  params : s.layout.params = [(s.slot,k.input.ty)]
  result : s.layout.result = k.result.ty
  id : s.layout.entry = s.image.entry
  canonical : ∀ c ∈ s.image.consts, ∃ v, named s.image c = some v

theorem select_exact (ok : select k link = some s) : Selected k link s := by
  unfold select at ok
  obtain ⟨m,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨l,layout,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases pos : l.params.head? with
  | none => rw [pos] at ok; contradiction
  | some p =>
    obtain ⟨slot,t⟩ := p
    rw [pos] at ok
    dsimp only at ok
    split at ok
    next good =>
      cases ok
      obtain ⟨sig,ps,res,id,cs⟩ := good
      exact ⟨read,sig,layout,ps,res,id,
        fun c mem => Option.isSome_iff_exists.mp (List.all_eq_true.mp cs c mem)⟩
    contradiction

structure Plan where
  reference : Side
  implementation : Side

def derive (r : Review) (actual : Subject) : Option Plan := do
  let k := r.key
  if actual = r.subject ∧ k.domain.lo = 0 ∧ k.domain.hi + 1 = k.input.bound ∧
      k.domain.inside k.witness then
    let ref ← select k k.original
    let impl ← select k r.other
    return ⟨ref,impl⟩
  else none

structure Derived (r : Review) (actual : Subject) (p : Plan) : Prop where
  literal : actual = r.subject
  lo : r.key.domain.lo = 0
  hi : r.key.domain.hi + 1 = r.key.input.bound
  witness : r.request.interval.inside r.request.witness = true
  left : Selected r.key r.key.original p.reference
  right : Selected r.key r.other p.implementation

theorem derive_exact (ok : derive r actual = some p) : Derived r actual p := by
  unfold derive at ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨l,left,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,right,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2,select_exact left,select_exact right⟩
  contradiction

def Required (r : Review) (x : Nat) := x < r.key.input.bound

theorem Derived.domain (h : Derived r actual p) : Required r x ↔ Covers r.key.domain x := by
  unfold Required Covers
  rw [h.lo,← h.hi]
  exact ⟨fun lt => ⟨Nat.zero_le _,Nat.le_of_lt_succ lt⟩,fun mem => Nat.lt_succ_of_le mem.2⟩

theorem Derived.live (h : Derived r actual p) : Required r r.key.witness := by
  apply h.domain.mpr
  have mem := Bool.and_eq_true_iff.mp h.witness
  exact ⟨of_decide_eq_true mem.1,of_decide_eq_true mem.2⟩

-- Exact link and type are part of each execution claim. Raw words cover
-- both signed halves of i64. A Boolean may only be 0 or 1.
def Runs (s : Side) (x v : Nat) :=
  ∀ mode, Execution s.image.image.code (start s.layout x mode) (.returned (.word v))

theorem Runs.guards (h : Runs s x v) (mode : Mode) (f : Safety.FrameCode)
    (same : f.code = s.image.image.code) (sites : List Site) :
    Safety.Guards f sites (start s.layout x mode) :=
  return_guards (by rw [same]; exact h mode) sites

theorem Runs.unique (h : Runs s x v) (other : Runs s x w) : w = v := by
  have eq := (h .frozen).deterministic (other .frozen)
  cases eq
  rfl

def depth := 256
def observe (k : BaseKey) (s : Side) (d : Range) : Option Symbol := do
  let v ← walk s.image.image.code s.layout.entry d depth (first s.slot d)
  if v.eval d.hi < k.result.bound then some v else none

theorem observe_sound (sel : Selected k link s) (mem : Covers d x)
    (ok : observe k s d = some v) : v.eval x < k.result.bound ∧ Runs s x (v.eval x) := by
  obtain ⟨y,walked,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  next bound =>
    cases ok
    constructor
    · cases v with
      | input => exact Nat.lt_of_le_of_lt mem.2 bound
      | lit => exact bound
    intro mode
    rw [first_exact sel.params mem]
    exact walk_sound mem walked _
  contradiction

def replay (k : BaseKey) (s : Side) (x : Nat) : Option Nat :=
  (observe k s ⟨x,x⟩).map (Symbol.eval x)

theorem replay_sound (sel : Selected k link s) (ok : replay k s x = some v) :
    v < k.result.bound ∧ Runs s x v := by
  obtain ⟨y,seen,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact observe_sound sel ⟨Nat.le_refl _,Nat.le_refl _⟩ seen

end OathKernel.BIR
