import OathKernel.Replay.Pin
import OathKernel.Adequacy
import OathKernel.LoopsAdequacy
import OathKernel.BIR.VisitJob
import Oath.BIR.Files
import Oath.BIR.Generic.ObservationRun

/- A counterexample is negative evidence only. The consumer selects the
   linked image, binding, entry, platform, coordinate and specification.
   The record may propose a value and a trace ending, never a domain. -/
namespace OathKernel.Replay.Counter
open Oath.BIR hiding Result argument
open Oath.BIR.Generic
open Immutable (Arg Inputs)
open OCV (Location Result)
open OathKernel.BIR.Visits (argument compareWord Tests)
set_option backward.match.sparseCases false

-- OCV1 has no mathematical signature. OCV2 lists its argument types;
-- OCV3 encodes each type immediately before the corresponding argument.
abbrev Format := Option (Option (List Ty) × Ty)
@[match_pattern] def Format.contract : Format := none
@[match_pattern] def Format.scalar (params : List Ty) (result : Ty) : Format := some (some params,result)
@[match_pattern] def Format.views (result : Ty) : Format := some (none,result)

structure Record where
  format : Format
  binding : String
  inputs : Inputs
  expected : Option Nat
  observation : Option Result
  claim : String := ""
  statement : Bytes := []
  proof : Bytes := []

private def digest : Wire.Read String := do
  let cs ← Wire.text
  guard (cs.length == 64 && cs.all fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))
  return String.ofList (cs.map Char.ofNat)

private def location : Wire.Read Location := do return (← Wire.uint,← Wire.opt Wire.uint)

private def trap : Wire.Read Nat := do
  match String.ofList ((← Wire.text).map Char.ofNat) with
  | "integer_overflow" => return 0
  | "division_by_zero" => return 1
  | "shift_out_of_bounds" => return 2
  | "bounds_check" => return 3
  | "requires_violation" => return 4
  | "ensures_violation" => return 5
  | "assertion_failed" => return 8
  | _ => failure

-- Scalar Requirement carries both sites inline. OCV3 uses a separate
-- optional clause after the observation, present exactly for requires.
private def observation (views : Bool) : Wire.Read (Option Nat × Result) := do
  match ← Wire.tag (if views then 2 else 3) with
  | 0 =>
    let a ← Wire.u64
    let b ← Wire.u64
    guard (a ≠ b)
    if views then Wire.expect 0
    return (some a,.normal b)
  | 1 =>
    let k ← trap
    let site ← location
    let clause ← if views then Wire.opt location else pure none
    guard ((k == 4) == clause.isSome)
    return (none,.trap k site clause)
  | _ => return (none,.trap 4 (← location) (some (← location)))

private def contract (key : String) : Wire.Read Record := do
  let tag ← Wire.tag 2
  let ns ← Wire.vec 64 Wire.u64
  let mut seen := none
  if tag == 1 then
    let (none,r) ← observation false | failure
    seen := some r
  return {format := .contract,binding := key,inputs := ns.map Arg.u64,
          expected := none, observation := seen}

private def word : Wire.Read Ty := do
  let w ← Wire.uint 64
  let sign ← Wire.tag 2
  let some t := Scalar.integer ⟨w,sign == 1⟩ | failure
  return t

private def scalar : Wire.Read Record := do
  let claim ← digest
  let key ← digest
  let args ← Wire.vec 8 do
    let t ← word
    return (t,Arg.u64 (← Wire.uint (2^t.bits-1)))
  let types := args.map Prod.fst
  guard (!args.isEmpty && (types.map Ty.width).sum ≤ 64)
  let result ← word
  let (expected,seen) ← observation false
  if let .normal b := seen then guard (b < 2^result.bits && expected.all (· < 2^result.bits))
  return {format := .scalar types result,binding := key,inputs := args.map Prod.snd,
          expected,observation := some seen,claim}

private def input : Wire.Read Arg := do
  match ← Wire.tag 4 with
  | 0 => return .u32 (← Wire.uint)
  | 1 => return .u64 (← Wire.u64)
  | tag =>
    let extent ← if tag == 3 then some <$> Wire.uint else pure none
    let xs ← Wire.vec 16384 Wire.uint
    guard (extent.all (· == xs.length))
    return .view extent xs

private def views : Wire.Read Record := do
  let claim ← digest
  let key ← digest
  let result := if (← Wire.tag 2) == 0 then Ty.u32 else .u64
  let (expected,seen) ← observation true
  if let .normal b := seen then guard (b < 2^result.bits && expected.all (· < 2^result.bits))
  let inputs ← Wire.vec 64 input
  guard (inputs.any fun x => x matches .view ..)
  return {format := .views result,binding := key,inputs,expected,observation := some seen,claim}

-- Use minimal bind.Pack lengths, then slice the large proof as bytes.
-- Do not allocate a list proportional to an unverified length.
private def part (cap : Nat) (bs : Bytes) : Option (Bytes × Bytes) := do
  let head := (bs.take 10).map UInt8.toNat
  let (n,tail) ← (Wire.uint cap).run head
  guard (n > 0)
  let (field,rest) := (bs.drop (head.length-tail.length)).splitAt n
  guard (field.length = n)
  return (field,rest)

private def payload (magic : String) (lo hi : Nat) (raw : Bytes) : Option Bytes := do
  guard (lo ≤ raw.length ∧ raw.length ≤ hi ∧ raw.take 4 = bytes magic)
  let (data,sum) := raw.splitAt (raw.length-32)
  guard (sha data = sum)
  return data.drop 4

def decodeOCV1 (raw : Bytes) : Option Record := do
  let bs ← payload "OCV1" 70 16384 raw
  let (key,body) := bs.splitAt 32
  Wire.readExact 16384 (contract (hex key)) (body.map UInt8.toNat)

private def framed (magic : String) (cap : Nat) (reader : Wire.Read Record) (raw : Bytes) :
    Option Record := do
  -- The whole OCV envelope has a smaller cap than a standalone graph.
  let bs ← payload magic 39 Files.maxGraphBytes raw
  let (head,bs) ← part cap bs
  let h ← Wire.readExact cap reader (head.map UInt8.toNat)
  let (statement,bs) ← part Files.maxGraphBytes bs
  let (proof,[]) ← part (Files.maxGraphBytes-statement.length) bs | none
  return {h with statement,proof}

def decodeOCV2 := framed "OCV2" 1024 scalar
def decodeOCV3 := framed "OCV3" 16384 views

def Format.decode : Format → Bytes → Option Record
  | .contract => decodeOCV1
  | .scalar .. => decodeOCV2
  | .views .. => decodeOCV3

structure Request where
  image : LoopsAdequacy.Image
  platform : Bytes
  binding : String
  format : Format
  inputs : Inputs
  domain : Inputs → Bool
  -- None selects safety alone at this coordinate.
  value : Inputs → Option Nat
  steps : Nat := 100000
  budget : Nat := GraphCheck.workCap

def Request.subject (q : Request) : Subject :=
  let types := match q.format with
    | .contract => [0]
    | .scalar ts t => 1 :: ts.flatMap Adequacy.Descriptor.ty ++ Adequacy.Descriptor.ty t
    | .views t => 2 :: (q.inputs.map Arg.ty).flatMap Adequacy.Descriptor.ty ++ Adequacy.Descriptor.ty t
  let domain := Cert.le 8 q.inputs.length ++ q.inputs.flatMap argument
  let value := (q.value q.inputs).elim [0] (fun n => 1 :: Cert.le 8 n)
  ⟨.bir33 (33 :: types),q.image.entry,[q.platform,bytes q.binding],q.image.wire,[],
    q.image.wire,q.image.wire,domain,value,[]⟩

-- Reconstruct the public columns from the consumer's evaluated domain
-- and reference. A mismatch needs all 64 value bits. A trap needs only
-- the positive domain obligation. The descriptor fixes the typed point.
def columns (inside : Bool) (value expected : Option Nat) : Tests :=
  (inside,true) :: match expected with
    | none => []
    | some n => compareWord 64 value (some n)

def query (q : Request) (expected : Option Nat) : Adequacy.Query Inputs where
  subject := q.subject
  witness := q.inputs
  points := []
  encode := Immutable.scalars
  required := (· = q.inputs)
  tests := fun x => columns (q.domain x) (q.value x) expected
  correct := fun x => q.domain x = true ∧ ∀ n, expected = some n → q.value x = some n

def statement (q : Request) (expected : Option Nat) : Native.NativeStatement :=
  let ps := (query q expected).job.root
  ⟨q.subject,[⟨[],[⟨ps,(List.range (ps.length-1)).toArray,#[]⟩]⟩]⟩

def role : Format → Role
  | .views _ => .views
  | .scalar .. => .point
  | .contract => .scalar

def requestProof (q : Request) (h : Record) : Adequacy.Replay :=
  ⟨q.subject,q.budget,h.statement,.okp1 h.proof⟩

def authorize (q : Request) (h : Record) : Bool :=
  if q.format = .contract then
    decide (q.domain q.inputs = true ∧ q.value q.inputs = none ∧ h.expected = none ∧
      h.claim = "" ∧ h.statement = [] ∧ h.proof = [])
  else
    let p : Pin := ⟨role q.format,statement q h.expected,h.claim⟩
    p.check h.statement && (q.value q.inputs).all (· < 2^64) &&
      h.expected.all (· < 2^64) && (requestProof q h).check (query q h.expected).job

variable {q : Request} {h : Record} {m : V31.Module} {i : Config} {raw : Bytes}

theorem authorized (ok : authorize q h) :
    q.domain q.inputs = true ∧ ∀ n, h.expected = some n → q.value q.inputs = some n := by
  unfold authorize at ok
  split at ok
  · obtain ⟨inside,_,no,_⟩ := of_decide_eq_true ok
    exact ⟨inside,fun n eq => by rw [no] at eq; contradiction⟩
  obtain ⟨ok,replayed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,left⟩ := Bool.and_eq_true_iff.mp ok
  have all := (query q h.expected).exhaustive (by rintro _ rfl; exact .head _)
  apply ((query q h.expected).sound replayed rfl all ?_).2 q.inputs rfl
  rintro _ rfl agree
  change Adequacy.Agree (columns (q.domain q.inputs) (q.value q.inputs) h.expected) at agree
  refine ⟨agree (q.domain q.inputs,true) List.mem_cons_self,?_⟩
  intro n eq
  rw [eq,columns] at agree
  rw [eq] at right
  have fit : ∀ v, q.value q.inputs = some v → v < 2^64 := by
    intro v read
    rw [read] at left
    exact of_decide_eq_true left
  obtain ⟨v,a,b⟩ := OathKernel.BIR.Visits.compare_exact (k := 64) (y := some n) fit
    (by rintro _ e; cases e; exact of_decide_eq_true right)
    (fun p mem => agree p (List.mem_cons_of_mem _ mem))
  exact a.trans b.symm

-- The input belongs to the consumer, including the distinction between
-- full signed patterns in OCV1 and nonnegative mathematical words.
private def words (l : Scalar.Layout) (xs : Inputs) (mode : Mode) : Option Config := do
  guard (xs.all fun x => x matches .u64 _)
  let ns := xs.map Arg.value
  let types := l.params.map fun (_,t) => if mode = .contract ∧ t = .i64 then Ty.u64 else t
  guard (Scalar.witnessOk types ns)
  return Scalar.start l (Scalar.values ns) mode

def initial (q : Request) (m : V31.Module) : Option Config := do
  guard (Validate.plainEntry m)
  match q.format with
  | .contract => words (← Scalar.layout m q.image.name) q.inputs .contract
  | .scalar ts result =>
    let sig ← Scalar.layout m q.image.name
    guard (sig.params.map Prod.snd = ts ∧ sig.result = result)
    words sig q.inputs .frozen
  | .views result =>
    let p ← Immutable.decode q.image.bytes
    guard (p.main.name = q.image.name ∧ p.main.result = result ∧
      p.main.params = q.inputs.map Arg.ty ∧ q.inputs.all Arg.valid = true)
    return Immutable.start q.inputs

-- Wire locations count frames. Packet semantics uses definition IDs.
private def resolve (m : V31.Module) (site : Location) : Option Location := do
  return ((← V31.nth m.frames site.1).fn.id,site.2)

def attributed (m : V31.Module) (actual : Result) : Result → Bool
  | .normal n => decide (actual = .normal n)
  | .trap k site clause =>
    (resolve m site).any fun atSite => (clause.mapM (resolve m)).any fun failed =>
      decide (actual = .trap k atSite failed)

def header (q : Request) (h : Record) :=
  decide (h.format = q.format ∧ h.binding = q.binding ∧ h.inputs = q.inputs ∧
    q.steps ≤ 100000 ∧ q.budget ≤ GraphCheck.workCap)

def observe (q : Request) (h : Record) (m : V31.Module) (i : Config) :=
  (OCV.run m.image.code q.steps i).any fun actual =>
    (OCV.Point.mk h.inputs h.expected actual).valid &&
      match h.observation with
      | some proposed => attributed m actual proposed
      | none => decide (q.format = .contract)

def check (q : Request) (raw : Bytes) : Bool :=
  (q.format.decode raw).any fun h => header q h && authorize q h &&
    (V31.decodeModule q.image.bytes).any fun m => decide (m.target = Adequacy.octets q.platform) &&
      (initial q m).any fun i => observe q h m i

structure Inspected (q : Request) (raw : Bytes) (h : Record) (m : V31.Module) (i : Config)
    (actual : Result) : Prop where
  decoded : q.format.decode raw = some h
  selected : header q h
  authority : authorize q h
  linked : V31.decodeModule q.image.bytes = some m
  platform : m.target = Adequacy.octets q.platform
  start : initial q m = some i
  run : OCV.run m.image.code q.steps i = some actual
  valid : (OCV.Point.mk h.inputs h.expected actual).valid
  reported : ∀ r, h.observation = some r → attributed m actual r

theorem inspected (ok : check q raw) : ∃ h m i r, Inspected q raw h m i r := by
  obtain ⟨h,decoded,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨before,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨select,auth⟩ := Bool.and_eq_true_iff.mp before
  obtain ⟨m,linked,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨target,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,start,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨r,run,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨valid,report⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨h,m,i,r,decoded,select,auth,linked,of_decide_eq_true target,start,run,valid,?_⟩
  intro proposed hit
  rw [hit] at report
  exact report

-- A successful contract allows denial. A mathematical or view claim
-- requires a normal return and, when selected, the specified value.
def Satisfies (q : Request) (e : Exit) :=
  (q.format = .contract ∧ e = .denied) ∨
  ∃ n, e = .returned (.word n) ∧ ∀ a, q.value q.inputs = some a → n = a

variable {r : Result}

theorem Inspected.refutes (a : Inspected q raw h m i r) :
    q.domain q.inputs = true ∧
    (∃ e s w, Execution m.image.code i e ∧ Reachable m.image.code i (.stop s e,w) ∧
      OCV.stopped m.image.code s e = some r) ∧
    ∀ e, Execution m.image.code i e → ¬ Satisfies q e := by
  obtain ⟨inside,value⟩ := authorized a.authority
  have path := OCV.run_sound a.run .start
  refine ⟨inside,path,?_⟩
  obtain ⟨exit,s,_,fin,_,stop⟩ := path
  intro e run
  rw [← fin.deterministic run] at stop
  rintro (⟨_,rfl⟩ | ⟨n,rfl,good⟩)
  · contradiction
  have eq : Result.normal n = r := Option.some.inj stop
  have valid := a.valid
  rw [← eq,OCV.Point.valid] at valid
  cases expected : h.expected with
  | none => rw [expected] at valid; contradiction
  | some want =>
    rw [expected] at valid
    exact of_decide_eq_true (show decide (want ≠ n) = true from valid) (good want (value _ expected)).symm

theorem refutation (ok : check q raw) :
    ∃ h m i r, Inspected q raw h m i r ∧ q.domain q.inputs = true ∧
      (∃ e, Execution m.image.code i e) ∧ ¬ ∃ e, Execution m.image.code i e ∧ Satisfies q e := by
  obtain ⟨h,m,i,r,a⟩ := inspected ok
  obtain ⟨inside,⟨e,_,_,run,_⟩,bad⟩ := a.refutes
  exact ⟨h,m,i,r,a,inside,⟨e,run⟩,fun ⟨_,fin,yes⟩ => bad _ fin yes⟩

theorem contract_refuted (ok : check q raw) (kind : q.format = .contract) :
    ∃ h m i r, Inspected q raw h m i r ∧ ¬ Scalar.Total m.image.code i := by
  obtain ⟨h,m,i,r,a⟩ := inspected ok
  have auth := a.authority
  rw [authorize,ite_eq_left kind] at auth
  have none := (of_decide_eq_true auth).2.1
  refine ⟨h,m,i,r,a,?_⟩
  rintro ⟨e,run,good⟩
  apply a.refutes.2.2 _ run
  cases e with
  | denied => exact .inl ⟨kind,rfl⟩
  | returned v =>
    cases v with
    | word n =>
      exact .inr ⟨n,rfl,fun _ value => by rw [none] at value; contradiction⟩
    | _ => contradiction
  | _ => contradiction

theorem scalar_refuted (ok : check q raw) (kind : q.format = .scalar ts result)
    (value : q.value q.inputs = some n) :
    ∃ h m l r, Inspected q raw h m (Scalar.start l (Scalar.values (q.inputs.map Arg.value)) .frozen) r ∧
      Scalar.layout m q.image.name = some l ∧
      ¬ Execution m.image.code (Scalar.start l (Scalar.values (q.inputs.map Arg.value)) .frozen)
        (.returned (.word n)) := by
  obtain ⟨h,m,i,r,a⟩ := inspected ok
  have start := a.start
  unfold initial at start
  obtain ⟨_,_,start⟩ := Option.bind_eq_some_iff.mp start
  rw [kind] at start
  obtain ⟨l,sig,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,start⟩ := Option.bind_eq_some_iff.mp start
  unfold words at start
  obtain ⟨_,_,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp start
  have same : Scalar.start l (Scalar.values (q.inputs.map Arg.value)) .frozen = i := Option.some.inj eq
  subst i
  exact ⟨h,m,l,r,a,sig,fun run => a.refutes.2.2 _ run
    (.inr ⟨n,rfl,fun _ want => Option.some.inj (value.symm.trans want)⟩)⟩

-- Lift a point refutation to exclusion of every positive proof of the
-- consumer's original view specification at the same linked image.
theorem views_refuted {s : LoopsAdequacy.View.Spec} (ok : check q raw)
    (kind : q.format = .views s.result) (inside : s.required q.inputs)
    (spec : ∀ n, s.post q.inputs n → ∀ a, q.value q.inputs = some a → n = a) :
    LoopsAdequacy.View.Rejected s q.image := by
  obtain ⟨h,m,i,r,a⟩ := inspected ok
  have start := a.start
  unfold initial at start
  obtain ⟨_,_,start⟩ := Option.bind_eq_some_iff.mp start
  rw [kind] at start
  obtain ⟨p,read,start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp start
  have same : Immutable.start q.inputs = i := Option.some.inj eq
  obtain ⟨_,dec,_,code⟩ := Immutable.decoded read
  cases Option.some.inj (a.linked.symm.trans dec)
  obtain ⟨_,⟨e,_,_,fin,_⟩,bad⟩ := a.refutes
  rw [← same,← code] at fin
  apply LoopsAdequacy.View.reject read inside fin
  rintro n post rfl
  rw [same,code] at fin
  exact bad _ fin (.inr ⟨n,rfl,spec n post⟩)

theorem malformed (bad : q.format.decode raw = none) : check q raw = false := by
  rw [check,bad]; rfl

theorem changed_header (read : q.format.decode raw = some h) (bad : ¬ header q h) :
    check q raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,a⟩ := inspected ok
  cases Option.some.inj (read.symm.trans a.decoded)
  exact bad a.selected

theorem wrong_binding (read : q.format.decode raw = some h) (bad : h.binding ≠ q.binding) :
    check q raw = false :=
  changed_header read fun pass => bad (of_decide_eq_true pass).2.1

theorem forged_claim (read : q.format.decode raw = some h) (kind : q.format ≠ .contract)
    (bad : (role q.format).hash (statement q h.expected) ≠ some h.claim) : check q raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,a⟩ := inspected ok
  cases Option.some.inj (read.symm.trans a.decoded)
  have auth := a.authority
  rw [authorize,ite_eq_right kind] at auth
  simp only [Bool.and_eq_true] at auth
  exact bad (binding auth.1.1.1).digest

theorem wrong_trap (read : q.format.decode raw = some h) (dec : V31.decodeModule q.image.bytes = some m)
    (start : initial q m = some i) (run : OCV.run m.image.code q.steps i = some r)
    (hit : h.observation = some (.trap k site clause))
    (bad : ¬ attributed m r (.trap k site clause)) : check q raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,a⟩ := inspected ok
  cases Option.some.inj (read.symm.trans a.decoded)
  cases Option.some.inj (dec.symm.trans a.linked)
  cases Option.some.inj (start.symm.trans a.start)
  cases Option.some.inj (run.symm.trans a.run)
  exact bad (a.reported _ hit)

end OathKernel.Replay.Counter
