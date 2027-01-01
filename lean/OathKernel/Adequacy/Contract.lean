import OathKernel.Adequacy.Scalar
import Oath.BIR.Generic.ScalarContract
import Oath.BIR.Validate

namespace OathKernel.Adequacy
open Oath.BIR Oath.BIR.Generic Scalar
open OathKernel.BIR.Visits (Tests)
set_option backward.match.sparseCases false

-- Prefix encodings in the consumer descriptor. Keep both halves of a
-- clause, the widths, and the complete ordered admission witness.
namespace Descriptor

def number (n : Nat) := Cert.blob (Cert.le (n.log2 / 8 + 1) n)

def ty : Ty → Bytes
  | .unit => [0]
  | .bool => [1]
  | .u8 => [8]
  | .u16 => [16]
  | .u32 => [32]
  | .u64 => [64]
  | .i64 => [65]
  | .pair => [2]
  | .view none => [3]
  | .view (some n) => 4 :: number n
  | .bytes n => 5 :: number n

abbrev Expr := Sum Pred Num

def emit : Expr → Bytes × List Expr
  | .inl (.lit b) => ([if b then 1 else 0],[])
  | .inl (.eq a b) => ([2],[.inr a,.inr b])
  | .inl (.le a b) => ([3],[.inr a,.inr b])
  | .inl (.lt a b) => ([4],[.inr a,.inr b])
  | .inl (.fits t a) => (5 :: ty t,[.inr a])
  | .inl (.neg a) => ([6],[.inl a])
  | .inl (.both a b) => ([7],[.inl a,.inl b])
  | .inl (.choose a b c) => ([8],[.inl a,.inl b,.inl c])
  | .inr (.input i) => (0 :: number i,[])
  | .inr (.lit n) => (1 :: number n,[])
  | .inr (.add a b) => ([2],[.inr a,.inr b])
  | .inr (.sub a b) => ([3],[.inr a,.inr b])
  | .inr (.mul a b) => ([4],[.inr a,.inr b])
  | .inr (.half a) => ([5],[.inr a])
  | .inr (.div a b) => ([6],[.inr a,.inr b])
  | .inr (.rem a b) => ([7],[.inr a,.inr b])
  | .inr (.narrow w a) => (8 :: number w,[.inr a])
  | .inr (.zip op w a b) => ((if op then 9 else 10) :: number w,[.inr a,.inr b])
  | .inr (.shl w a b) => (11 :: number w,[.inr a,.inr b])
  | .inr (.shr a b) => ([12],[.inr a,.inr b])

private abbrev Cursor := List Expr × List Bytes

private def step : Cursor → Cursor
  | ([],rev) => ([],rev)
  | (node :: rest,rev) =>
    let (bs,children) := emit node
    (children ++ rest,bs :: rev)

-- Double the traversal allowance at each level, stopping on an empty
-- stack. Each step writes at least one byte, so an exhausted traversal
-- already exceeds the available space in the native envelope.
def pred (p : Pred) : Bytes :=
  let twice := fun (f : Cursor → Cursor) (s : Cursor) => if s.1.isEmpty then s else f (f s)
  let out := Nat.repeat twice GraphCheck.byteCap.log2 step ([.inl p],[])
  out.2.reverse.flatten

def clause (c : Clause) := pred c.defined ++ pred c.value

def promise : Promise → Bytes
  | .any => [0]
  | .predicate c => 1 :: clause c
  | .mean => [2]
  | .firstHit n none => 3 :: number n
  | .firstHit n (some c) => 4 :: (number n ++ clause c)

end Descriptor

namespace Contracts

def first (n : Nat) (x : Inputs) (i : Nat) : Bool :=
  decide (i ≤ n) && (List.range i).all (fun j => decide (x j = 0)) &&
    decide (i < n → 0 < x i)

theorem first_read (ok : first n x i = true) : Loops.FirstHit n x i := by
  obtain ⟨h,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨le,miss⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true le,fun j lt =>
    of_decide_eq_true (List.all_eq_true.mp miss j (List.mem_range.mpr lt)),of_decide_eq_true hit⟩

def result (x : Inputs) (v : Nat) : Inputs := fun | 0 => v | i+1 => x i

def post (x : Inputs) (n : Nat) : Promise → Bool
  | .any => true
  | .predicate c => decide (c.eval (result x n) = some true)
  | .mean => decide (x 0 ≤ n ∧ n < x 1 ∧ n = (x 0+x 1)/2 ∧ n+n ≤ x 0+x 1 ∧ x 0+x 1 < n+n+2)
  | .firstHit k none => first k x n
  | .firstHit k (some c) => first k x n && decide (c.eval (result x n) = some true)

theorem post_read (ok : post x n p = true) : Promise.holds x n p := by
  cases p with
  | any => trivial
  | predicate | mean =>
    rw [post] at ok
    have yes := of_decide_eq_true ok
    exact yes
  | firstHit _ c =>
    cases c with
    | none => exact first_read ok
    | some =>
      obtain ⟨hit,yes⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨first_read hit,of_decide_eq_true yes⟩

-- All tuples of the indicated word widths, padded by zero after the
-- last argument. There is no fallthrough from a failed precondition
-- evaluation to an exclusion.
def tuples (ts : List Ty) : List Inputs :=
  ts.foldr (fun t rest => (List.range (2^t.bits)).flatMap fun n =>
    rest.map (fun xs => result xs n)) [fun _ => 0]

theorem tuples_cover (valid : Represents ts x) : x ∈ tuples ts := by
  induction ts generalizing x with
  | nil => exact List.mem_singleton.mpr (funext fun i => valid.2 i (Nat.zero_le _))
  | cons t ts ih =>
    let tail := fun i => x (i+1)
    have rest : Represents ts tail :=
      ⟨fun i u h => valid.1 (i+1) u h,fun i h => valid.2 (i+1) (Nat.succ_le_succ h)⟩
    rw [tuples,List.foldr_cons]
    exact List.mem_flatMap.mpr ⟨x 0,List.mem_range.mpr (valid.1 0 t rfl),
      List.mem_map.mpr ⟨tail,ih rest,by funext i; cases i <;> rfl⟩⟩

variable (c : Contract) (a : Link)

def tests (x : Inputs) : Tests :=
  let answer := observe .contract x a.path
  let inside := c.pre.value.eval x
  [(c.pre.defined.eval x,true), (answer.normal,inside), (answer.excluded,!inside),
   (if answer.normal then decide (answer.value < 2^c.result.bits) &&
      post x answer.value c.post else true,true)]

def Point (x : Inputs) :=
  c.Point a.image a.signature x ∧
  (c.pre.eval x = some true → ∃ n, n < 2^c.result.bits ∧
    Execution a.image.image.code (start a.signature x .contract) (.returned (.word n)) ∧
    c.post.holds x n)

theorem point {p : Program} (link : Linked p c.name a) (shape : c.shape a.signature)
    (x : Inputs) (valid : Represents c.params x) (ok : Agree (tests c a x)) : Point c a x := by
  let answer := observe .contract x a.path
  have small : InBounds (a.signature.params.map Prod.snd) x := shape.1.symm ▸ valid.1
  have defined : c.pre.defined.eval x = true := ok _ (.head _)
  have normal : answer.normal = c.pre.value.eval x := ok _ (.tail _ (.head _))
  have denied : answer.excluded = !c.pre.value.eval x := ok _ (.tail _ (.tail _ (.head _)))
  have bound : (if answer.normal then decide (answer.value < 2^c.result.bits) &&
      post x answer.value c.post else true) = true := ok _ (.tail _ (.tail _ (.tail _ (.head _))))
  have ret (yes : c.pre.eval x = some true) : ∃ n, n < 2^c.result.bits ∧
      Execution a.image.image.code (start a.signature x .contract) (.returned (.word n)) ∧
      c.post.holds x n := by
    rw [Clause.eval,ite_eq_left defined] at yes
    have h := normal.trans (Option.some.inj yes)
    rw [ite_eq_left h] at bound
    obtain ⟨range,promised⟩ := Bool.and_eq_true_iff.mp bound
    exact ⟨_,of_decide_eq_true range,reconstruct_sound link.2.2 small (Answer.returns h),
      post_read promised⟩
  refine ⟨⟨defined,?_,?_,?_⟩,ret⟩
  · intro yes
    obtain ⟨n,_,run,good⟩ := ret yes
    exact ⟨n,run,good⟩
  · intro no
    rw [Clause.eval,ite_eq_left defined] at no
    rw [Option.some.inj no] at denied
    exact reconstruct_sound link.2.2 small (Answer.denies denied)
  · intro refused
    rw [Clause.eval,ite_eq_left defined]
    cases yes : c.pre.value.eval x with
    | false => rfl
    | true =>
      obtain ⟨_,_,run,_⟩ := ret (by rw [Clause.eval,ite_eq_left defined,yes])
      have wrong := run.deterministic refused
      contradiction

-- Source claims bind the supplied source and its linked image together.
-- The operational conclusion concerns that image; lowering is separate.
def subject (p : Program) (source : Option Bytes) : Subject :=
  let domain := [if c.wide then 1 else 0] ++ Descriptor.number c.params.length ++
    c.params.flatMap Descriptor.ty ++ Descriptor.clause c.pre ++ c.witness.flatMap Descriptor.number
  let observation := Descriptor.ty c.result ++ Descriptor.promise c.post
  let target := if source.isSome then JobTarget.sourceFragment else .bir33 [33,1]
  ⟨target,c.name.map UInt8.ofNat,source.toList,p.wire,[],p.wire,p.wire,domain,observation,[]⟩

def query (p : Program) (source : Option Bytes) (points : List Inputs) : Query Inputs where
  subject := subject c p source
  witness := values c.witness
  points := points
  encode := id
  required := Represents c.params
  tests := tests c a
  correct := Point c a

def ready : Bool :=
  c.inScope && decide (c.shape a.signature) && Validate.plainEntry a.image &&
    decide (c.pre.eval (values c.witness) = some true)

theorem prepared (h : ready c a = true) :
    c.shape a.signature ∧ Represents c.params (values c.witness) ∧
    c.pre.eval (values c.witness) = some true := by
  simp only [ready,Contract.inScope,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.2,witness_represents h.1.1.1.1.2,h.2⟩

end Contracts

open Contracts

-- Limit materialization of the Cartesian product. Larger signatures
-- can supply a proved cover to checked_contract_on below.
def checkContract (c : Contract) (p : Program) (source : Option Bytes) (r : Replay) : Bool :=
  (p.recover c.name).any fun a =>
    ready c a && decide ((c.params.map Ty.bits).sum ≤ 16) &&
    r.check (query c a p source (tuples c.params)).job

structure ContractResult (c : Contract) (p : Program) (source : Option Bytes)
    (r : Replay) (a : Link) : Prop where
  subject : r.actual = Contracts.subject c p source
  linked : Linked p c.name a
  adequate : c.Adequate a.image a.signature
  point : ∀ x, Represents c.params x → Point c a x

theorem checked_contract_on {c : Contract} {p : Program} {r : Replay} {a : Link}
    (found : p.recover c.name = some a) (ok : ready c a = true)
    (all : (query c a p source points).Covers)
    (replay : r.check (query c a p source points).job = true) :
    ContractResult c p source r a := by
  obtain ⟨shape,valid,live⟩ := prepared c a ok
  have link := recovered found
  obtain ⟨same,each⟩ := (query c a p source points).sound replay valid all (point c a link shape)
  have good : ∀ x, Represents c.params x → Point c a x := each
  exact ⟨same,link,⟨shape,fun x h => (good x h).1,
    valid,live,(good _ valid).1.returns live⟩,good⟩

theorem native_checked_contract {c : Contract} {p : Program} {r : Replay}
    (ok : checkContract c p source r = true) : ∃ a, ContractResult c p source r a := by
  obtain ⟨a,found,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨head,replay⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨a,checked_contract_on found (Bool.and_eq_true_iff.mp head).1
    (Query.exhaustive _ fun _ h => .tail _ (tuples_cover h)) replay⟩

theorem native_checked_source {c : Contract} {p : Program} {r : Replay}
    (ok : checkContract c p (some src) r = true) :
    r.actual.linked = [src] ∧ r.actual.original = p.wire ∧
    ∃ m l t, V31.decodeModule (octets p.wire) = some m ∧
      Recursion.Side.Linked m c.name p.fuel (.scalar l t) ∧ c.Adequate m l := by
  obtain ⟨a,h⟩ := native_checked_contract ok
  rw [h.subject]
  exact ⟨rfl,rfl,_,a.signature,a.path,h.linked.1,h.linked.2,h.adequate⟩

end OathKernel.Adequacy
