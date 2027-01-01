import OathKernel.Native
import OathKernel.Expressiveness

/- The consumer chooses the ordered images, entry points and specification
   identifiers. All decoders below read the octets of these same images.
   The proof supplies neither an interpretation nor a program. -/
namespace OathKernel.LoopsAdequacy
open Native Expressiveness

set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Image where
  entry : Bytes
  wire : Bytes

def Image.name (a : Image) := a.entry.map UInt8.toNat
def Image.bytes (a : Image) := a.wire.map UInt8.toNat

structure Selection where
  domain : Bytes
  observation : Bytes

-- The relation slot is also the wire discriminator.
abbrev Family := Fin 3
def Family.loop : Family := 0
def Family.calls : Family := 1
def Family.views : Family := 2

theorem Family.cases {P : Family → Prop} (f : Family)
    (loop : P .loop) (calls : P .calls) (views : P .views) : P f := by
  cases f using Fin.cases
  · exact loop
  case succ i =>
    cases i using Fin.cases
    · exact calls
    case succ i =>
      cases i using Fin.cases
      · exact views
      case succ j => exact j.elim0

def subject (family : Family) (request : Selection) (a : Image) (other : Option Image := none) :
    Subject :=
  let b := other.getD a
  ⟨.bir33 [UInt8.ofNat family.val],a.entry,other.toList.flatMap (fun x => [x.entry,x.wire]),
    a.wire,[],b.wire,b.wire,request.domain,request.observation,[]⟩

-- Use a separate public relation number for each family. Reuse the
-- checked paramorphic induction proof up to its universal conclusion.
-- Instantiate it at the start's depth variable, then discharge the
-- implication with the consumer's base and successor obligations:
--   P(nil) ∧ (∀ k, P(k) → P(succ k))  ⊢  P(foldDepth(x)).
private def renameAtom (f : Family) (r : Row) : Row :=
  if r.op = 15 then {r with b := f.val} else r

def publicRows (f : Family) :=
  Continuations.witness.rows.dropLast.map (renameAtom f) ++ [{op := 17, a := 16, b := 8}]

open Expressiveness.Wire in
def graph (f : Family) : Witness :=
  let w := Continuations.witness
  let qs := w.proofRows.dropLast.map (renameAtom f) ++ [
    -- Plugs 44..50 substitute the input variable in the induction result.
    plug 2 2 0 2, plug 0 0 0 2, plug 6 6 0 2, liftPlug 7 7 44 45 46,
    liftPlug 8 8 47, plug 16 16 0 2, liftPlug 17 17 49 48,
    {op := 49, a := 1, b := 17, c := 28, e := 50},
    {op := 34, a := 16, b := 1}, {op := 64, a := 16, b := 17, c := 30, d := 29},
    {op := 33, a := 16, b := 16}, {op := 67, a := 16, b := 8, c := 31, d := 32},
    {op := 31, a := 33}]
  ⟨publicRows f,qs⟩

def statement (f : Family) (a : Subject) : NativeStatement :=
  let ps := publicRows f
  ⟨a,[⟨[],[⟨ps, (List.range (ps.length - 1)).toArray, #[]⟩]⟩]⟩

theorem closed (f : Family) : (graph f).Replays := by
  cases f using Family.cases <;> decide +kernel

-- Evidence is always checked against a freshly constructed statement.
-- The two formats have different result types and the same semantic goal.
inductive Replay (f : Family) (expected actual : Subject) : Prop where
  | okp1 {budget raw e} (ok : replayNativeOKP1 (statement f expected) actual budget raw = some e)
  | okc1 {budget raw r} (ok : replayNativeOKC1 (statement f expected) actual budget raw = some r)

theorem Replay.exact (ok : Replay f expected actual) : actual = expected := by
  cases ok with
  | okp1 h => exact (replayNativeOKP1_exact_binding h).2.subject
  | okc1 h =>
    obtain ⟨_,_,_,_,_,binding,_⟩ := replayNativeOKC1_exact_binding h
    exact binding.subject

-- A stage describes the continuation replies available at a particular
-- depth. Its interpretation ranges over every required start. The
-- consumer can therefore instantiate one proof at different depths.
structure Task (X : Type) where
  required : X → Prop
  depth : X → Nat
  stage : X → Nat → Prop
  result : X → Prop

namespace Task
variable {X : Type} (t : Task X)

def level (k : Tree) := ∀ x, t.required x → t.stage x (Collections.length k)

def job (f : Family) (a : Subject) : Job X where
  expected := a
  consumerPin := Job.singlePin (publicRows f)
  root := publicRows f
  η := fun i k => i = f.val ∧ t.level k
  permitted := fun _ => False
  required := t.required
  represents := fun x ρ => ρ.1 0 = Collections.unary (t.depth x)
  correct := fun b x => b = a ∧ t.result x

structure Steps (t : Task X) : Prop where
  live : ∃ x, t.required x
  base : ∀ x, t.required x → t.stage x 0
  next : ∀ x, t.required x → ∀ k, t.stage x k → t.stage x (k+1)
  finish : ∀ x, t.required x → t.stage x (t.depth x) → t.result x

variable {t} {f : Family} {a actual : Subject}

theorem coverage (steps : t.Steps) : (t.job f a).Coverage := by
  intro x req
  refine ⟨plain (fun _ => Collections.unary (t.depth x)), rfl, ?_⟩
  change (f.val = f.val ∧ t.level .nil) ∧
    (∀ k, (f.val = f.val ∧ t.level k) → f.val = f.val ∧ t.level (.fork .nil k))
  exact ⟨⟨rfl,steps.base⟩,fun k h => ⟨rfl,fun y valid =>
    steps.next y valid (Collections.length k) (h.2 y valid)⟩⟩

theorem admission (steps : t.Steps) : (t.job f a).Admission := by
  obtain ⟨x,h⟩ := steps.live
  obtain ⟨ρ,rep,pre⟩ := coverage (f := f) (a := a) steps x h
  exact ⟨x,ρ,h,rep,pre⟩

theorem adequacy (steps : t.Steps) : (t.job f a).Adequacy := by
  intro x ρ req rep _ conclusion
  change ρ.1 0 = Collections.unary (t.depth x) at rep
  change f.val = f.val ∧ t.level (Collections.sizeOfSpine (ρ.1 0)) at conclusion
  have localStage := conclusion.2 x req
  rw [rep,Collections.size_exact,Collections.length_unary,Collections.length_unary] at localStage
  exact ⟨rfl,steps.finish x req localStage⟩

theorem built : (statement f a).job = some (JobAdapter.describe (t.job f a)) := by
  -- The encoder reads the modules independently of the subject. Compute
  -- those bytes once with a closed subject, then recover the actual
  -- subject by the encoder's subject theorem.
  let project := fun b : JobAdapter.ByteJob => (b.consumerPin,b.root)
  have same : (statement f a).job.map project =
      (statement f Job.Advance.subject).job.map project := by
    simp only [NativeStatement.job,Option.map_map]
    rfl
  have bytes : (statement f a).job.map project =
      some (Job.singlePin (publicRows f),body (publicRows f)) := by
    rw [same]
    cases f using Family.cases <;> decide +kernel
  obtain ⟨⟨expected,pin,root⟩,ok,eq⟩ := Option.map_eq_some_iff.mp bytes
  have sub : expected = a := NativeStatement.job_subject ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  subst expected
  exact ok

theorem fit : Small (t.job f a).root := by
  apply GraphCheck.bounded_iff.mp
  cases f using Family.cases <;> rfl

theorem sound (steps : t.Steps) (replay : Replay f a actual) :
    ∀ x, t.required x → t.result x := by
  have all : ∀ x, (t.job f a).goal x := by
    cases replay with
    | okp1 h =>
      exact native_okp1_consumer_sound built fit (admission steps) (coverage steps) (adequacy steps) h
    | okc1 h =>
      exact native_okc1_consumer_sound built fit (admission steps) (coverage steps) (adequacy steps) h
  exact fun x valid => (all x valid).2

end Task
end OathKernel.LoopsAdequacy
