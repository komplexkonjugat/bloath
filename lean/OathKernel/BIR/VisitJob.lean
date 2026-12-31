import OathKernel.BIR.Columns

/- The consumer chooses every required start. The sequent compares the
   complete ordered batch, including the admission witness. A batch proves
   exactly its public domain; no sampling rule generalizes to other starts. -/
namespace OathKernel.BIR.Visits
open Oath.BIR.Generic GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000

structure Request where
  target : Bytes
  reference : Source
  candidate : Option Source
  result : B
  fuel : Option Nat
  required : List Input
  witness : Input
  answer : Nat

def Request.other (r : Request) := r.candidate.getD r.reference

def argument : Immutable.Arg → Bytes
  | .u32 n => 32 :: octets n
  | .u64 n => 64 :: octets n
  | .view e xs => (if e.isSome then [2] else [1]) ++ octets xs.length ++ xs.flatMap octets

def encodeInput : Input → Bytes
  | .word t n => 0 :: t.tag :: octets n
  | .pair32 i j => 2 :: (octets i ++ octets j)
  | .views xs => 1 :: (octets xs.length ++ xs.flatMap argument)

def Source.fields (s : Source) : List Bytes :=
  let method : UInt8 := match s.method with
    | .scalar => 0 | .loop => 1 | .recursive => 2 | .readonly => 3
  [method :: s.link.name,s.link.bytes,s.helper.elim [] (1 :: ·)]

def Request.subject (r : Request) : Subject :=
  let domain := octets (r.fuel.getD 0) ++ octets r.required.length ++
    r.required.flatMap encodeInput ++ encodeInput r.witness ++ octets r.answer
  ⟨.bir33 (2 :: r.target),r.reference.link.name,
    r.reference.fields ++ r.candidate.elim [] Source.fields,
    r.reference.link.bytes,[],r.other.link.bytes,r.other.link.bytes,domain,
    [r.result.tag,if r.candidate.isSome then 1 else 0],[]⟩

structure Programs where
  left : Program
  right : Program
  fuel : Nat

def prepare (r : Request) : Option Programs := do
  let k ← r.fuel
  if 0 < k ∧ k ≤ traversal ∧ r.witness ∈ r.required ∧ r.required.length ≤ 512 then
    let l ← recover r.target r.reference r.result
    let u ← recover r.target r.other r.result
    return ⟨l,u,k⟩
  else none

structure Prepared (r : Request) (p : Programs) : Prop where
  bound : r.fuel = some p.fuel
  positive : 0 < p.fuel
  live : r.witness ∈ r.required
  left : ∃ m, Linked r.target r.reference r.result p.left m
  right : ∃ m, Linked r.target r.other r.result p.right m

theorem prepare_exact (ok : prepare r = some p) : Prepared r p := by
  obtain ⟨k,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  next good =>
    obtain ⟨_,l,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,u,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨bound,good.1,good.2.2.1,recover_exact l,recover_exact u⟩
  contradiction

def result (t : B) (p : Program) (k : Nat) (x : Input) : Option Nat :=
  match evaluate p x k with
  | .returned n => if n < t.bound then some n else none
  | _ => none

theorem result_exact (ok : result t p k x = some n) :
    n < t.bound ∧ evaluate p x k = .returned n := by
  unfold result at ok
  split at ok
  next eq =>
    split at ok
    next small => cases ok; exact ⟨small,eq⟩
    contradiction
  contradiction

def tests (r : Request) (p : Programs) : Tests :=
  r.required.flatMap fun x => compareWord r.result.ty.width
    (result r.result p.left p.fuel x) (result r.result p.right p.fuel x)

def Returns (r : Request) (p : Programs) (x : Input) (n : Nat) :=
  n < r.result.bound ∧ evaluate p.left x p.fuel = .returned n ∧
    evaluate p.right x p.fuel = .returned n ∧
    (∃ m, Linked r.target r.reference r.result p.left m ∧ Normal p.left m x n) ∧
    (∃ m, Linked r.target r.other r.result p.right m ∧ Normal p.right m x n)

theorem returns_of_results (h : Prepared r p)
    (left : result r.result p.left p.fuel x = some n)
    (right : result r.result p.right p.fuel x = some n) : Returns r p x n := by
  obtain ⟨_,l⟩ := h.left
  obtain ⟨_,u⟩ := h.right
  obtain ⟨small,a⟩ := result_exact left
  have b := (result_exact right).2
  exact ⟨small,a,b,⟨_,l,evaluate_sound l a⟩,⟨_,u,evaluate_sound u b⟩⟩

theorem tests_adequate (h : Prepared r p) (ok : Agrees (tests r p))
    (mem : x ∈ r.required) : ∃ n, Returns r p x n := by
  have agree : Agrees (compareWord r.result.ty.width
      (result r.result p.left p.fuel x) (result r.result p.right p.fuel x)) :=
    fun pair pos => ok pair (List.mem_flatMap.mpr ⟨x,mem,pos⟩)
  obtain ⟨_,l,u⟩ := compare_exact (fun _ eq => (result_exact eq).1)
    (fun _ eq => (result_exact eq).1) agree
  exact ⟨_,returns_of_results h l u⟩

def job (r : Request) (p : Programs) : Job Input where
  expected := r.subject
  consumerPin := Job.singlePin (rows (tests r p))
  root := rows (tests r p)
  η := fun _ _ => False
  permitted := fun _ => False
  required := (· ∈ r.required)
  -- The closed formula contains all columns. Select the input by its
  -- public position; evaluation never reads a producer-supplied value.
  represents := fun x ρ => ρ = env (r.required.idxOf x)
  correct := fun s x => s = r.subject ∧ ∃ n, Returns r p x n

theorem coverage (r : Request) (p : Programs) : Job.Coverage (job r p) :=
  fun _ _ => ⟨_,rfl,(rows_read ..).1⟩

theorem admission (h : Prepared r p) : Job.Admission (job r p) :=
  ⟨_,_,h.live,rfl,(rows_read ..).1⟩

theorem adequacy (h : Prepared r p) : Job.Adequacy (job r p) :=
  fun _ _ mem _ _ claim => ⟨rfl,tests_adequate h ((rows_read ..).2 claim) mem⟩

structure Receipt where
  programs : Programs
  evidence : Evidence

def inspect (r : Request) (actual : Subject) (pin proof : Bytes) : Option Receipt := do
  let p ← prepare r
  let j := job r p
  if result r.result p.left p.fuel r.witness = some r.answer ∧
      result r.result p.right p.fuel r.witness = some r.answer ∧ bounded j.root then
    let e ← JobAdapter.checkJob (JobAdapter.describe j) actual workCap pin proof (fun _ => false)
    return ⟨p,e⟩
  else none

structure Inspected (r : Request) (s : Subject) (pin proof : Bytes) (t : Receipt) : Prop where
  read : prepare r = some t.programs
  witness : Returns r t.programs r.witness r.answer
  closed : t.evidence.residual = []
  accepted : Job.Accepted (job r t.programs) s workCap pin proof t.evidence

variable {r : Request} {s : Subject} {pin proof : Bytes} {t : Receipt}

theorem inspect_sound (ok : inspect r s pin proof = some t) : Inspected r s pin proof t := by
  obtain ⟨p,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨e,check,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have h := prepare_exact read
    obtain ⟨replay,binding,allowed⟩ := (JobAdapter.check_job_correspondence
      (j := job r p) (permit := fun _ => false) (bounded_iff.mp good.2.2)
      (fun _ => ⟨fun h => Bool.false_ne_true h,fun h => False.elim h⟩)).mp check
    have closed : e.residual = [] := by
      cases eq : e.residual with
      | nil => rfl
      | cons => exact False.elim (allowed _ (by rw [eq]; exact List.mem_cons_self))
    exact ⟨read,returns_of_results h good.1 good.2.1,closed,
      replay,binding,admission h,coverage r p,adequacy h,Job.noResidual _ closed⟩
  contradiction

theorem Inspected.all (h : Inspected r s pin proof t) (mem : x ∈ r.required) :
    ∃ n, Returns r t.programs x n := by
  obtain ⟨_,_,_,_,_,_,correct⟩ := Job.consumer_sound h.accepted
  exact (correct _ mem).2

-- A larger domain requires a coverage proof for the batches of *this*
-- request. Only the list of starts may vary; both links and fuel stay fixed.
theorem complete {domain : Input → Prop}
    (cover : ∀ x, domain x → ∃ xs a b t, x ∈ xs ∧
      inspect {r with required := xs} {r with required := xs}.subject a b = some t) :
    ∀ x, domain x → ∃ p n, r.fuel = some p.fuel ∧ Returns r p x n := by
  intro x hx
  obtain ⟨_,_,_,_,mem,ok⟩ := cover x hx
  have h := inspect_sound ok
  obtain ⟨_,run⟩ := h.all mem
  exact ⟨_,_,(prepare_exact h.read).bound,run⟩

end OathKernel.BIR.Visits
