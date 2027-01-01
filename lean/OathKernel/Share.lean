import OathKernel.Cert

/- A pool can be filled by any producer. Even the index lists, module
   headers and claimed subjects are untrusted. Reconstruct both streams
   and run a fresh job on each path through the shared frames. -/
namespace OathKernel.Share
open GraphCheck JobAdapter

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

abbrev Pool := Array Codec.Streams

structure FrameRef where
  header : Bytes
  index : Nat

structure Route where
  subject : Subject
  steps : List FrameRef

structure Consumer where
  job : ByteJob
  budget : Nat
  book : Cert.Book

def expand_shared (pool : Pool) (route : Route) : Option Codec.Streams := do
  if pool.size > 2 * frameCap ∨ route.steps.length > frameCap then none else
    let pairs ← route.steps.mapM fun step => do
      let x ← pool[step.index]?
      some (step.header,x)
    let size := pairs.foldl (fun n p => n + p.1.length + Codec.size p.2) 0
    if size > byteCap then none else
      some (pairs.flatMap (fun p => p.1 ++ p.2.1),pairs.flatMap (fun p => p.2.2))

def check_shared (c : Consumer) (pool : Pool) (route : Route) : Option Cert.Report := do
  if route.subject = c.job.expected ∧ Cert.valid route.subject c.book then
    let x ← expand_shared pool route
    let e ← checkJob c.job route.subject c.budget x.1 x.2 (Cert.permit c.book)
    some (Cert.report c.book e)
  else none

structure Bound (c : Consumer) (pool : Pool) (route : Route) (r : Cert.Report)
    (proof : Bytes) (e : Evidence) : Prop where
  subject : route.subject = c.job.expected
  expanded : expand_shared pool route = some (c.job.consumerPin,proof)
  checked : checkGraph c.budget c.job.consumerPin proof = some e
  inputs : e.inputs = (c.job.consumerPin,proof)
  root : body e.last.frame.publicRows = c.job.root
  paid : e.state.batch.ticks ≤ c.budget
  book : Cert.valid route.subject c.book
  ordered : r.residual = e.residual
  unique : r.residual.Nodup
  paths : ∀ l, l ∈ r.residual ↔ Exposed e.reg.net e.root l
  permitted : ∀ l ∈ r.residual, l ∈ c.book
  mask : r.mask = Cert.grantMask c.book r.residual
  exactBits : ∀ i l, position c.book i = some l → (hit r.mask i = true ↔ l ∈ r.residual)

variable {a b : Consumer} {pool : Pool} {x y : Route} {r s : Cert.Report}

theorem checked_path (ok : check_shared a pool x = some r) :
    ∃ proof e, Bound a pool x r proof e := by
  unfold check_shared at ok
  split at ok
  next binding =>
    obtain ⟨⟨pin,proof⟩,expanded,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨e,job,ok⟩ := Option.bind_eq_some_iff.mp ok
    have eq : Cert.report a.book e = r := Option.some.inj ok
    subst r
    change checkJob a.job x.subject a.budget pin proof (Cert.permit a.book) = some e at job
    unfold checkJob at job
    split at job
    · nomatch job
    next same =>
      have literal : pin = a.job.consumerPin :=
        Decidable.of_not_not (fun ne => same (.inr (.inl ne)))
      subst pin
      obtain ⟨v,replay,job⟩ := Option.bind_eq_some_iff.mp job
      split at job
      next checks =>
        have sameEvidence : v = e := Option.some.inj job
        subst v
        obtain ⟨d,_,paid,_,unique,paths,_⟩ := graph_sound replay
        exact ⟨proof,e,binding.1,expanded,replay,d.exactInputs,checks.1,paid,binding.2,
          rfl,unique,paths,fun l h => of_decide_eq_true (List.all_eq_true.mp checks.2 l h),
          rfl,fun _ _ h => Cert.mask_at binding.2.1 h⟩
      nomatch job
  nomatch ok

theorem too_many_grants (over : 64 < a.book.length) :
    check_shared a pool x = none := by
  unfold check_shared
  exact ite_eq_right (fun h => Nat.not_lt_of_le h.2.1 over)

theorem wrong_subject (wrong : x.subject ≠ a.job.expected) :
    check_shared a pool x = none := by
  unfold check_shared
  exact ite_eq_right (fun h => wrong h.1)

-- This holds even when x.steps = y.steps and the two ordered residual
-- lists are identical. Switching just the subject must fail both ways.
theorem consumer_isolation (distinct : a.job.expected ≠ b.job.expected)
    (left : check_shared a pool x = some r) (right : check_shared b pool y = some s) :
    (∃ proof e, Bound a pool x r proof e) ∧ (∃ proof e, Bound b pool y s proof e) ∧
    check_shared a pool {x with subject := y.subject} = none ∧
    check_shared b pool {y with subject := x.subject} = none := by
  obtain ⟨p,e,l⟩ := checked_path left
  obtain ⟨q,f,h⟩ := checked_path right
  exact ⟨⟨p,e,l⟩,⟨q,f,h⟩,wrong_subject (fun eq => distinct (eq.symm.trans h.subject)),
    wrong_subject (fun eq => distinct (l.subject.symm.trans eq))⟩

end OathKernel.Share
