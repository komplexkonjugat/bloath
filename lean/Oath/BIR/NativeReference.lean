import OathKernel.Adequacy.Specification

/- A full build pins the reference image hash and the statement separately.
   Reconstruct the job from both linked inputs, including the entry names,
   interval and admission witness, before checking the detached proof. -/
namespace Oath.BIR.NativeReference
open Generic Scalar OathKernel.Adequacy
open OathKernel.BIR.Visits (Agrees compareWord digits)
set_option backward.match.sparseCases false

abbrev Reader := Reference.Request → List Nat → String

def program (wire : List Nat) : OathKernel.Adequacy.Program :=
  ⟨wire.map Nat.toUInt8,512⟩

def request (c : Reference.Request) (src dst statements proof : List Nat) : Replay :=
  ⟨Comparison.subject c (program src) (program dst),OathKernel.GraphCheck.workCap,
    statements.map Nat.toUInt8,.okp1 (proof.map Nat.toUInt8)⟩

-- A direct return of the input needs no enumeration of the word domain.
-- Check the witness block as usual. The two recovered paths must return
-- that same input for *every* represented argument.
private def projection : Scalar.Path → Bool
  | .returned _ (.num (.input 0)) => true
  | _ => false

private theorem projected {t : Scalar.Path} (h : projection t) (x : Nat) :
    observe .frozen (Bounded.inputs x) t = .returned x := by
  unfold projection at h
  split at h
  · rfl
  contradiction

private theorem equalDigits (n x : Nat) : Agrees (digits n x x) := by
  induction n generalizing x with
  | zero => intro p h; nomatch h
  | succ n ih =>
    intro p h
    rw [digits,List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    exact ih _ _ h

variable (c : Reference.Request) (a b : Scalar.Link)

def uniform := projection a.path && projection b.path && decide (c.input = c.result)

def query (p q : OathKernel.Adequacy.Program) :=
  let base := Comparison.query c a b p q []
  {base with tests := fun _ => base.tests c.witness}

private theorem uniform_read (same : uniform c a b)
    {p q : OathKernel.Adequacy.Program} (l : Linked p c.reference a)
    (r : Linked q c.implementation b) (shape : Recursion.Direct.shape c a.signature b.signature)
    (x : Nat) (inside : c.interval.inside x = true)
    (checked : Agree (Comparison.tests c a b c.witness)) :
    Comparison.Normal c a b x ∧ Comparison.Denial c a := by
  obtain ⟨pair,ty⟩ := Bool.and_eq_true_iff.mp same
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp pair
  have fits := Nat.lt_of_le_of_lt (Comparison.inside c inside).2 shape.2.2.2.2.2.2
  have eq : word c.result (.returned x) = some x := by
    rw [← of_decide_eq_true ty]
    exact ite_eq_left ⟨rfl,fits⟩
  apply Comparison.read c a b l r shape x inside
  dsimp only [Comparison.tests]
  rw [projected one,projected two,eq,
    show compareWord c.result.bits (some x) (some x) =
      (true,true) :: digits c.result.bits x x from rfl]
  intro v mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact checked _ (.head _)
  rcases List.mem_cons.mp mem with rfl | mem
  · rfl
  exact equalDigits _ _ _ mem

def check (src dst statements proof : List Nat) :=
  let p := program src
  let q := program dst
  let r := request c src dst statements proof
  decide (octets p.wire = src ∧ octets q.wire = dst ∧
    octets r.statement = statements ∧ octets (proof.map Nat.toUInt8) = proof) &&
  if c.interval.hi - c.interval.lo ≤ OathKernel.cap then Comparison.check c p q r
  else (p.recover c.reference).any fun l => (q.recover c.implementation).any fun u =>
    Comparison.ready c l u && uniform c l u && r.check (query c l u p q).job

def Verified (src dst statements proof : List Nat) :=
  let p := program src
  let q := program dst
  let r := request c src dst statements proof
  check c src dst statements proof = true ∧
    octets r.statement = statements ∧ octets (proof.map Nat.toUInt8) = proof ∧
    ∃ l u, V31.decodeModule src = some l.image ∧ V31.decodeModule dst = some u.image ∧
      Linked p c.reference l ∧ Linked q c.implementation u ∧
      Recursion.Direct.Adequate c l.image u.image l.signature u.signature

theorem verified (ok : check c src dst statements proof) : Verified c src dst statements proof := by
  refine ⟨ok,?_⟩
  obtain ⟨inputs,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right,stmt,payload⟩ := of_decide_eq_true inputs
  refine ⟨stmt,payload,?_⟩
  dsimp only [program,request] at pass left right ⊢
  split at pass
  · obtain ⟨l,u,h⟩ := native_checked_reference pass
    exact ⟨l,u,left ▸ h.reference.1,right ▸ h.implementation.1,h.reference,h.implementation,h.adequate⟩
  obtain ⟨l,hl,pass⟩ := (Option.any_eq_true ..).mp pass
  obtain ⟨u,hu,pass⟩ := (Option.any_eq_true ..).mp pass
  obtain ⟨ready,replay⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨ready,same⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨head,live⟩ := Bool.and_eq_true_iff.mp ready
  have shape := of_decide_eq_true (Bool.and_eq_true_iff.mp head).2
  have lnk := recovered hl
  have rnk := recovered hu
  have result := (query c l u (program src) (program dst)).sound replay live
    (fun _ _ => .head _) (uniform_read c l u same lnk rnk shape)
  have point (x) (yes : c.interval.inside x = true) :
      x < 2^c.input.bits ∧ Recursion.Direct.Agree l.image u.image l.signature u.signature x := by
    obtain ⟨lt,n,_,one,two,_⟩ := (result.2 x yes).1
    exact ⟨lt,n,one,two⟩
  exact ⟨l,u,left ▸ lnk.1,right ▸ rnk.1,lnk,rnk,shape,point,
    fun x lt out => ((result.2 c.witness live).2 x lt out).1,live,(point _ live).2⟩

end Oath.BIR.NativeReference
