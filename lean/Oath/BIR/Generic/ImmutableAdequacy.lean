import Oath.BIR.Generic.ImmutableSpec

/- The final two theorems use the selected run, with no free contract
   assumption. Check the relocated scalar roots separately, interpret
   the specification and run, extract a finite witness and erase it by
   simulation into the unbounded BIR transition system. -/
namespace Oath.BIR.Generic.Immutable
open Term Model
set_option backward.match.sparseCases false

structure Request where
  name : List Nat
  leaf : Option (List Nat)
  witness : Inputs

def Callee.name : Callee → Option (List Nat)
  | .absent => none
  | .linked _ q .. => some q.name

structure Linked where
  image : Image
  callee : Callee
  body : Body

def linkRun (bytes : List Nat) (g : Graph) (root : Nat) : Option Linked := do
  let p ← decode bytes
  let c ← Callee.select p g root
  return ⟨p,c,← recover p c.id⟩

theorem linked (ok : (linkRun bytes g root).any test = true) :
    ∃ p c b, decode bytes = some p ∧ Callee.Selected p c ∧ recover p c.id = some b ∧
      test ⟨p,c,b⟩ = true := by
  unfold linkRun at ok
  obtain ⟨w,hw,hc⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨p,d,h⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨c,sel,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,r,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨p,c,b,d,Callee.selected sel,r,hc⟩

theorem normal (r : recover p target = some b) (calls : Implements p target call)
    (ty : xs.map Arg.ty = p.main.params) (valid : xs.all Arg.valid = true)
    (ok : (b.run (views xs) call (scalars xs) k).normal = true) :
    returns p xs (b.run (views xs) call (scalars xs) k).value := by
  cases e : b.run (views xs) call (scalars xs) k <;> rw [e] at ok
  · exact recover_sound r calls ty valid e
  all_goals contradiction

namespace Spec
variable (c : Spec)

def matchesRequest (request : Request) (p : Image) (a : Callee) :=
  p.main.name = request.name ∧ a.name = request.leaf ∧
  p.main.params = c.params ∧ p.main.result = c.result ∧ request.witness.map Arg.ty = c.params

instance (r : Request) (p : Image) (a : Callee) : Decidable (c.matchesRequest r p a) := by
  unfold matchesRequest
  infer_instance

def roots (request : Request) (g : Graph) (m : Module) (i : Nat) (l : Linked) :=
  let j := Graph.start g i
  (V31.nth g i).any (fun seg => seg.spec.length == 2) &&
    l.callee.validate m &&
    decide (c.matchesRequest request l.image l.callee ∧
      rootAt m j = some (c.entry l.body l.callee.code) ∧
      rootAt m (j+1) = some (c.live l.body l.callee.code request.witness))

def validateWith (r : Request) (bytes : List Nat) (g : Graph) (m : Module) :=
  let i := g.length-1
  (linkRun bytes g i).any fun l => Immutable.pinned m && c.pinned m && c.roots r g m i l

def validate (r : Request) (bytes : List Nat) (g : Graph) :=
  c.validateWith r bytes g (Graph.statements g)

def Returns (s : Meaning) (p : Image) (xs : Inputs) := ∃ n, returns p xs n ∧ s.post xs n

structure Adequate (c : Spec) (r : Request) (s : Meaning) (p : Image) : Prop where
  signature : ∃ a, c.matchesRequest r p a ∧ a.Verified p
  point : ∀ xs : Inputs, xs.map Arg.ty = c.params → s.safe xs = true → Returns s p xs
  admitted : s.exactAt r.witness = true ∧ Returns s p r.witness

theorem safe_denotes (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (ty : xs.map Arg.ty = c.params) : Truth D (c.safe (actual xs)) (s.safe xs) :=
  l.base.both (l.legal xs) (spec.read l eq xs ty).1

theorem sound (checked : Checked m D) (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (sig : c.matchesRequest request p a) (r : recover p a.id = some b)
    (leaf : a.Verified p) (den : Computes D a.code a.run) (calls : Implements p a.id a.run)
    (entryProof : Has D u (c.entry b a.code))
    (liveProof : Has D v (c.live b a.code request.witness)) :
    c.Adequate request s p := by
  have u := uniform_of_recover r
  have point (xs : Inputs) (ty : xs.map Arg.ty = c.params) (ok : s.safe xs = true) :
      Returns s p xs := by
    obtain ⟨_,proof⟩ := c.specialize (body := c.point b a.code) checked l entryProof
      (fun σ zs => by rw [sub_point,a.closed σ]) ty
    have inside := c.safe_denotes l eq spec ty
    rw [ok] at inside
    obtain ⟨_,fin,_,post⟩ := Loops.terminates checked l.base l.loop proof inside
      (family_denotes l den b u xs)
    exact ⟨_,normal r calls (ty.trans sig.2.2.1.symm) (Bool.and_eq_true_iff.mp ok).1 fin,
      c.post_sound checked l eq spec ty post⟩
  have ty := sig.2.2.2.2
  have witness : Truth D (c.exactAt (actual request.witness)) (s.exactAt request.witness) :=
    l.base.both (c.safe_denotes l eq spec ty) (spec.read l eq _ ty).2.2.1
  have live := (Loops.live checked l.base l.loop liveProof witness (family_denotes l den b u _)).1
  exact ⟨⟨a,sig,leaf⟩,point,live,point _ ty (Bool.and_eq_true_iff.mp live).1⟩

theorem roots_sound (h : Checked m D) (l : Pins D)
    (eq : c.Equations D) (spec : c.Interprets s)
    (sel : a.Selected p) (r : recover p a.id = some b) (ok : c.roots request g m i ⟨p,a,b⟩ = true) :
    c.Adequate request s p ∧ Computes D a.code a.run ∧ Implements p a.id a.run := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨leaf,den,calls⟩ := Callee.sound h l sel (Bool.and_eq_true_iff.mp head).2
  obtain ⟨sig,entryProof,liveProof⟩ := of_decide_eq_true tail
  exact ⟨c.sound h l eq spec sig r leaf den calls (h.root entryProof)
    (h.root liveProof),den,calls⟩

theorem adequate (h : Checked m D) (spec : c.Interprets s)
    (accept : c.validateWith request bytes g m = true) :
    ∃ p, decode bytes = some p ∧ c.Adequate request s p := by
  obtain ⟨p,a,b,dec,sel,r,good⟩ := linked accept
  obtain ⟨pins,roots⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨lib,defs⟩ := Bool.and_eq_true_iff.mp pins
  exact ⟨p,dec,(c.roots_sound h (pins_of_checked h lib) (c.equations h defs) spec sel r roots).1⟩

/-- A failing real path, including any proof gap or nested denial, rules
    out every checked graph for these bytes and the approved domain. -/
theorem refuse (h : Checked m D) (spec : c.Interprets s) (dec : decode bytes = some p)
    (ty : xs.map Arg.ty = c.params) (inside : s.safe xs = true)
    (fin : Reachable p.code (start xs) (.stop z o,w))
    (wrong : ∀ n, s.post xs n → o ≠ .returned (.word n)) :
    c.validateWith request bytes g m = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨q,h,good⟩ := c.adequate h spec accepted
  cases Option.some.inj (h.symm.trans dec)
  obtain ⟨n,done,hp⟩ := good.point xs ty inside
  exact wrong n hp (Execution.unique done fin)

end Spec
end Oath.BIR.Generic.Immutable
