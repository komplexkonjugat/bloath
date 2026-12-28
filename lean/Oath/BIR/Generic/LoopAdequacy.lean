import Oath.BIR.Generic.LoopRoots

/- Contract and bounded consumers keep their original result predicates
   and initial configurations. The loop library starts after the machine
   library, or after the consumer's two relocated specification bodies. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term Model
set_option backward.match.sparseCases false

def guarded (k : Site) (d : Scalar.Pred) (t : Path) : Path :=
  match d with
  | .lit true => t
  | _ => .guard k (.clause d) t

theorem guarded_eval (k : Site) (d : Scalar.Pred) (t : Path) :
    run mode x (guarded k d t) fuel = if d.eval x then run mode x t fuel else .fault := by
  unfold guarded
  split <;> rfl

namespace Contract
variable (c : Scalar.Contract)

def path (a : Link) := guarded (site a.plan.signature (initial a.plan.signature)) c.pre.defined a.path

def goal (t : Path) (ρ : Vars) :=
  glob 207 ⋆ c.pre.value.code c.enc ρ ⋆ c.post.code c.enc ρ ⋆ family .contract 202 c.enc ρ t

def roots (t : Path) : Roots :=
  let ρ := fun i => number c.enc (values c.witness i)
  ⟨quantify (bounds (goal c t) c.params 0) c.params.length 0 (fun _ => Z),
   glob 208 ⋆ c.pre.value.code c.enc ρ ⋆ family .contract 202 c.enc ρ t⟩

def accepts (a : Link) (m : Module) :=
  c.inScope && c.wide && decide (c.shape a.plan.signature) && c.post.pins m true && compactPins m && pinned m 202 &&
  (roots c (path c a)).matches m

def validate (wire : List Nat) (budget : Nat) (m : Module) :=
  (recover wire c.name budget).any fun a => accepts c a m

theorem goal_sub (t : Path) (σ ρ : Vars) :
    sub σ (goal c t ρ) = goal c t (fun j => sub σ (ρ j)) := by
  simp only [goal,sub,Pred.sub_code,Promise.sub_code,sub_family]

theorem sound (h : Checked m D) (L : Library D) (pins : Loop.Pins D 202)
    (postPins : c.post.pins m true = true)
    (support : Support D c.enc) (shape : c.shape plan.signature)
    (valid : Represents c.params (values c.witness)) (walk : reconstruct p plan budget = some t)
    (general : Has D f (roots c (path c ⟨p,plan,t⟩)).entry)
    (admission : Has D g (roots c (path c ⟨p,plan,t⟩)).live) : c.Adequate p plan.signature := by
  let k := site plan.signature (initial plan.signature)
  let u := guarded k c.pre.defined t
  have point (x) (repr : Represents c.params x) : c.Point p plan.signature x := by
    obtain ⟨_,proof⟩ := instantiate h L (goal_sub c u) general repr
    have input (j) : Denotes D (numeral (x j)) (x j) := .refl _
    have eq := family_denotes (mode := .contract) u L pins support input
    obtain ⟨yes,no⟩ := exactRun h L pins proof (c.pre.value.denotes L support input) eq
    have defined : c.pre.defined.eval x = true := by
      cases d : c.pre.defined.eval x with
      | true => rfl
      | false =>
        have fault (n) : run .contract x u n = .fault := by
          unfold u; rw [guarded_eval,d]; rfl
        cases v : c.pre.value.eval x with
        | true =>
          obtain ⟨n,ok,_⟩ := yes v
          rw [fault] at ok; contradiction
        | false =>
          have bad := no v
          rw [fault] at bad; contradiction
    have pass (n) : run .contract x u n = run .contract x t n :=
      (guarded_eval k c.pre.defined t).trans (ite_eq_left defined)
    have small : InBounds (plan.signature.params.map Prod.snd) x := shape.1.symm ▸ repr.1
    have ret (d : c.pre.value.eval x = true) : c.Returns p plan.signature x := by
      obtain ⟨n,normal,_,post⟩ := yes d
      rw [pass] at normal post
      exact ⟨_,reconstruct_sound walk small (Answer.returns normal),c.post.sound h L support input postPins post⟩
    refine ⟨defined,?_,?_,?_⟩
    · intro yes
      rw [Clause.eval,ite_eq_left defined] at yes
      exact ret (Option.some.inj yes)
    · intro denied
      rw [Clause.eval,ite_eq_left defined] at denied
      have bad := no (Option.some.inj denied)
      rw [pass] at bad
      exact reconstruct_sound walk small (Answer.denies bad)
    · intro stop
      rw [Clause.eval,ite_eq_left defined]
      cases v : c.pre.value.eval x with
      | false => rfl
      | true =>
        obtain ⟨_,fin,_⟩ := ret v
        have wrong := fin.deterministic stop
        contradiction
  let w := values c.witness
  have input (j) := support.literal (w j)
  obtain ⟨yes,n,normal⟩ := live h L pins admission (c.pre.value.denotes L support input)
    (family_denotes (mode := .contract) u L pins support input)
  have atWitness := point w valid
  have ok : c.pre.eval w = some true := by rw [Clause.eval,ite_eq_left atWitness.defined,yes]
  obtain ⟨_,fin,post⟩ := atWitness.returns ok
  unfold u at normal
  rw [guarded_eval,ite_eq_left atWitness.defined] at normal
  have small : InBounds (plan.signature.params.map Prod.snd) w := shape.1.symm ▸ valid.1
  have witnessRun := reconstruct_sound walk small (Answer.returns normal)
  have same := fin.deterministic witnessRun
  cases same
  exact ⟨shape,point,valid,ok,_,witnessRun,post⟩

theorem adequate (h : Checked m D) (ok : validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate p plan.signature := by
  obtain ⟨p,plan,t,dec,sig,walk,ok⟩ := linked ok
  simp only [accepts,Scalar.Contract.inScope,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,valid⟩,_⟩,wide⟩,shape⟩,postPins⟩,compact⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,admission⟩ := h.roots checked
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  have e : Support D c.enc := by
    rw [Scalar.Contract.enc,ite_eq_left wide]
    exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
  exact ⟨p,plan,dec,sig,sound c h L (pins_of_checked h pins) postPins e shape
    (witness_represents valid) walk entry admission⟩

end Contract

namespace Bounded
open Scalar.Bounded
variable (c : Scalar.Bounded)

def path (a : Link) :=
  guarded (site a.plan.signature (initial a.plan.signature)) (.fits .i64 (.input 0)) a.path

def roots (t : Path) : Roots :=
  let w := compact c.witness
  let post := lam N (ident N ♯0 (glob 203 ⋆ ♯1))
  ⟨N ⇒' glob 208 ⋆ (glob 202 ⋆ ♯0) ⋆ post ⋆ family .frozen 204 .signed (Scalar.Bounded.args ♯0) t,
   glob 210 ⋆ (glob 202 ⋆ w) ⋆ family .frozen 204 .signed (Scalar.Bounded.args w) t⟩

def accepts (a : Link) (m : Module) :=
  compactPins m && pinned m 204 && decide (c.witness < 2^63 ∧ shape a.plan.signature ∧
    bodyAt m 194 = some signedBound ∧ bodyAt m 198 = some onDomainBody ∧
    bodyAt m 202 = some c.domain ∧ bodyAt m 203 = some c.function) &&
  (roots c (path a)).matches m

def validate (wire : List Nat) (budget : Nat) (m : Module) :=
  (recover wire c.name budget).any fun a => accepts c a m

private theorem specialize (h : Checked m D) (general : Has D f (roots c t).entry) (n : Nat) :
    Has D (f ⋆ numeral n) (glob 208 ⋆ (glob 202 ⋆ numeral n) ⋆
      lam N (ident N ♯0 (glob 203 ⋆ shift 1 (numeral n))) ⋆
      family .frozen 204 .signed (Scalar.Bounded.args (numeral n)) t) := by
  have root := h.applyPi general (numeral_typed D n)
  have arg : (fun i => sub (push (numeral n) var) (Scalar.Bounded.args ♯0 i)) =
      Scalar.Bounded.args (numeral n) := by funext i; cases i <;> rfl
  simp only [inst,sub,sub_family,arg,push,up] at root
  exact root

theorem sound (h : Checked m D) (lib : Signed D) (pins : Loop.Pins D 204) (spec : c.Interprets dom value)
    (domain : Red D (glob 202) c.domain) (fn : Red D (glob 203) c.function)
    (sig : shape plan.signature) (walk : reconstruct p plan budget = some t)
    (general : Has D f (roots c (path ⟨p,plan,t⟩)).entry)
    (admission : Has D g (roots c (path ⟨p,plan,t⟩)).live) :
    c.Adequate dom value p plan.signature := by
  let u := path ⟨p,plan,t⟩
  have support : Support D .signed :=
    ⟨lib.mul,compact_denotes lib.base lib.bit0 lib.bit1,fun _ => lib.bound⟩
  have read (n) : Truth D (glob 202 ⋆ numeral n) (dom n) :=
    (domain.conv.fn _).trans (spec lib n).1
  have finish (n k) (normal : (run .frozen (Scalar.Bounded.inputs n) u k).normal = true) :
      Returns p plan.signature n (run .frozen (Scalar.Bounded.inputs n) u k).value := by
    unfold u path at normal ⊢
    rw [guarded_eval] at normal ⊢
    split at normal
    · next valid =>
      rw [ite_eq_left valid]
      have bound : n < 2^63 := of_decide_eq_true valid
      refine ⟨bound,reconstruct_sound walk ?_ (Answer.returns normal)⟩
      rw [sig.1]
      intro i ty slot
      cases i with
      | zero => cases slot; exact bound
      | succ i => contradiction
    · contradiction
  have point (n) (yes : dom n = true) : Returns p plan.signature n (value n) := by
    have d := read n
    rw [yes] at d
    have eq := family_denotes (mode := .frozen) u lib.base pins support (denotes (n := n) (.refl _))
    obtain ⟨k,normal,_,post⟩ := terminates h lib.base pins (specialize c h general n) d eq
    let r := (run .frozen (Scalar.Bounded.inputs n) u k).value
    have val : Has D _ (ident N (numeral r) (glob 203 ⋆ inst (shift 1 (numeral n)) (numeral r))) :=
      post.cast (.root .beta)
    rw [inst_shift] at val
    have result : r = value n := h.nat val (.refl _) ((fn.conv.fn _).trans (spec lib n).2)
    rw [← result]
    exact finish n k normal
  have w := support.literal c.witness
  obtain ⟨valid,k,normal⟩ := live h lib.base pins admission ((Conv.arg _ w).trans (read c.witness))
    (family_denotes (mode := .frozen) u lib.base pins support (denotes w))
  have ⟨bound,fin⟩ := finish _ k normal
  have same := fin.deterministic (point _ valid).2
  exact ⟨sig,point,valid,bound,same.symm ▸ fin⟩

theorem adequate (h : Checked m D) (spec : c.Interprets dom value) (ok : validate c wire budget m = true) :
    ∃ p plan, V31.decodeModule wire = some p ∧ layout p c.name = some plan ∧
      c.Adequate dom value p plan.signature := by
  obtain ⟨p,plan,t,dec,sig,walk,ok⟩ := linked ok
  obtain ⟨head,roles⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨extensions,extra⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨compact,pins⟩ := Bool.and_eq_true_iff.mp extensions
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  obtain ⟨_,shape,bound,onDom,d,fn⟩ := of_decide_eq_true extra
  obtain ⟨L,entry,admission⟩ := h.roots roles
  have lib : Signed D := ⟨L,h.body even,h.body odd,h.body mul,h.body bound,h.body onDom⟩
  exact ⟨p,plan,dec,sig,sound c h lib (pins_of_checked h pins) spec
    (h.body d) (h.body fn) shape walk entry admission⟩

end Bounded
end Oath.BIR.Generic.Loops
