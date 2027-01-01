import Oath.BIR.Generic.LoopRoots
import Oath.BIR.Generic.Bounded

/- A loop visit bound and a recursion depth have the same public
   interface. The witness comes from a checked existential at each
   application. Only the reconstruction proof knows what a step means. -/
namespace Oath.BIR.Generic
open Scalar Term Model
set_option backward.match.sparseCases false

structure Family where
  code : Vars → Term
  run : Inputs → Nat → Answer
  substitute : ∀ σ ρ, sub σ (code ρ) = code (fun i => sub σ (ρ i))

namespace Family
structure Sound (a : Family) (D : Defs) (enc : Encoding) (p : V31.Module) (l : Layout)
    (mode : Mode) (pre : Scalar.Pred) : Prop where
  denotes : ∀ {ρ : Vars} {x : Inputs}, Library D → Support D enc →
    (∀ i, Denotes D (ρ i) (x i)) → Loops.Denotation D (a.code ρ) (a.run x)
  guard : ∀ {x k}, pre.eval x = false → a.run x k = .fault
  execute : ∀ {x k e}, InBounds (l.params.map Prod.snd) x → Answers (a.run x k) e →
    Execution p.image.code (Scalar.start l x mode) e

def goal (a : Family) (c : Scalar.Contract) (ρ : Vars) :=
  glob 207 ⋆ c.pre.value.code c.enc ρ ⋆ c.post.code c.enc ρ ⋆ a.code ρ

def contract (a : Family) (c : Scalar.Contract) : Roots :=
  let ρ := fun i => number c.enc (values c.witness i)
  ⟨quantify (bounds (a.goal c) c.params 0) c.params.length 0 (fun _ => Z),
   glob 208 ⋆ c.pre.value.code c.enc ρ ⋆ a.code ρ⟩

theorem goal_sub (a : Family) (c : Scalar.Contract) (σ ρ : Vars) :
    sub σ (a.goal c ρ) = a.goal c (fun j => sub σ (ρ j)) := by
  simp only [goal,sub,Pred.sub_code,Promise.sub_code,a.substitute]

theorem contract_sound {c : Scalar.Contract} {a : Family}
    (h : Checked m D) (L : Library D) (pins : Loop.Pins D 202)
    (postPins : c.post.pins m true = true) (support : Support D c.enc)
    (shape : c.shape l) (valid : Represents c.params (values c.witness))
    (law : a.Sound D c.enc p l .contract c.pre.defined)
    (general : Has D f (a.contract c).entry) (admission : Has D g (a.contract c).live) :
    c.Adequate p l := by
  have point (x) (repr : Represents c.params x) : c.Point p l x := by
    obtain ⟨_,proof⟩ := instantiate h L (a.goal_sub c) general repr
    have input (j) : Denotes D (numeral (x j)) (x j) := .refl _
    have eq := law.denotes L support input
    obtain ⟨yes,no⟩ := Loops.exactRun h L pins proof (c.pre.value.denotes L support input) eq
    have defined : c.pre.defined.eval x = true := by
      cases d : c.pre.defined.eval x with
      | true => rfl
      | false =>
        cases v : c.pre.value.eval x with
        | true =>
          obtain ⟨n,ok,_⟩ := yes v
          rw [law.guard d] at ok; contradiction
        | false =>
          have bad := no v
          rw [law.guard d] at bad; contradiction
    have small : InBounds (l.params.map Prod.snd) x := shape.1.symm ▸ repr.1
    have ret (d : c.pre.value.eval x = true) : c.Returns p l x := by
      obtain ⟨_,normal,_,post⟩ := yes d
      exact ⟨_,law.execute small (Answer.returns normal),c.post.sound h L support input postPins post⟩
    refine ⟨defined,?_,?_,?_⟩
    · intro yes
      rw [Clause.eval,ite_eq_left defined] at yes
      exact ret (Option.some.inj yes)
    · intro denied
      rw [Clause.eval,ite_eq_left defined] at denied
      exact law.execute small (Answer.denies (no (Option.some.inj denied)))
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
  obtain ⟨yes,_,normal⟩ := Loops.live h L pins admission (c.pre.value.denotes L support input)
    (law.denotes L support input)
  have atWitness := point w valid
  have ok : c.pre.eval w = some true := by rw [Clause.eval,ite_eq_left atWitness.defined,yes]
  obtain ⟨_,fin,post⟩ := atWitness.returns ok
  have small : InBounds (l.params.map Prod.snd) w := shape.1.symm ▸ valid.1
  have witnessRun := law.execute small (Answer.returns normal)
  have same := fin.deterministic witnessRun
  cases same
  exact ⟨shape,point,valid,ok,_,witnessRun,post⟩

open Scalar.Bounded

def bounded (a : Family) (c : Scalar.Bounded) : Roots :=
  let w := compact c.witness
  let post := lam N (ident N ♯0 (glob 203 ⋆ ♯1))
  ⟨N ⇒' glob 208 ⋆ (glob 202 ⋆ ♯0) ⋆ post ⋆ a.code (args ♯0),
   glob 210 ⋆ (glob 202 ⋆ w) ⋆ a.code (args w)⟩

def representation := Scalar.Pred.fits .i64 (.input 0)

theorem sub_args (a : Family) (n : Nat) :
    sub (push (numeral n) var) (a.code (args ♯0)) = a.code (args (numeral n)) := by
  rw [a.substitute]
  congr 1
  funext i; cases i <;> rfl

private theorem specialize {a : Family} (h : Checked m D)
    (general : Has D f (a.bounded c).entry) (n : Nat) :
    Has D (f ⋆ numeral n) (glob 208 ⋆ (glob 202 ⋆ numeral n) ⋆
      lam N (ident N ♯0 (glob 203 ⋆ shift 1 (numeral n))) ⋆ a.code (args (numeral n))) := by
  have root := h.applyPi general (numeral_typed D n)
  simp only [inst,sub,sub_args,push,up] at root
  exact root

theorem Sound.finish {a : Family} (law : a.Sound D .signed p l .frozen representation)
    (sig : shape l) (normal : (a.run (Scalar.Bounded.inputs n) k).normal = true) :
    Returns p l n (a.run (Scalar.Bounded.inputs n) k).value := by
  have bound : n < 2^63 := by
    by_cases valid : n < 2^63
    · exact valid
    · rw [law.guard (show representation.eval (Scalar.Bounded.inputs n) = false from decide_eq_false valid)] at normal
      contradiction
  refine ⟨bound,law.execute ?_ (Answer.returns normal)⟩
  rw [sig.1]
  intro i ty slot
  cases i with
  | zero => cases slot; exact bound
  | succ i => contradiction

theorem bounded_sound {c : Scalar.Bounded} {a : Family}
    (h : Checked m D) (lib : Signed D) (pins : Loop.Pins D 204) (spec : c.ReadsAt D dom value)
    (domain : Red D (glob 202) c.domain) (fn : Red D (glob 203) c.function)
    (sig : shape l) (law : a.Sound D .signed p l .frozen representation)
    (general : Has D f (a.bounded c).entry) (admission : Has D g (a.bounded c).live) :
    c.Adequate dom value p l := by
  have support : Support D .signed :=
    ⟨lib.mul,compact_denotes lib.base lib.bit0 lib.bit1,fun _ => lib.bound⟩
  have read (n) : Truth D (glob 202 ⋆ numeral n) (dom n) :=
    (domain.conv.fn _).trans (spec n).1
  have point (n) (yes : dom n = true) : Returns p l n (value n) := by
    have d := read n
    rw [yes] at d
    have eq := law.denotes lib.base support (denotes (n := n) (.refl _))
    obtain ⟨k,normal,_,post⟩ := Loops.terminates h lib.base pins (specialize h general n) d eq
    let r := (a.run (Scalar.Bounded.inputs n) k).value
    have val : Has D _ (ident N (numeral r) (glob 203 ⋆ inst (shift 1 (numeral n)) (numeral r))) :=
      post.cast (.root .beta)
    rw [inst_shift] at val
    have result : r = value n := h.nat val (.refl _) ((fn.conv.fn _).trans (spec n).2)
    rw [← result]
    exact law.finish sig normal
  have w := support.literal c.witness
  obtain ⟨valid,_,normal⟩ := Loops.live h lib.base pins admission ((Conv.arg _ w).trans (read c.witness))
    (law.denotes lib.base support (denotes w))
  have ⟨bound,fin⟩ := law.finish sig normal
  have same := fin.deterministic (point _ valid).2
  exact ⟨sig,point,valid,bound,same.symm ▸ fin⟩

end Family
end Oath.BIR.Generic
