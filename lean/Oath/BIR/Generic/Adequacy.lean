import Oath.BIR.Generic.Contracts

/- The consumer recovers the signature, initial frame and path from
   the same decoded image. Only the two resulting statements and the
   transparent library bodies are looked up in the checked module. -/
namespace Oath.BIR.Generic.Scalar
open Term Model
set_option backward.match.sparseCases false

namespace Contract
variable (c : Contract)

def enc := if c.wide then Encoding.compact c.sharedWidth else Encoding.unsigned c.sharedWidth

def goal (t : Path) (ρ : Vars) :=
  glob 105 ⋆ c.pre.value.code c.enc ρ ⋆ c.post.code c.enc ρ ⋆ render .contract c.enc ρ t

def roots (t : Path) : Roots :=
  let ρ := fun i => number c.enc (values c.witness i)
  ⟨quantify (bounds (c.goal t) c.params 0) c.params.length 0 (fun _ => Z),
   glob 101 ⋆ c.pre.value.code c.enc ρ ⋆ render .contract c.enc ρ t⟩

def accepts (a : Link) (m : Module) :=
  c.inScope && decide (c.shape a.signature) && c.post.pins m false &&
  (if c.wide then compactPins m else a.image.image.code.all fun (_,i) =>
    match i.action with | .literal _ n => decide (n ≤ 64) | _ => true) &&
  (c.roots (c.path a)).matches m

def validate (bytes : List Nat) (fuel : Nat) (m : Module) :=
  (recover bytes c.name fuel).any fun a => c.accepts a m

theorem goal_sub (t : Path) (σ ρ : Vars) :
    sub σ (c.goal t ρ) = c.goal t (fun j => sub σ (ρ j)) := by
  simp only [goal,sub,Pred.sub_code,Promise.sub_code,sub_render]

theorem sound (h : Checked m D) (L : Library D) (support : Support D c.enc)
    (postPins : c.post.pins m false = true)
    (shape : c.shape l) (valid : Represents c.params (values c.witness))
    (run : reconstruct p l fuel = some t)
    (general : Has D f (c.roots (c.path ⟨p,l,t⟩)).entry)
    (live : Has D g (c.roots (c.path ⟨p,l,t⟩)).live) : c.Adequate p l := by
  let k := position l (initial l)
  let u := c.pre.guard k t
  have point (x) (repr : Represents c.params x) : c.Point p l x := by
    obtain ⟨_,proof⟩ := instantiate h L (c.goal_sub u) general repr
    have args (j) : Denotes D (numeral (x j)) (x j) := .refl _
    have eq := render_denotes (mode := .contract) L support args u
    obtain ⟨normal,denied,result⟩ := correct h L proof (c.pre.value.denotes L support args) eq
    have defined : c.pre.defined.eval x = true := by
      cases d : c.pre.defined.eval x with
      | true => rfl
      | false =>
        have fault : observe .contract x u = .fault := by
          unfold u
          rw [Clause.guard_eval,d]; rfl
        rw [fault] at normal denied
        rw [← normal] at denied
        contradiction
    have pass : observe .contract x u = observe .contract x t :=
      (c.pre.guard_eval k t x).trans (ite_eq_left defined)
    rw [pass] at normal denied result
    have small : InBounds (l.params.map Prod.snd) x := shape.1.symm ▸ repr.1
    have ret (d : c.pre.value.eval x = true) : c.Returns p l x := by
      obtain ⟨_,post⟩ := result d
      refine ⟨_,reconstruct_sound run small ?_,c.post.sound h L support args postPins post⟩
      rw [d] at normal
      exact Answer.returns normal
    refine ⟨defined,?_,?_,?_⟩
    · intro yes
      rw [Clause.eval,ite_eq_left defined] at yes
      exact ret (Option.some.inj yes)
    · intro no
      rw [Clause.eval,ite_eq_left defined] at no
      rw [Option.some.inj no] at denied
      apply reconstruct_sound run small
      exact Answer.denies denied
    · intro stop
      rw [Clause.eval,ite_eq_left defined]
      cases v : c.pre.value.eval x with
      | false => rfl
      | true =>
        obtain ⟨_,fin,_⟩ := ret v
        have wrong := fin.deterministic stop
        contradiction
  let w := values c.witness
  have args (j) := support.literal (w j)
  have yes := (Scalar.admitted h L live (c.pre.value.denotes L support args)
    (render_denotes (mode := .contract) L support args u)).1
  have witness := point w valid
  have ok : c.pre.eval w = some true := by rw [Clause.eval,ite_eq_left witness.defined,yes]
  exact ⟨shape,point,valid,ok,witness.returns ok⟩

theorem adequate (h : Checked m D) (ok : c.validate bytes fuel m = true) :
    ∃ p l, V31.decodeModule bytes = some p ∧ layout p c.name = some l ∧ c.Adequate p l := by
  obtain ⟨p,l,t,dec,sig,run,ok⟩ := linked ok
  simp only [accepts,inScope,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,valid⟩,_⟩,shape⟩,postPins⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,live⟩ := h.roots checked
  have e : Support D c.enc := by
    unfold enc
    split
    · next compactMode =>
      rw [ite_eq_left compactMode] at pins
      obtain ⟨even,odd,mul⟩ := of_decide_eq_true pins
      exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
    · exact ⟨.refl,fun _ => .refl _,by nofun⟩
  exact ⟨p,l,dec,sig,c.sound h L e postPins shape (witness_represents valid) run entry live⟩

end Contract
end Oath.BIR.Generic.Scalar
