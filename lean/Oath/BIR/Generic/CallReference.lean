import Oath.BIR.Generic.CallDomain
import Oath.BIR.Generic.Sharing

/- A direct comparison has no public specification slots. Instantiate
   EqualRuns on the consumer's interval and obtain both normal executions
   at their own depths. The reference also denies every excluded input. -/
namespace Oath.BIR.Generic.Recursion.Direct
open Scalar Reference Term Model
set_option backward.match.sparseCases false
variable (c : Request)

def libraries (g : Graph) (calls := true) :=
  (V31.nth g 0).any (fun b => b.deps.isEmpty && b.spec.length == 202) &&
  (V31.nth g 1).any (fun b => b.deps == [0] && b.spec.length == 17) &&
  (!calls || (V31.nth g 2).any (fun b => b.deps == [1] && b.spec.length == 21)) &&
  g.getLast?.any (fun b => b.spec.length == 1 && b.deps.head? == some (if calls then 2 else 1))

def shape (l r : Layout) :=
  8 ≤ c.input.width ∧ (8 ≤ c.result.width ∨ c.result = .bool) ∧
    l.params.map Prod.snd = [c.input] ∧ r.params.map Prod.snd = [c.input] ∧
    l.result = c.result ∧ r.result = c.result ∧ c.interval.hi < 2^c.input.bits

instance (l r : Layout) : Decidable (shape c l r) := by unfold shape; infer_instance

def family (a : Side) := a.quotePath 202 (.fits c.input (.input 0))

def run (a : Family) := Sharing.compact maxDepth (ShareCommon.shareCommon' (a.code (Scalar.Bounded.args ♯1)))

def equality (a b : Family) :=
  N ⇒' holdsT (c.interval.code ♯0) ⇒' (glob 216 ⋆ run a ⋆ run b)

theorem expand (a b : Family) : Conv D (equality c a b)
    (N ⇒' holdsT (c.interval.code ♯0) ⇒'
      (glob 216 ⋆ a.code (Scalar.Bounded.args ♯1) ⋆ b.code (Scalar.Bounded.args ♯1))) :=
  .pi (.refl _) (.pi (.refl _) ((Conv.arg _ (Sharing.compact_sound _ _)).app
    (Sharing.compact_sound _ _)))

def accepts (a b : Side) (g : Graph) (m : Module) :=
  libraries g (a.recursive || b.recursive) && extensions m 202 (a.recursive || b.recursive) &&
  decide (shape c a.signature b.signature) && Prefix.accepts c.interval c.input a.prefixOf &&
  c.interval.inside c.witness &&
  decide (rootAt m (m.length-1) = some (equality c (family c a) (family c b)))

-- A different binding or stage order changes one of the two runs.
-- Conversion is available only *after* exact reconstruction succeeds.
theorem wrong_runs (root : rootAt m (m.length-1) = some
    (N ⇒' holdsT (c.interval.code ♯0) ⇒' (glob 216 ⋆ x ⋆ y)))
    (diff : x ≠ run (family c a) ∨ y ≠ run (family c b)) :
    accepts c a b g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [root] at eq
  have same := Term.app.inj (Term.pi.inj (Term.pi.inj (Option.some.inj eq)).2).2
  exact diff.elim (· (Term.app.inj same.1).2) (· same.2)

def validate (first second : List Nat) (budget : Nat) (g : Graph) (m : Module) :=
  (Side.recover first c.reference budget).any fun a =>
    (Side.recover second c.implementation budget).any fun b => accepts c a b g m

def Agree (p q : V31.Module) (l r : Layout) (x : Nat) :=
  ∃ v, Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) (.returned (.word v)) ∧
    Execution q.image.code (Scalar.start r (Scalar.Bounded.inputs x) .frozen) (.returned (.word v))

structure Adequate (c : Request) (p q : V31.Module) (l r : Layout) : Prop where
  signature : shape c l r
  point : ∀ x, c.interval.inside x = true → x < 2^c.input.bits ∧ Agree p q l r x
  outside : ∀ x, x < 2^c.input.bits → c.interval.inside x = false →
    Execution p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .contract) .denied
  admitted : c.interval.inside c.witness = true ∧ Agree p q l r c.witness

private theorem specialize {a b : Family} (h : Checked m D) (lib : Signed D)
    (proof : Has D f (equality c a b)) (yes : c.interval.inside x = true) :
    ∃ t, Has D t (glob 216 ⋆ a.code (Scalar.Bounded.args (numeral x)) ⋆
      b.code (Scalar.Bounded.args (numeral x))) := by
  have lit := compact_denotes lib.base lib.bit0 lib.bit1
  have dom : Truth D (c.interval.code (numeral x)) (c.interval.inside x) :=
    lib.base.both (lib.base.le (lit _) (.refl _)) (lib.base.le (.refl _) (lit _))
  rw [yes] at dom
  have proof := proof.cast (expand c a b)
  rw [← sub_var (N ⇒' holdsT (c.interval.code ♯0) ⇒'
    (glob 216 ⋆ a.code (Scalar.Bounded.args ♯1) ⋆ b.code (Scalar.Bounded.args ♯1)))] at proof
  have root := h.ap (h.ap proof (numeral_typed D x)) (x := con .refl ⋆ B ⋆ c.interval.code (numeral x))
    (by simp only [Interval.code,lessEq,sub,sub_compact,push]; exact lib.base.holds_intro dom)
  have arg : (fun i => sub (push (con .refl ⋆ B ⋆ c.interval.code (numeral x)) (push (numeral x) var))
      (Scalar.Bounded.args ♯1 i)) = Scalar.Bounded.args (numeral x) := by
    funext j; cases j <;> rfl
  simp only [sub,a.substitute,b.substitute,arg] at root
  exact ⟨_,root⟩

private theorem small {l : Layout} (sig : l.params.map Prod.snd = [ty]) (bound : x < 2^ty.bits) :
    InBounds (l.params.map Prod.snd) (Scalar.Bounded.inputs x) := by
  rw [sig]
  intro i t slot
  cases i with
  | zero => cases slot; exact bound
  | succ => contradiction

theorem sound {a b : Side} (h : Checked m D) (lib : Signed D)
    (loops : Loop.Pins D 202) (pins : (a.recursive || b.recursive) = true → Pins D 219)
    (one : Side.Linked p c.reference budget a) (two : Side.Linked q c.implementation budget b)
    (sig : shape c a.signature b.signature) (d : Prefix.accepts c.interval c.input a.prefixOf = true)
    (live : c.interval.inside c.witness = true) (root : Has D f (equality c (family c a) (family c b))) :
    Adequate c p q a.signature b.signature := by
  have ⟨_,_,left,right,_,_,top⟩ := sig
  have point (x) (inside : c.interval.inside x = true) :
      x < 2^c.input.bits ∧ Agree p q a.signature b.signature x := by
    have bound := Nat.lt_of_le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp inside).2) top
    have support : Support D .signed :=
      ⟨lib.mul,compact_denotes lib.base lib.bit0 lib.bit1,fun _ => lib.bound⟩
    have args := Scalar.Bounded.denotes (D := D) (n := x) (.refl _)
    have u := Side.quote_sound one loops (fun yes => pins (by rw [yes]; rfl)) (.fits c.input (.input 0))
    have v := Side.quote_sound two loops (fun yes => pins (by simp only [yes,Bool.or_true])) (.fits c.input (.input 0))
    obtain ⟨_,eq⟩ := specialize c h lib root inside
    obtain ⟨_,_,yes,also,same⟩ := Loops.equalRuns h lib.base loops eq
      (u.denotes lib.base support args) (v.denotes lib.base support args)
    have fin := u.execute (small left bound) (Answer.returns yes)
    have alt := v.execute (small right bound) (Answer.returns also)
    rw [← same] at alt
    exact ⟨bound,_,fin,alt⟩
  exact ⟨sig,point,fun _ repr out => Side.denies one (small left repr) (Prefix.outside d repr out),
    live,(point _ live).2⟩

theorem accepted {a b : Side} (h : Checked m D)
    (la : Side.Linked p c.reference budget a) (lb : Side.Linked q c.implementation budget b)
    (ok : accepts c a b g m = true) : Adequate c p q a.signature b.signature := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,ext⟩,sig⟩,domain⟩,live⟩,root⟩ := ok
  obtain ⟨lib,loops,pins⟩ := pair_extensions h ext
  exact sound c h lib loops pins la lb sig domain live (h.root root)

theorem adequate (h : Checked m D) (ok : validate c first second budget g m = true) :
    ∃ p q l r, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Side.Linked p c.reference budget l ∧ Side.Linked q c.implementation budget r ∧
      Adequate c p q l.signature r.signature := by
  obtain ⟨p,l,da,la,ok⟩ := Side.linked ok
  obtain ⟨q,r,db,lb,ok⟩ := Side.linked ok
  exact ⟨p,q,l,r,da,db,la,lb,accepted c h la lb ok⟩

end Oath.BIR.Generic.Recursion.Direct
