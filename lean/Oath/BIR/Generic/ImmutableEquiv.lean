import Oath.BIR.Generic.ImmutableAdequacy

/- A swap compares two complete, independently decoded closures. The
   only erased instruction operand is the definition id of the replaced
   leaf. The ordered equality consumes both checked implementation roots
   and is quantified over the safety domain, including unordered inputs. -/
namespace Oath.BIR.Generic.Immutable
open Term Model
set_option backward.match.sparseCases false

-- Coordinates depend on byte lengths. The linked call has already
-- resolved its raw payload into a destination, result and bindings.
def contextAction : Action → Action
  | .direct d w _ args _ => .direct d w 0 args []
  | op => op

structure Context where
  params : List Ty
  result : Ty
  cut : Option Loops.Cut
  caller : List (Site × Action × Origin)
  deriving DecidableEq

def context (p : Image) : Context :=
  ⟨p.main.params,p.main.result,p.main.cut,p.code.filterMap fun (k,i) =>
    if k.definition = 0 then some (k,contextAction i.action,i.origin) else none⟩

def sides (g : Graph) : Option (Nat × Nat) := do
  let r ← g.getLast?
  guard (r.spec.length = 1)
  let [_,i,j] := r.deps | none
  guard (i ≠ j)
  return (i,j)

namespace Spec
variable (c : Spec)

def swapWith (a b : Request) (left right : List Nat) (g : Graph) (m : Module) :=
  (sides g).any fun (i,j) =>
    (linkRun left g i).any fun p =>
      (linkRun right g j).any fun q =>
        Immutable.pinned m && c.pinned m && c.roots a g m i p && c.roots b g m j q &&
          decide (p.callee.id.isSome ∧ q.callee.id.isSome ∧
            context p.image = context q.image ∧
            rootAt m (m.length-1) = some (c.equality p.body q.body p.callee.code q.callee.code))

def validateSwap (a b : Request) (left right : List Nat) (g : Graph) :=
  c.swapWith a b left right g (Graph.statements g)

def Substitutes (s : Meaning) (p q : Image) :=
  ∀ xs : Inputs, xs.map Arg.ty = c.params → s.safe xs = true →
    ∃ n, returns p xs n ∧ returns q xs n ∧ s.post xs n

structure Swap (c : Spec) (a b : Request) (s : Meaning) (p q : Image) : Prop where
  sameCaller : context p = context q
  left : c.Adequate a s p
  right : c.Adequate b s q
  substitute : c.Substitutes s p q

theorem swap_sound {u v : Callee} (checked : Checked m D) (l : Pins D) (eq : c.Equations D) (spec : c.Interprets s)
    (first : c.Adequate a s p) (second : c.Adequate a' s q)
    (r : recover p u.id = some b) (den : Computes D u.code u.run) (calls : Implements p u.id u.run)
    (r' : recover q v.id = some b') (den' : Computes D v.code v.run) (calls' : Implements q v.id v.run)
    (h : Has D t (c.equality b b' u.code v.code)) : c.Substitutes s p q := by
  intro xs ty inside
  obtain ⟨_,proof⟩ := c.specialize (body := c.comparison b b' u.code v.code) checked l h
    (fun σ zs => by rw [sub_comparison,u.closed σ,v.closed σ]) ty
  have dom := c.safe_denotes l eq spec ty
  rw [inside] at dom
  have pair := checked.applyPi proof (l.base.holds_intro dom)
  change Has D _ (inst (shift 1 (glob 216 ⋆ family b u.code (actual xs) ⋆
    family b' v.code (actual xs))) _) at pair
  rw [inst_shift] at pair
  obtain ⟨_,_,left,right,e⟩ := Loops.equalRuns checked l.base l.loop pair
    (family_denotes l den b (uniform_of_recover r) xs)
    (family_denotes l den' b' (uniform_of_recover r') xs)
  obtain ⟨_,sig,_⟩ := first.signature
  obtain ⟨_,sig',_⟩ := second.signature
  have valid := (Bool.and_eq_true_iff.mp inside).1
  have done := normal r calls (ty.trans sig.2.2.1.symm) valid left
  have done' := normal r' calls' (ty.trans sig'.2.2.1.symm) valid right
  rw [← e] at done'
  obtain ⟨n,ex,hp⟩ := first.point xs ty inside
  have agree := Datum.word.inj (Exit.returned.inj (Execution.deterministic done ex))
  exact ⟨_,done,done',agree ▸ hp⟩

theorem substitution (h : Checked m D) (spec : c.Interprets s)
    (accept : c.swapWith a b left right g m = true) :
    ∃ p q, decode left = some p ∧ decode right = some q ∧ c.Swap a b s p q := by
  obtain ⟨⟨i,j⟩,_,accept⟩ := (Option.any_eq_true ..).mp accept
  obtain ⟨p,u,t,da,sel,r,accept⟩ := linked accept
  obtain ⟨q,v,t',db,sel',r',good⟩ := linked accept
  simp only [Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨lib,defs⟩,leftRoots⟩,rightRoots⟩,_,_,ctx,root⟩ := good
  have l := pins_of_checked h lib
  have eq := c.equations h defs
  obtain ⟨first,den,calls⟩ := c.roots_sound h l eq spec sel r leftRoots
  obtain ⟨second,den',calls'⟩ := c.roots_sound h l eq spec sel' r' rightRoots
  exact ⟨p,q,da,db,ctx,first,second,c.swap_sound h l eq spec first second r den calls r' den' calls'
    (h.root root)⟩

end Spec
end Oath.BIR.Generic.Immutable
