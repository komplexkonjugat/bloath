import OathKernel.Dependent.Reduction

/- A declaration is a derivation with open cuts. Carry the derivation in
   Prop and expose the two sides of each cut as syntax, in encounter order.
   No decision about convertibility is needed from the proof producer. -/
namespace OathKernel.Dependent
open Oath Oath.Term

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

abbrev Cuts := List (Term × Term)
def Joined (c : Cuts) := ∀ p ∈ c, p.1 = p.2

theorem Joined.split {c d : Cuts} (h : Joined (c ++ d)) : Joined c ∧ Joined d :=
  ⟨fun p m => h p (List.mem_append_left _ m),fun p m => h p (List.mem_append_right _ m)⟩

structure Pending (P : Prop) where
  cuts : Cuts
  close : Joined cuts → P

variable {P Q R : Prop} {E : Oath.Env} {D : Defs} {a b : Term}

def Pending.combine (x : Pending P) (y : Pending Q) (f : P → Q → R) : Pending R :=
  ⟨x.cuts ++ y.cuts,fun h => f (x.close h.split.1) (y.close h.split.2)⟩

def rigid (D : Defs) (a b : Term) : Pending (Conv D a b) :=
  ⟨[(a,b)],fun h => by
    have eq : a = b := h _ (.head _)
    rw [eq]⟩

abbrev Demand (D : Defs) := (x y : Term) → Oath.Run (Pending (Conv D x y))

private def parts (go : Demand D) : Demand D
  | .app f x, .app g y => do return (← go f g).combine (← go x y) Conv.app
  | .pi A B, .pi C F => do return (← go A C).combine (← go B F) Conv.pi
  | .lam A x, .lam B y => do return (← go A B).combine (← go x y) Conv.lam
  | x,y => pure (rigid D x y)

-- A common callee can erase its argument. Only choose this path when
-- it yields matching operands. The cuts still require a full proof graph check.
private def common (go : Demand D) :
    (x y : Term) → Oath.Run (Option (Pending (Conv D x y)))
  | .app f x, .app g y => do
    if let .yes eq ← same maxDepth f g then
      let a ← go x y
      for (l,r) in a.cuts do
        if let .miss ← same maxDepth l r then return none
      return some ⟨a.cuts,fun h => Conv.app (by rw [eq]) (a.close h)⟩
    return none
  | _,_ => pure none

def demand (v : PrefixOK E) : Nat → Bool → Demand (equations E)
  | 0,_,_,_ => failure
  | n+1,root,x,y => do
    Oath.tick
    if let .yes eq ← same maxDepth x y then
      if root then return rigid _ x y
      return ⟨[],fun _ => by rw [eq]⟩
    if let some c ← common (demand v n false) x y then return c
    let l ← head v x
    let r ← head v y
    let c ← if let .yes _ ← same maxDepth l.val r.val then
        pure (rigid (equations E) l.val r.val)
      else parts (demand v n false) l.val r.val
    return ⟨c.cuts,fun h => l.property.conv.trans ((c.close h).trans r.property.conv.symm)⟩

-- Only syntactic Pi spines carry pending arguments. A batch supplies its
-- own simultaneous substitution, never a proof of a demanded conversion.
structure OpenType (E : Oath.Env) (Γ : Ctx) (t : Term) where
  ty : Term
  args : List Term
  proof : Pending (Ty E Γ t (sub (pushMany args) ty))

variable {Γ : Ctx} {t : Term}

def ready (A : Term) (p : Pending (Ty E Γ t A)) : OpenType E Γ t :=
  ⟨A,[],by simpa [pushMany] using p⟩

def OpenType.finish (o : OpenType E Γ t) :
    Oath.Run ((A : Term) × Pending (Ty E Γ t A)) := do
  let a ← substituteMany o.ty o.args
  return ⟨a.val,a.property.symm ▸ o.proof⟩

def sortOf (v : PrefixOK E) (o : OpenType E Γ t) :
    Oath.Run ((i : Nat) × Pending (Ty E Γ t (univ i))) := do
  let ⟨a,c⟩ ← o.finish
  let w ← head v a
  match h : w.val with
  | .univ i => return ⟨i,c.cuts,fun z => (c.close z).conv (h ▸ w.property.conv)⟩
  | _ => failure

def functionOf (v : PrefixOK E) (o : OpenType E Γ t) : Oath.Run (OpenType E Γ t) := do
  if let .pi .. := o.ty then
    Oath.tick
    return o
  let ⟨a,c⟩ ← o.finish
  let w ← head v a
  return ready w.val ⟨c.cuts,fun z => (c.close z).conv w.property.conv⟩

def synthOpen (v : PrefixOK E) :
    Nat → (Γ : Ctx) → (t : Term) → Oath.Run (OpenType E Γ t)
  | 0,_,_ => failure
  | _+1,_,.univ i => Oath.tick *> pure (ready (univ (i+1)) ⟨[],fun _ => .univ⟩)
  | _+1,_,.con c => Oath.tick *> pure (ready (signature c) ⟨[],fun _ => .con⟩)
  | _+1,_,.glob i => do
    Oath.tick
    match h : nth E i with
    | none => failure
    | some b => return ready b.ty ⟨[],fun _ => .glob h (v.closed h).1⟩
  | _+1,Γ,.var i => do
    Oath.tick
    match h : nth Γ i with
    | none => failure
    | some A =>
      let a ← liftTerm (i+1) A
      return ready a.val ⟨[],fun _ => a.property.symm ▸ Ty.var h⟩
  | n+1,Γ,.pi A B => do
    Oath.tick
    let ⟨i,a⟩ ← sortOf v (← synthOpen v n Γ A)
    let ⟨j,b⟩ ← sortOf v (← synthOpen v n (A::Γ) B)
    return ready (univ (max i j)) (a.combine b Ty.pi)
  | n+1,Γ,.lam A x => do
    Oath.tick
    let ⟨_,a⟩ ← sortOf v (← synthOpen v n Γ A)
    let ⟨B,b⟩ ← (← synthOpen v n (A::Γ) x).finish
    return ready (pi A B) (a.combine b Ty.lam)
  | n+1,Γ,.app f x => do
    Oath.tick
    let w ← functionOf v (← synthOpen v n Γ f)
    match h : w.ty with
    | .pi A B =>
      let dom ← substituteMany A w.args
      let ⟨X,arg⟩ ← (← synthOpen v n Γ x).finish
      let c ← demand v maxDepth false X dom.val
      let p : Pending (Ty E Γ f (sub (pushMany w.args) (pi A B))) := h ▸ w.proof
      let q : Pending (Ty E Γ x (sub (pushMany w.args) A)) :=
        dom.property ▸ arg.combine c Ty.conv
      return ⟨B,x :: w.args,p.combine q Ty.appMany⟩
    | _ => failure

def obligations (v : PrefixOK E) (A body : Term) : Oath.Run (Pending (Checks E body A)) := do
  let ⟨i,form⟩ ← sortOf v (← synthOpen v maxDepth [] A)
  let ⟨X,b⟩ ← (← synthOpen v maxDepth [] body).finish
  let c ← demand v maxDepth true X A
  return form.combine (b.combine c Ty.conv) (fun u t => ⟨⟨i,u⟩,t⟩)

end OathKernel.Dependent
