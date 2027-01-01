import Oath.Weak

namespace Oath
open Term
set_option backward.match.sparseCases false

/-- A miss permits a different comparison strategy. Running out of fuel
    aborts the whole computation, including speculative comparisons. -/
inductive Found (P : Prop) where
  | yes : P → Found P
  | miss

def Found.map (f : P → Q) : Found P → Found Q
  | .yes p => .yes (f p)
  | .miss => .miss

abbrev Compare (R : Term → Term → Prop) := (a b : Term) → Run (Found (R a b))

private def atom {α : Type} [DecidableEq α] (c : α → Term)
    {R : Term → Term → Prop} (refl : ∀ t, R t t) (i j : α) : Run (Found (R (c i) (c j))) :=
  if h : i = j then pure (.yes (by rw [h]; exact refl _)) else pure .miss

private def children {R : Term → Term → Prop} (op : Term → Term → Term)
    (congr : ∀ ⦃a b x y⦄, R a b → R x y → R (op a x) (op b y)) (cmp : Compare R)
    (a x b y : Term) : Run (Found (R (op a x) (op b y))) := do
  match ← cmp a b with
  | .miss => return .miss
  | .yes p => return (← cmp x y).map (congr p)

/- Shared descent for syntax identity and conversion of weak heads.
   Never call an unbounded structural equality procedure on a shared DAG. -/
private def descend {R : Term → Term → Prop} (refl : ∀ t, R t t)
    (app : ∀ ⦃a b x y⦄, R a b → R x y → R (a ⋆ x) (b ⋆ y))
    (prod : ∀ ⦃a b x y⦄, R a b → R x y → R (pi a x) (pi b y))
    (abs : ∀ ⦃a b x y⦄, R a b → R x y → R (lam a x) (lam b y))
    (cmp : Compare R) : Compare R
  | .var i, .var j => atom var refl i j
  | .glob i, .glob j => atom glob refl i j
  | .univ i, .univ j => atom univ refl i j
  | .con c, .con d => atom con refl c d
  | .app a x, .app b y => children Term.app app cmp a x b y
  | .pi a x, .pi b y => children pi prod cmp a x b y
  | .lam a x, .lam b y => children lam abs cmp a x b y
  | _, _ => pure .miss

private theorem congr₂ (op : Term → Term → Term) ⦃a b x y : Term⦄
    (h : a = b) (p : x = y) : op a x = op b y := by rw [h,p]

def identical : Nat → Compare Eq
  | 0, _, _ => failure
  | d+1, a, b => tick *> descend (R := Eq) Eq.refl (congr₂ Term.app)
      (congr₂ pi) (congr₂ lam) (identical d) a b

private def common {D : Defs} (cmp : Compare (Conv D)) : Compare (Conv D)
  | f ⋆ a, g ⋆ b => do
    match ← identical maxDepth f g with
    | .miss => return .miss
    | .yes e => return (← cmp a b).map (Conv.app (by rw [e]))
  | _, _ => pure .miss

def equal (E : Env) (v : Valid E) : Nat → Compare (Conv (defs E))
  | 0, _, _ => failure
  | d+1, a, b => do
    tick
    if let .yes e ← identical maxDepth a b then return .yes (by rw [e])
    if let .yes e ← common (equal E v d) a b then return .yes e
    let x ← weak E v maxDepth a
    let y ← weak E v maxDepth b
    let result ← descend (R := Conv (defs E)) Conv.refl (fun _ _ _ _ => Conv.app)
      (fun _ _ _ _ => Conv.pi) (fun _ _ _ _ => Conv.lam) (equal E v d) x.val y.val
    return result.map fun e => x.property.conv.trans (e.trans y.property.conv.symm)

namespace ReplayCheck

private abbrev Compare (R : Term → Term → Prop) := (a b : Term) → Eval (Found (R a b))

private def both {R : Term → Term → Prop} (op : Term → Term → Term)
    (congr : ∀ ⦃a b x y⦄, R a b → R x y → R (op a x) (op b y)) (cmp : Compare R)
    (a x b y : Term) : Eval (Found (R (op a x) (op b y))) := do
  match ← cmp a b with
  | .miss => return .miss
  | .yes p => return (← cmp x y).map (congr p)

-- Structural comparison is itself metered. An ordinary miss can still
-- fall back to reduction; a stopped comparison must propagate unchanged.
private def compareHeads {R : Term → Term → Prop} (refl : ∀ t, R t t)
    (app : ∀ ⦃a b x y⦄, R a b → R x y → R (a ⋆ x) (b ⋆ y))
    (prod : ∀ ⦃a b x y⦄, R a b → R x y → R (pi a x) (pi b y))
    (abs : ∀ ⦃a b x y⦄, R a b → R x y → R (lam a x) (lam b y))
    (cmp : Compare R) : Compare R
  | .app a x, .app b y => both Term.app app cmp a x b y
  | .pi a x, .pi b y => both pi prod cmp a x b y
  | .lam a x, .lam b y => both lam abs cmp a x b y
  | .var i, .var j | .glob i, .glob j | .univ i, .univ j =>
    if h : i = j then pure (.yes (by rw [h]; exact refl _)) else pure .miss
  | .con c, .con d =>
    if h : c = d then pure (.yes (by rw [h]; exact refl _)) else pure .miss
  | _, _ => pure .miss

private def same : Nat → Compare Eq
  | 0, _, _ => refuse .depth "identity"
  | d+1, a, b => spend "identity" *> compareHeads (R := Eq) Eq.refl (congr₂ Term.app)
      (congr₂ pi) (congr₂ lam) (same d) a b

private def arguments {D : Defs} (cmp : Compare (Conv D)) : Compare (Conv D)
  | f ⋆ a, g ⋆ b => do
    match ← same maxDepth f g with
    | .miss => return .miss
    | .yes e => return (← cmp a b).map (Conv.app (by rw [e]))
  | _, _ => pure .miss

def convert (E : Env) (v : Valid E) : Nat → Compare (Conv (defs E))
  | 0, _, _ => refuse .depth "conversion"
  | d+1, a, b => do
    spend "conversion"
    if let .yes e ← same maxDepth a b then return .yes (by rw [e])
    if let .yes e ← arguments (convert E v d) a b then return .yes e
    let x ← head E v a
    let y ← head E v b
    let result ← compareHeads (R := Conv (defs E)) Conv.refl (fun _ _ _ _ => Conv.app)
      (fun _ _ _ _ => Conv.pi) (fun _ _ _ _ => Conv.lam) (convert E v d) x.val y.val
    return result.map fun e => x.property.conv.trans (e.trans y.property.conv.symm)

end ReplayCheck
end Oath
