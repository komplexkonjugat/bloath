import Oath.BIR.Canonical

/- A complete development contracts exactly the redexes present at the
   start of the pass. Each parallel reduct can take one more parallel
   step to that development. Consequently iterating the pass reaches any
   ground normal form whose existence the model has already proved. -/
namespace Oath.BIR.Development
open Term Model
set_option backward.match.sparseCases false

private def contract : (f a : Term) → Option {r // Root f a r}
  | lam _ b, a => some ⟨inst b a,.beta⟩
  | f, a => reduce f a

private theorem recognized (r : Root f a t) : contract f a = some ⟨t,r⟩ := by
  cases r <;> rfl

private def sweep (D : Defs) : Term → Term
  | glob i => (D i).getD (glob i)
  | f ⋆ a =>
    let g := sweep D f
    let b := sweep D a
    if (contract f a).isSome then ((contract g b).map Subtype.val).getD (g ⋆ b)
    else g ⋆ b
  | pi A B => pi (sweep D A) (sweep D B)
  | lam A b => lam (sweep D A) (sweep D b)
  | t => t

private def ClosedDefs (D : Defs) := ∀ ⦃i t⦄, D i = some t → Closed t

private theorem closedDefs (v : Valid E) : ClosedDefs (interpretation E) := by
  intro i t e
  obtain ⟨b,get,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (v.closed get).2

private theorem triangle (cl : ClosedDefs D) (p : Par D a b) : Par D b (sweep D a) := by
  induction p with
  | @glob i =>
    rw [sweep]
    cases e : D i with
    | none => exact .glob
    | some t => exact .delta e (cl e)
  | delta e _ => rw [sweep,e]; exact .refl _
  | app p q i j =>
    rw [sweep]
    dsimp only
    cases h : contract _ _ with
    | none => exact .app i j
    | some r =>
      obtain ⟨_,s,_⟩ := r.property.transport p q
      obtain ⟨_,t,_⟩ := s.transport i j
      rw [recognized t]
      exact .contract s i j t
  | contract r _ _ s i j =>
    obtain ⟨_,t,u⟩ := s.transport i j
    rw [sweep,recognized r]
    dsimp only
    rw [recognized t]
    exact u
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | _ => exact .refl _

private def passes (D : Defs) (t : Term) : Nat → Term
  | 0 => t
  | n+1 => sweep D (passes D t n)

private theorem cofinal (cl : ClosedDefs D) (r : Red D t u) :
    ∃ n, Red D u (passes D t n) := by
  induction r with
  | refl => exact ⟨0,.refl⟩
  | step _ p ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,(Red.step .refl (triangle cl p)).trans
      (h.map (f := sweep D) (fun q => triangle cl (triangle cl q)))⟩

-- A failed observation is the only possible continuation. This singleton
-- domain predicate carries no data or existentially chosen bound.
private inductive Stops (D : Defs) (read : Term → Option α) : Term → Prop where
  | step {t} (next : read t = none → Stops D read (sweep D t)) : Stops D read t

private theorem stops {read : Term → Option α} (cl : ClosedDefs D) (h : Conv D t u)
    (rigid : ∀ {s}, Par D u s → s = u) (seen : read u = some x) : Stops D read t := by
  have normal {s} (r : Red D u s) : s = u := by
    induction r with
    | refl => rfl
    | step _ p ih => subst_vars; exact rigid p
  obtain ⟨_,r,s⟩ := h
  obtain ⟨n,p⟩ := cofinal cl r
  have done : Stops D read (passes D t n) := by
    rw [normal (s.trans p)]
    exact .step fun fail => by rw [seen] at fail; contradiction
  clear p
  induction n with
  | zero => exact done
  | succ n ih => exact ih (.step fun _ => done)

private noncomputable def observe {read : Term → Option α} (cl : ClosedDefs D) (h : Stops D read t) :
    {x // ∃ u, Red D t u ∧ read u = some x} :=
  Stops.rec (motive := fun t _ => {x // ∃ u, Red D t u ∧ read u = some x})
    (fun {t} _ next =>
      match e : read t with
      | some x => ⟨x,t,.refl,e⟩
      | none =>
        let y := next e
        ⟨y.val,by
          obtain ⟨u,r,ok⟩ := y.property
          exact ⟨u,(Red.step .refl (triangle cl (.refl t))).trans r,ok⟩⟩) h

private def number : Term → Option Nat
  | con .zero => some 0
  | con .succ ⋆ n => (number n).map Nat.succ
  | _ => none

private theorem number_seen (n : Nat) : number (numeral n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral,number,ih,Option.map_some]

private theorem number_sound (h : number t = some n) : t = numeral n := by
  fun_induction number t generalizing n
  · cases h; rfl
  · rename_i ih
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih e]; rfl
  · contradiction

private theorem number_step {n} (p : Par D (numeral n) s) : s = numeral n := by
  induction n generalizing s with
  | zero => cases p; rfl
  | succ n ih =>
    cases p with
    | app f a => cases f; rw [ih a]; rfl
    | contract r => cases r

private def bit : Term → Option Bool
  | con .yes => some true
  | con .no => some false
  | _ => none

private theorem bit_step {b} (p : Par D (boolean b) s) : s = boolean b := by
  cases b <;> cases p <;> rfl

private theorem bit_sound (h : bit t = some b) : t = boolean b := by
  unfold bit at h
  split at h <;> cases h <;> rfl

private noncomputable def readout {quote : α → Term} {read : Term → Option α}
    (cl : ClosedDefs D) (h : ∃ x, Conv D t (quote x))
    (rigid : ∀ {x s}, Par D (quote x) s → s = quote x)
    (seen : ∀ x, read (quote x) = some x) (sound : ∀ {u x}, read u = some x → u = quote x) :
    {x // Conv D t (quote x)} :=
  let y := observe cl (read := read) (t := t) (by
    obtain ⟨x,e⟩ := h
    exact stops cl e rigid (seen x))
  ⟨y.val,by
    obtain ⟨_,r,ok⟩ := y.property
    rw [sound ok] at r
    exact r.conv⟩

noncomputable def truth (v : Valid E) (h : Bit (interpretation E) t) :
    {b // Truth (interpretation E) t b} :=
  readout (quote := boolean) (read := bit) (closedDefs v) (canonical_bit h)
    bit_step (by intro b; cases b <;> rfl) bit_sound

noncomputable def value (v : Valid E) (h : Number (interpretation E) t) :
    {n // Denotes (interpretation E) t n} :=
  readout (quote := numeral) (closedDefs v) (canonical_number h) number_step number_seen number_sound

end Oath.BIR.Development
