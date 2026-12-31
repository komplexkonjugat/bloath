import OathKernel.Factor

/- A variation of the meaning of one layer of consecutive predicate
   quantifiers. The variation is a countermodel for a fragment of the
   rules, never a new admissible interpretation of full certificates. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

def layerNumber (f : Nat → Nat) : Head → Nat
  | .hide c _ => if f c = 0 then 0 else f c + 1
  | .conj .. | .atom .. | .probe .. | .imp .. | .disj .. | .ex .. |
    .eq .. | .top | .bot => 1
  | _ => 0

def Numbered (t : Table) (f : Nat → Nat) :=
  ∀ i, i < t.size → f i = layerNumber f (hd t i)

variable {t v w : Table} {rs ss : List Row} {f : Nat → Nat} {i j k : Nat} {h : Head}
  {pol : Bool} {ω : Relations} {d : Den}

theorem Numbered.atHead (p : Numbered t f) (e : hd t i = h)
    (good : h ≠ .bad := by intro; contradiction) : f i = layerNumber f h := by
  rw [p _ (head_lt e good),e]

theorem Numbered.push (p : Numbered t f) (order : Ordered t) (ok : arity t h = true) :
    Numbered (add t h) (updateVar f t.size (layerNumber f h)) := by
  let g := updateVar f t.size (layerNumber f h)
  have same (u : Head) (a : before t.size u) : layerNumber f u = layerNumber g u := by
    cases u <;> try rfl
    change _ < t.size at a
    simp only [layerNumber,g,updateVar,ite_eq_right (Nat.ne_of_lt a)]
  intro i lt
  rw [add,Array.size_push] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [hd,old_peek (Nat.ne_of_lt l)]
    have a : before t.size (hd t i) := by
      have q := order i
      cases e : hd t i <;> rw [e] at q <;> simp only [before] at * <;>
        first | trivial | exact Nat.lt_trans q l |
          exact ⟨Nat.lt_trans q.1 l,Nat.lt_trans q.2 l⟩ |
          exact ⟨Nat.lt_trans q.1 l,Nat.lt_trans q.2.1 l,Nat.lt_trans q.2.2 l⟩
    exact (ite_eq_right (Nat.ne_of_lt l)).trans ((p i l).trans (same _ a))
  rw [hd,new_peek]
  exact (ite_eq_left rfl).trans (same h (arity_before ok))

theorem read_numbered (p : Numbered t f) (model : Model ω t d)
    (read : readNodes t rs = some (v,[])) : ∃ g, Numbered v g := by
  induction rs generalizing t f d with
  | nil => cases read; exact ⟨f,p⟩
  | cons r rs ih =>
    rw [readNodes] at read
    split at read
    · dsimp only at read
      split at read
      next ok => exact ih (p.push model.ordered ok) (model.grow ok) read
      contradiction
    cases read

def varyHead (f : Nat → Nat) (k : Nat) (pol : Bool) : Head → Head
  | .hide c j => if f c = k+1 then (if pol then .top else .bot) else .hide c j
  | e => e

structure Varies (f : Nat → Nat) (k : Nat) (pol : Bool) (t v : Table) : Prop where
  length : v.size = t.size
  head : ∀ i, hd v i = varyHead f k pol (hd t i)
  vars : ∀ i, fv v i = fv t i
  rels : ∀ i, fr v i = fr t i

theorem Varies.atHead (p : Varies f k pol t v) (e : hd t i = h) :
    hd v i = varyHead f k pol h := by rw [p.head,e]

theorem Varies.types (p : Varies f k pol t v) (i : Nat) :
    value v i = value t i ∧ formula v i = formula t i := by
  rw [value,formula,p.head,value,formula]
  cases hd t i <;> try exact ⟨rfl,rfl⟩
  rename_i c j
  by_cases eq : f c = k+1 <;> cases pol <;> simp [varyHead,eq]

theorem Varies.arity_eq (p : Varies f k pol t v) (h : Head) : arity v h = arity t h := by
  cases h <;> simp only [arity,fun i => (p.types i).1,fun i => (p.types i).2]

theorem Varies.masks (p : Varies f k pol t v) (h : Head) :
    mask v h = mask t h ∧ relMask v h = relMask t h := by
  cases h <;> simp only [mask,relMask,p.vars,p.rels,and_self]

theorem Varies.absent (p : Varies f k pol t v) (a : OathKernel.absent t i j) :
    OathKernel.absent v i j := by rw [OathKernel.absent,p.rels]; exact a

theorem Varies.fresh (p : Varies f k pol t v) (a : OathKernel.fresh t i j) :
    OathKernel.fresh v i j := by rw [OathKernel.fresh,p.vars]; exact a

theorem push_peek {c : Cell} (ne : i ≠ t.size) : peek (t.push c) i = peek t i := by
  by_cases lt : i < t.size
  · simp only [peek,Array.getElem?_push_lt lt,Array.getElem?_eq_getElem lt]
  have gt := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (Ne.symm ne)
  rw [out_peek (t := t.push c) (by rw [Array.size_push]; exact gt),out_peek (Nat.le_of_lt gt)]

theorem push_last (t : Table) (c : Cell) : peek (t.push c) t.size = c := by simp [peek]

theorem constant_masks (m : Model ω v d) (c : Head) (e : c = .top ∨ c = .bot) (x y : Nat) :
    Model ω (v.push ⟨c,x,y⟩) (extend ω d v.size c) := by
  have new := m.grow (h := c) (by rcases e with rfl|rfl <;> rfl)
  have same (i : Nat) : hd (v.push ⟨c,x,y⟩) i = hd (add v c) i := by
    by_cases h : i = v.size
    · rw [h,hd,push_last,hd,new_peek]
    rw [hd,push_peek h,hd,old_peek h]
  refine ⟨fun i => by rw [same]; exact new.ordered i,fun i => by rw [same]; exact new.eval i,
    ?_,?_,new.data⟩
  · intro i j a ρ z
    by_cases h : i = v.size
    · rw [h,new.eval,hd,new_peek]
      rcases e with rfl|rfl <;> rfl
    apply new.free
    rw [fresh,fv,old_peek h]
    rw [fresh,fv,push_peek h] at a
    exact a
  intro i j a ρ z
  by_cases h : i = v.size
  · rw [h,new.eval,hd,new_peek]
    rcases e with rfl|rfl <;> rfl
  apply new.stable
  rw [absent,fr,old_peek h]
  rw [absent,fr,push_peek h] at a
  exact a

theorem Varies.push (p : Varies f k pol t v) (m : Model ω v d) (ok : arity t h = true) :
    ∃ w e, Varies f k pol (add t h) w ∧ Model ω w e := by
  let c := varyHead f k pol h
  let next : Cell := ⟨c,mask t h,relMask t h⟩
  refine ⟨v.push next,extend ω d v.size c,?_,?_⟩
  · have old (i : Nat) (ne : i ≠ t.size) : peek (v.push next) i = peek v i :=
      push_peek (by rw [p.length]; exact ne)
    have last : peek (v.push next) t.size = next := by rw [← p.length,push_last]
    constructor
    · rw [add,Array.size_push,Array.size_push,p.length]
    · intro i
      by_cases a : i = t.size
      · rw [a,hd,last,hd,new_peek]
      rw [hd,old _ a,hd,old_peek a]; exact p.head i
    · intro i
      by_cases a : i = t.size
      · rw [a,fv,last,fv,new_peek]
      rw [fv,old _ a,fv,old_peek a]; exact p.vars i
    intro i
    by_cases a : i = t.size
    · rw [a,fr,last,fr,new_peek]
    rw [fr,old _ a,fr,old_peek a]; exact p.rels i
  · by_cases eq : c = h
    · unfold next
      rw [eq,← (p.masks h).1,← (p.masks h).2]
      exact m.grow (by rw [p.arity_eq]; exact ok)
    apply constant_masks m c
    unfold c at *
    cases h <;> try exact False.elim (eq rfl)
    rw [varyHead] at *
    split at eq
    next a => rw [ite_eq_left a]; cases pol <;> simp
    exact False.elim (eq rfl)

theorem variations (f : Nat → Nat) (k : Nat) (pol : Bool) (ω : Relations)
    (read : readNodes #[] rs = some (t,[])) :
    ∃ v d, Varies f k pol t v ∧ Model ω v d := by
  have grow {x y : Table} {d : Den} (p : Varies f k pol x y) (m : Model ω y d)
      (h : readNodes x rs = some (t,[])) : ∃ v e, Varies f k pol t v ∧ Model ω v e := by
    clear read
    induction rs generalizing x y d with
    | nil => cases h; exact ⟨_,_,p,m⟩
    | cons r rs ih =>
      rw [readNodes] at h
      split at h
      · dsimp only at h
        split at h
        next ok =>
          obtain ⟨u,e,q,n⟩ := p.push m ok
          exact ih q n h
        contradiction
      cases h
  exact grow (y := #[]) ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ (empty_model ω) read

end OathKernel
