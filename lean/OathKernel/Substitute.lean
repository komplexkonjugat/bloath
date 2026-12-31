import OathKernel.Hierarchy

/- The external service may itself be specified by a formula. Replacing
   a service call by that formula costs nothing when the replacement has
   strictly smaller depth than the available bound. Only the extension
   test on the first new predicate needs to see the old service. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

abbrev Operator := Predicate → Predicate

variable {A : Type} {s : A → Scope} {b : Bool} {v : A → Predicate}
  {i j k n : Nat} {F G : Operator} {c : Tree}

theorem Describes.weaken (p : Describes i F) (le : i ≤ n) : Describes n F :=
  (base_slice ..).mp (p.slice le baseScope false)

theorem op_ext (e : ∀ p x, F p x ↔ G p x) : F = G :=
  funext fun p => funext fun x => propext (e p x)

theorem Readable.interpret (a : Readable s v) (c : Tree) (le : i ≤ n) :
    Slice b n s (fun z => truth i (v z) c) := by
  induction c using classify.induct generalizing A i n with
  | case1 => simpa only [truth_eq,classify] using (Slice.bot (s := s) (b := b) (k := n))
  | case2 op =>
    have tag (j : Nat) : Slice b n s (fun _ _ => op = key j) := .eq (.constant op) (.constant _)
    apply (((tag 0).and (.eq Routed.input.left Routed.input.right)).or
      ((tag 1).and (a.test .input))).congr
    intro z x
    rw [truth_eq]; rfl
  | case3 op x y ih₁ ih₂ =>
    have tag (j : Nat) : Slice b n s (fun _ _ => op = key j) := .eq (.constant op) (.constant _)
    have l := ih₁ a le
    have r := ih₂ a le
    have d : Slice b n s (fun z => lowerAt i (v z) x) := by
      cases i with
      | zero => exact .bot
      | succ i =>
        cases n with
        | zero => exact False.elim (Nat.not_lt_zero _ le)
        | succ n =>
          have cur : Readable (deepScope b s) (fun z => OathKernel.first z.full) := .new
          exact Slice.bind (P := fun z q u => Extends (v z) q ∧ truth i q x u)
            (((a.child b).extension cur).and (ih₁ cur (Nat.le_of_succ_le_succ le)))
    have out := ((tag 0).and (l.and r)).or (((tag 1).and (l.or r)).or
      (((tag 2).and (l.imp r)).or (((tag 3).and l.all).or (((tag 4).and l.ex).or
        (((tag 5).and (r.pull ⟨x,fun _ => rfl⟩)).or ((tag 6).and d))))))
    apply out.congr
    intro z u
    simp only [truth_eq]
    rfl

theorem Readable.replace (a : Readable s v) (p : Describes i F) (le : i ≤ n) :
    Slice b n s (fun z => F (v z)) := by
  obtain ⟨c,e⟩ := p
  exact (a.interpret c le).congr (fun _ _ => e _ _)

theorem Describes.enterService (p : Describes i G) (le : i ≤ n) (c : Tree) (fit : j ≤ n) :
    Describes (n+1) (fun z => lowerAt (j+1) (G z) c) := by
  apply (base_slice ..).mp
  have child : Readable (deepScope false baseScope) (fun z => first z.full) := .new
  have old : Readable baseScope (fun z => z) := .current
  have e : Slice false n (deepScope false baseScope)
      (fun z _ => Extends (G z.old) (first z.full)) :=
    ((child.rest.test Routed.input.left).iff
      (((old.child false).replace p le).pull Routed.input.left)).all
  exact Slice.bind (P := fun z q x => Extends (G z) q ∧ truth j q c x)
    (e.and (child.interpret c fit))

theorem substitute (p : Describes j F) (q : Describes i G)
    (outer : j ≤ n) (inner : i ≤ n) (room : j = 0 ∨ i < n) :
    Describes n (F ∘ G) := by
  obtain ⟨c,e⟩ := p
  apply Describes.congr (F := fun z => truth j (G z) c) _ (fun _ _ => e _ _)
  clear e
  induction c using classify.induct with
  | case1 => simpa only [truth_eq,classify] using (Describes.bot (n := n))
  | case2 op =>
    have tag (a : Nat) : Describes n (fun _ _ => op = key a) := .eq (.constant op) (.constant _)
    apply (((tag 0).and .equal).or ((tag 1).and (q.weaken inner))).congr
    intro z x; rw [truth_eq]; rfl
  | case3 op a d ih₁ ih₂ =>
    have tag (k : Nat) : Describes n (fun _ _ => op = key k) := .eq (.constant op) (.constant _)
    have step : Describes n (fun z => lowerAt j (G z) a) := by
      cases j with
      | zero => exact .bot
      | succ j =>
        cases n with
        | zero => exact False.elim (Nat.not_lt_zero _ outer)
        | succ n =>
          exact q.enterService
            (Nat.le_of_lt_succ (room.resolve_left (Nat.succ_ne_zero _))) a
            (Nat.le_of_succ_le_succ outer)
    have out := ((tag 0).and (ih₁.and ih₂)).or (((tag 1).and (ih₁.or ih₂)).or
      (((tag 2).and (ih₁.imp ih₂)).or (((tag 3).and ih₁.all).or (((tag 4).and ih₁.ex).or
        (((tag 5).and (ih₂.pull ⟨a,fun _ => rfl⟩)).or ((tag 6).and step))))))
    apply out.congr
    intro z u
    simp only [truth_eq]
    rfl

theorem Describes.post (p : Describes 0 F) (q : Describes n G) : Describes n (F ∘ G) :=
  substitute p q (Nat.zero_le _) (Nat.le_refl _) (.inl rfl)

theorem Describes.pre (p : Describes n F) (q : Describes 0 G) : Describes n (F ∘ G) := by
  apply substitute p q (Nat.le_refl _) (Nat.zero_le _)
  cases n
  · exact .inl rfl
  exact .inr (Nat.zero_lt_succ _)

theorem Describes.pack (p : Describes n F) (q : Describes n G) :
    Describes n (fun z => packPred (F z) (G z)) := by
  have tag : Describes n (fun _ x => x.left = .nil) := .eq Routed.input.left .nil
  apply ((tag.and (p.pull Routed.input.right)).or ((tag.imp .bot).and
    (q.pull Routed.input.right))).congr
  intro z x
  by_cases h : x.left = .nil <;> simp [h,packPred]

end OathKernel
