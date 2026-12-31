import OathKernel.Ordinal

/- The order here is execution order. A word itself is written outermost first.
   The mediator may be chosen separately even for a single provider. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

theorem comp_iff_level (w : List Nat) (F : Operator) : Comp w F ↔ Level w F := by
  induction w generalizing F with
  | nil => exact Level.zero.symm
  | cons i w ih => simp only [Comp,ih,factor_stage i w]

def RankLE (u v : List Nat) := rankWord u = rankWord v ∨ lowerWord u v

theorem comp_order (u v : List Nat) :
    (∀ F, Comp u F → Comp v F) ↔ RankLE u v := by
  simp only [comp_iff_level]
  exact inclusion_order u v

theorem comp_separation {u v : List Nat} (h : lowerWord u v) (F : Operator)
    (p : Comp u F) (z : Predicate) : F z ≠ tower v z :=
  principal_separation h ((comp_iff_level ..).mp p) z

def requiredWord : Bool → Nat → List Nat
  | _, 0 => [0]
  | false, i+1 => [0,i]
  | true, i+1 => [i+1]

theorem mediator_ranks (i : Nat) (b : Bool) :
    rankWord (requiredWord b 0) = [0] ∧
    rankWord (requiredWord false (i+1)) = [i,0] ∧
    rankWord (requiredWord true (i+1)) = [i+1] := by
  refine ⟨rfl,?_,rfl⟩
  have a : Asc [0,i] :=
    .cons (fun _ _ => Nat.zero_le _) (.cons (fun _ h => by contradiction) .nil)
  rw [requiredWord,rankWord,a.fixed]; rfl

/- Resetting the parent makes the lower query independent of the new table.
   Read the two halves of the jump inside a single top-level table binder. -/
theorem ordinary_mediator (i : Nat) : Level [0,i] (publicQuery false (i+1)) := by
  let s := over (jump i)
  have cur : Readable s (jump i) := .current
  have p : Readable s (fun z => z) := cur.first
  have t : Readable (deepScope false s) (fun z => first z.full) := .new
  have lo : Slice false 0 (deepScope false s)
      (fun z y => lowerTest false i z.old zeroPred y.left y.right) :=
    ((cur.rest.child false).test Routed.input).congr (fun _ _ => (lower_query ..).symm)
  have law : Slice false 0 (deepScope false s)
      (fun z _ => Equations false (i+1) z.old zeroPred (first z.full)) :=
    (p.child false).laws .zero t (l := fun z => lowerTest false i z.old zeroPred) lo
  have q := Slice.bind (P := fun p r y => Equations false (i+1) p zeroPred r ∧ query r y y)
    (law.and (t.test (Routed.input.pair .input)))
  exact (Level.step ..).mpr ((over_iff 1 (jump i) _).mp
    (q.congr (fun p y => projected_query false (i+1) p y y)))

theorem mediator_upper (b : Bool) (k : Nat) :
    Level (requiredWord b k) (publicQuery b k) := by
  cases k with
  | zero => exact (single_level ..).mpr (represent_at b 0 .input .input)
  | succ i =>
    cases b
    · exact ordinary_mediator i
    exact (single_level ..).mpr (represent_at true (i+1) .input .input)

theorem stage_or_below (k : Nat) (w : List Nat) :
    Incl [k] w ∨ ∀ j ∈ w, j < k := by
  induction w with
  | nil => exact .inr (by simp)
  | cons j w ih =>
    rcases Nat.lt_or_ge j k with p | p
    · rcases ih with g|g
      · exact .inl (g.trans (pad_outer [j] w))
      refine .inr (fun i e => ?_)
      rcases List.mem_cons.mp e with rfl|u
      · exact p
      exact g i u
    exact .inl ((raise_stage p).trans (pad_inner [j] w))

theorem mediator_lower {w : List Nat} {b : Bool} {k : Nat} {p : Predicate} {F : Operator}
    (h : Level w F) (e : Between b k p (F p)) : Incl (requiredWord b k) w := by
  cases b with
  | true =>
    rcases stage_or_below k w with inc|lt
    · cases k <;> exact inc
    exact (no_height_link ((below_height ..).mpr ⟨w,lt,h⟩) p e).elim
  | false =>
    cases k with
    | zero =>
      rcases stage_or_below 0 w with inc|lt
      · exact inc
      have a : Height 0 F := (below_height ..).mpr ⟨w,lt,h⟩
      exact (no_depth_link a.flat p e).elim
    | succ i =>
      have bad (a : Incl w [i]) := no_depth_link ((single_level ..).mp (a F h)) p e
      rcases earlier_cases (rankWord [i]) (rankWord w) with eq|lt|lt
      · exact (bad ((same_level ..).mpr eq).2).elim
      · exact successor_inclusion (u := [i]) lt
      exact (bad (strict_word (u := w) (v := [i]) lt).1).elim

theorem forced_mediator (w : List Nat) (b : Bool) (k : Nat) (p : Predicate) :
    (∃ F, Comp w F ∧ Between b k p (F p)) ↔ RankLE (requiredWord b k) w := by
  rw [← comp_order]
  constructor
  · rintro ⟨_,a,e⟩
    simp only [comp_iff_level] at *
    exact mediator_lower a e
  intro inc
  exact ⟨_,inc _ ((comp_iff_level ..).mpr (mediator_upper b k)),(forced_summary ..).mpr rfl⟩

theorem mediator_visits (i m : Nat) (p : Predicate) :
    ((∃ F, visitClass i m F ∧ Between false (i+1) p (F p)) ↔ 2 ≤ m) ∧
    ¬∃ F, visitClass i m F ∧ Between true (i+1) p (F p) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨F,u,e⟩
    have h := (visits_exact ..).mp u
    rcases Nat.lt_or_ge m 2 with small|le
    · have a := rounds_rise (k := i) (Nat.le_of_lt_succ small) F h
      exact (no_depth_link ((single_level i F).mp a) p e).elim
    exact le
  · intro le
    have inc : Incl [0,i] (rounds i 2) :=
      (raise_stage (Nat.zero_le i)).append (Incl.identity [i])
    exact ⟨_,(visits_exact ..).mpr (rounds_rise le _ (inc _ (ordinary_mediator i))),
      (forced_summary ..).mpr rfl⟩
  rintro ⟨F,u,e⟩
  exact no_height_link ((height_union ..).mpr ⟨m,(visits_exact ..).mp u⟩) p e

end OathKernel
