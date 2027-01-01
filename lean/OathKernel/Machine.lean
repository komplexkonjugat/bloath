import OathKernel.Rules

namespace OathKernel

set_option backward.match.sparseCases false

structure Book where
  plugs : Plugs := #[]
  facts : Facts := #[]

def submit (t : Table) (g : Grants) (b : Book) (r : Row) : Option Book :=
  if r.op < 32 then
    match plugStep t b.plugs r with
    | none => none
    | some p => some {b with plugs := b.plugs.push p}
  else
    match infer t g b.plugs b.facts r with
    | none => none
    | some p =>
      if formula t p.a && formula t p.b then some {b with facts := b.facts.push p} else none

def finish (s : Request) (b : Book) (r : Row) : Option Nat :=
  if r.op = 31 ∧ r.b = 0 ∧ r.c = 0 ∧ r.d = 0 ∧ r.e = 0 ∧ r.f = 0 then
    match b.facts[r.a]? with
    | none => none
    | some p =>
      if p.a = s.domain ∧ p.b = s.observation then some p.used else none
  else none

def verify (s : Request) (proof : List Row) : Option Nat :=
  match readNodes s.nodes proof with
  | none => none
  | some (t, rs) =>
    match rs.reverse with
    | [] => none
    | r :: rev =>
      match rev.reverse.foldlM (submit t s.grants) {} with
      | none => none
      | some b => finish s b r

def traceStep (w : Paths) (r : Row) : Paths :=
  if r.op < 32 then w else w.push (parents w r)

def Exact (s : Request) (proof : List Row) (mask : Nat) :=
  ∃ t rs r rows, readNodes s.nodes proof = some (t, rs) ∧ rs = rows ++ [r] ∧ r.op = 31 ∧
    ∀ k, hit mask k = true ↔ follows (rows.foldl traceStep #[]) r.a k

structure Sound (d : Den) (g : Grants) (b : Book) (w : Paths) : Prop where
  plugs : Correct b.plugs d
  ledger : Ledger d g b.facts
  paths : Tracks b.facts w

variable {ω : Relations} {t : Table} {u : Plugs} {d : Den} {r : Row} {p : Fact}
  {g : Grants} {f : Facts} {w : Paths} {b b' : Book} {s : Request} {rows : List Row} {z : Nat}

theorem follows_push (lt : i < w.size) (k : Nat) (x : Nat → Prop) :
    follows (w.push x) i k ↔ follows w i k := by
  simp only [follows, Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]

theorem Tracks.grow (tr : Tracks f w) (h : ∀ i, hit p.used i = true ↔ x i) :
    Tracks (f.push p) (w.push x) := by
  refine ⟨by simp only [Array.size_push, tr.1], ?_⟩
  intro i q e k
  have lt : i < (f.push p).size := by
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp e
    exact lt
  rw [Array.size_push] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | eq
  · rw [follows_push (tr.1 ▸ l)]
    apply tr.2
    rwa [Array.getElem?_push_lt l, ← Array.getElem?_eq_getElem l] at e
  · subst i
    rw [Array.getElem?_push_size, Option.some.injEq] at e
    subst q
    rw [tr.1, h k]
    simp only [follows, Array.getElem?_push_size, Option.some.injEq, exists_eq_left']

theorem submit_sound (m : Model ω t d) (size : g.size ≤ 64)
    (l : Sound d g b w) (h : submit t g b r = some b') : Sound d g b' (traceStep w r) := by
  unfold submit at h
  unfold traceStep
  split at h
  next lt =>
    rw [ite_eq_left lt]
    split at h
    · contradiction
    next p hp =>
      cases h
      exact ⟨plug_sound m l.plugs hp, l.ledger, l.paths⟩
  next ge =>
    rw [ite_eq_right ge]
    split at h
    · contradiction
    next p hp =>
      split at h
      · cases h
        refine ⟨l.plugs, ?_, l.paths.grow (infer_exact size l.paths hp)⟩
        intro q mem
        rcases Array.mem_push.mp mem with old | rfl
        · exact l.ledger _ old
        · exact infer_sound m size l.plugs l.ledger hp
      contradiction

theorem block_sound (m : Model ω t d) (size : g.size ≤ 64)
    (l : Sound d g b w) (h : rows.foldlM (submit t g) b = some b') :
    Sound d g b' (rows.foldl traceStep w) := by
  induction rows generalizing b w with
  | nil => cases h; exact l
  | cons r rs ih =>
    rw [List.foldlM_cons] at h
    cases step : submit t g b r with
    | none => rw [step] at h; contradiction
    | some b' =>
      rw [step] at h
      exact ih (submit_sound m size l step) h

theorem empty_sound (d : Den) (g : Grants) : Sound d g {} #[] := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro p h; simp at h
  · intro p h; simp at h
  · intro i p h; simp at h

structure Checked (s : Request) (proof : List Row) (z : Nat) : Prop where
  bounded : z < 2 ^ 64
  authorized : inScope s.grants z
  exactPaths : Exact s proof z
  entails : Valid s z

theorem verify_sound (sc : Scoped s) (models : ∀ ω, ∃ d, Model ω s.nodes d)
    (h : verify s rows = some z) : Checked s rows z := by
  unfold verify at h
  split at h
  · contradiction
  next nodes rs grow =>
    split at h
    · contradiction
    next answer rev sep =>
      split at h
      · contradiction
      next book replay =>
        unfold finish at h
        split at h
        next tag =>
          split at h
          · contradiction
          next fact look =>
            split at h
            next goal =>
              cases h
              obtain ⟨v, mv⟩ := models (fun _ _ => False)
              obtain ⟨v', mw, _⟩ := read_extends mv grow
              have log := block_sound mw sc.size (empty_sound _ _) replay
              have j := log.ledger.get look
              refine ⟨j.size, j.authorized, ?_, ?_⟩
              · refine ⟨nodes, rs, answer, rev.reverse, grow, ?_, tag.1, log.paths.2 _ _ look⟩
                have eq := congrArg List.reverse sep
                simpa only [List.reverse_reverse, List.reverse_cons] using eq
              · intro ω d m req ρ a
                obtain ⟨w, mw', agree⟩ := read_extends m grow
                have freshBook := block_sound mw' sc.size (empty_sound _ _) replay
                have ok := (freshBook.ledger.get look).derivation (requires_extend agree sc req)
                unfold Fact.holds Entails at ok
                rw [goal.1, goal.2] at ok
                rw [agree _ (formula_lt sc.observation)]
                apply ok
                rwa [← agree _ (formula_lt sc.domain)]
            contradiction
        contradiction

/- A shared library prefix contributes exactly once. Its conclusion
   addresses and support bits remain available throughout a suffix. -/
theorem checked_prefix (xs ys : List Row) (t : Table) (g : Grants) (b : Book) :
    (xs ++ ys).foldlM (submit t g) b =
      (xs.foldlM (submit t g) b).bind (fun saved => ys.foldlM (submit t g) saved) :=
  List.foldlM_append

theorem retains_fact {i : Nat} (h : rows.foldlM (submit t g) b = some b')
    (e : b.facts[i]? = some p) : b'.facts[i]? = some p := by
  induction rows generalizing b with
  | nil => cases h; exact e
  | cons r rs ih =>
    rw [List.foldlM_cons] at h
    cases step : submit t g b r with
    | none => rw [step] at h; contradiction
    | some next =>
      rw [step] at h
      apply ih (b := next) h
      unfold submit at step
      split at step
      · split at step
        · contradiction
        · cases step; exact e
      split at step
      · contradiction
      split at step
      · cases step
        obtain ⟨l, eq⟩ := Array.getElem?_eq_some_iff.mp e
        simp only [Array.getElem?_push_lt l, eq]
      contradiction

end OathKernel
