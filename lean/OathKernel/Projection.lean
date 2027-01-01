import OathKernel.Accounting

/- A checked derivation of A(R) ⊢ B factors through ∃ R.A(R) if B omits R.
   The dictionary is fixed. Each client separately pins its own end points.
   Only the second proof uses the original instruction prefix. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000

variable {d : Den} {ω : Relations} {t v : Table} {a b h i j z : Nat}
  {rs defs : List Row} {g : Grants} {book : Book}

theorem projection (m : Model ω t d) (hidden : hd t h = .hide a i)
    (free : absent t b i) : Entails d a b ↔ Entails d h b := by
  constructor
  · intro p ρ q
    rw [m.atHead hidden] at q
    obtain ⟨R, q⟩ := q
    rw [← m.stable free ρ R]
    exact p _ q
  · intro p ρ q
    apply p
    rw [m.atHead hidden]
    refine Exists.intro (ρ.2 i) ?_
    rwa [rel_same]

def leftRows (a h i : Nat) : List Row :=
  [{op := 33, a := a, b := a}, {op := 56, a := a, b := h, e := i}, {op := 31, a := 1}]

def openRow (h b i j : Nat) : Row := {op := 57, a := h, b := b, c := j, e := i}

def closeRow (j : Nat) : Row := {op := 31, a := j}

def goal (t : Table) (g : Grants) (a b sub : Nat) : Request := ⟨t, g, a, b, sub⟩

theorem left_project (src : formula t a = true) (hidden : hd t h = .hide a i)
    (sub : Nat) : verify (goal t g a h sub) (leftRows a h i) = some 0 := by
  have f : formula t h = true := by rw [formula, hidden]
  rw [← forward_eq]
  simp [forward, goal, leftRows, readNodes, feed, submit, infer, nullary, unary, src, f,
    finish, hidden]

theorem right_project (hidden : hd v h = .hide a i) (free : absent v b i)
    (dst : formula v b = true) (has : book.facts[j]? = some ⟨a,b,z⟩) :
    submit v g book (openRow h b i j) =
      some {book with facts := book.facts.push ⟨h,b,z⟩} := by
  have f : formula v h = true := by rw [formula, hidden]
  simp [submit, infer, unary, openRow, has, hidden, free, f, dst]

theorem fold_facts (log : rs.foldlM (submit t g) ({} : Book) = some book) :
    book.facts.size ≤ rs.length := by
  have count := book_count log
  rw [show Book.size {} = 0 from rfl, Nat.zero_add] at count
  rw [← count]
  exact Nat.le_add_left _ _

def actions (rs : List Row) := ∀ r ∈ rs, 20 ≤ r.op

theorem append_defs (read : readNodes t defs = some (v, [])) (rest : actions rs) :
    readNodes t (defs ++ rs) = some (v, rs) := by
  induction defs generalizing t with
  | nil =>
    cases read
    cases rs with
    | nil => rfl
    | cons r rs =>
      have ge := rest r List.mem_cons_self
      have neq (i : Nat) (lt : i < 20) : r.op ≠ i := Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ge))
      rw [List.nil_append, readNodes, ite_eq_right]
      simp only [not_or]
      exact ⟨Nat.not_lt_of_le (Nat.le_trans (by decide) ge), neq _ (by decide), neq _ (by decide)⟩
  | cons r defs ih =>
    rw [readNodes] at read
    rw [List.cons_append, readNodes]
    split at read
    next lt =>
      rw [ite_eq_left lt]
      dsimp only at read ⊢
      split at read
      next ok =>
        rw [ite_eq_left ok]
        exact ih read
      contradiction
    cases read

theorem keep_cell (read : readNodes t defs = some (v, [])) (lt : a < t.size) :
    peek v a = peek t a := by
  induction defs generalizing t with
  | nil => cases read; rfl
  | cons r defs ih =>
    rw [readNodes] at read
    split at read
    · dsimp only at read
      split at read
      · exact (ih read (by rw [add, Array.size_push]; exact Nat.lt_succ_of_lt lt)).trans
          (old_peek (Nat.ne_of_lt lt))
      contradiction
    cases read

theorem project_log (read : readNodes t defs = some (v, [])) (ops : actions rs)
    (log : rs.foldlM (submit v g) ({} : Book) = some book)
    (has : book.facts[j]? = some ⟨a,b,z⟩)
    (hidden : hd t h = .hide a i) (free : absent t b i) (dst : formula t b = true)
    (sub : Nat) :
    verify (goal t g h b sub)
      (defs ++ (rs ++ [openRow h b i j, closeRow book.facts.size])) = some z := by
  have rest : actions (rs ++ [openRow h b i j, closeRow book.facts.size]) := by
    intro r mem
    rcases List.mem_append.mp mem with l | r
    · exact ops _ l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with rfl | rfl <;> exact of_decide_eq_true rfl
  have f : formula t h = true := by rw [formula, hidden]
  have h' : hd v h = .hide a i := by rw [hd, keep_cell read (formula_lt f)]; exact hidden
  have dst' : formula v b = true := by
    rw [formula, hd, keep_cell read (formula_lt dst)]
    exact dst
  have free' : absent v b i := by
    rw [absent, fr, keep_cell read (formula_lt dst)]
    exact free
  rw [← forward_eq, forward, goal]
  simp only [append_defs read rest]
  rw [show rs ++ [openRow h b i j, closeRow book.facts.size] =
    (rs ++ [openRow h b i j]) ++ [closeRow book.facts.size] by rw [List.append_assoc]; rfl,
    feed_append, checked_prefix, log]
  simp [right_project h' free' dst' has, finish, closeRow]

theorem project_bytes {pl pr : List Row} {s : Nat}
    (ls : load pl = some (goal t g a h s)) (rs' : load pr = some (goal t g h b s))
    (smallL : Small pl) (smallR : Small pr) (smallD : Small defs) (smallA : Small rs)
    (words : a < 65536 ∧ b < 65536 ∧ h < 65536 ∧ i < 64)
    (read : readNodes t defs = some (v, [])) (ops : actions rs)
    (log : rs.foldlM (submit v g) ({} : Book) = some book)
    (has : book.facts[j]? = some ⟨a,b,z⟩) (hidden : hd t h = .hide a i) (free : absent t b i)
    (fits : pl.length + 3 ≤ cap ∧ pr.length + (defs.length + (rs.length + 2)) ≤ cap) :
    ∃ l r, l.length = 3 ∧ r.length = defs.length + (rs.length + 2) ∧
      run (pl.length + l.length) (statement pl) (certificate pl l) = some 0 ∧
      run (pr.length + r.length) (statement pr) (certificate pr r) = some z := by
  have src : formula t a = true := (load_total ls).1.domain
  have dst : formula t b = true := (load_total rs').1.observation
  have short : book.facts.size < 65536 :=
    Nat.lt_succ_of_le (Nat.le_trans (fold_facts log) (Nat.le_trans
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))) fits.2))
  obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp has
  have old := Nat.lt_trans index short
  obtain ⟨ha,hb,hh,hi⟩ := words
  have sv := Nat.lt_trans hi (by decide : 64 < 65536)
  let l := leftRows a h i
  let r := defs ++ (rs ++ [openRow h b i j, closeRow book.facts.size])
  have len : r.length = defs.length + (rs.length + 2) := by simp [r]
  have sml : Small l := by
    intro x hx
    simp only [l, leftRows, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [Row.small, ha, hh, sv]
  have smr : Small r := by
    intro x hx
    rcases List.mem_append.mp hx with d | u
    · exact smallD _ d
    rcases List.mem_append.mp u with ins | back
    · exact smallA _ ins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at back
    rcases back with rfl|rfl <;> simp [Row.small, openRow, closeRow, hh, hb, sv, old, short]
  refine ⟨l, r, rfl, len, exact_check.mpr ⟨pl, l, _, smallL, sml, rfl, rfl, Nat.le_refl _,
      fits.1, ls, left_project src hidden s⟩,
    exact_check.mpr ⟨pr, r, _, smallR, smr, rfl, rfl, Nat.le_refl _, ?_, rs',
      project_log read ops log has hidden free dst s⟩⟩
  rw [len]
  exact fits.2

end OathKernel
