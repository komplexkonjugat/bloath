import OathKernel.Induction

/- The statement owns the entire expression prefix, the identities of
   the approved contracts, and the domain, observation and subject slots. -/
namespace OathKernel

set_option backward.match.sparseCases false

def Row.expr (r : Row) : Head :=
  if r.e ≠ 0 ∨ r.f ≠ 0 then .bad
  else match r.op with
  | 0 => if r.a = 0 ∧ r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .nil else .bad
  | 1 => if r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .var r.a else .bad
  | 2 => if r.c = 0 ∧ r.d = 0 then .fork r.a r.b else .bad
  | 3 => if r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .left r.a else .bad
  | 4 => if r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .right r.a else .bad
  | 5 => if r.d = 0 then .sel r.a r.b r.c else .bad
  | 6 => .fold r.a r.b r.c r.d
  | 7 => if r.a = 0 ∧ r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .top else .bad
  | 8 => if r.a = 0 ∧ r.b = 0 ∧ r.c = 0 ∧ r.d = 0 then .bot else .bad
  | 9 => if r.c = 0 ∧ r.d = 0 then .eq r.a r.b else .bad
  | 10 => if r.c = 0 ∧ r.d = 0 then .conj r.a r.b else .bad
  | 11 => if r.c = 0 ∧ r.d = 0 then .disj r.a r.b else .bad
  | 12 => if r.c = 0 ∧ r.d = 0 then .imp r.a r.b else .bad
  | 13 => if r.c = 0 ∧ r.d = 0 then .all r.a r.b else .bad
  | 14 => if r.c = 0 ∧ r.d = 0 then .ex r.a r.b else .bad
  | 15 => if r.c = 0 ∧ r.d = 0 then .atom r.a r.b else .bad
  | 18 => if r.c = 0 ∧ r.d = 0 then .probe r.a r.b else .bad
  | 19 => if r.c = 0 ∧ r.d = 0 then .hide r.a r.b else .bad
  | _ => .bad

def readNodes (t : Table) : List Row → Option (Table × List Row)
  | [] => some (t, [])
  | r :: rs =>
    if r.op < 16 ∨ r.op = 18 ∨ r.op = 19 then
      let h := r.expr
      if arity t h then readNodes (add t h) rs else none
    else some (t, r :: rs)

structure Grant where
  statement : Nat
  identity : Nat
  deriving DecidableEq

abbrev Grants := Array Grant

structure Request where
  nodes : Table
  grants : Grants
  domain : Nat
  observation : Nat
  subject : Nat

def identify (t : Table) (i : Nat) := value t i && decide (fv t i = 0)

def authorize (t : Table) (g : Grants) : List Row → Option Request
  | [] => none
  | r :: rs =>
    if r.d = 0 ∧ r.e = 0 ∧ r.f = 0 ∧ formula t r.a = true then
      if r.op = 16 ∧ g.size < 64 ∧ identify t r.b = true ∧ r.c = 0 then
        authorize t (g.push ⟨r.a, r.b⟩) rs
      else if r.op = 17 ∧ formula t r.b = true ∧ identify t r.c = true ∧ rs.isEmpty = true
        then some ⟨t, g, r.a, r.b, r.c⟩
      else none
    else none

def load (pin : List Row) : Option Request :=
  match readNodes #[] pin with
  | none => none
  | some (t, rs) => authorize t #[] rs

structure Scoped (s : Request) : Prop where
  domain : formula s.nodes s.domain = true
  observation : formula s.nodes s.observation = true
  subject : identify s.nodes s.subject = true
  size : s.grants.size ≤ 64
  valid : ∀ g ∈ s.grants, formula s.nodes g.statement = true ∧ identify s.nodes g.identity = true

def Agrees (d v : Den) (n : Nat) := ∀ i, i < n → d i = v i

variable {ω : Relations} {t t' : Table} {rs tail : List Row} {d v : Den}
  {g : Grants} {s : Request}

theorem read_extends (m : Model ω t d) (h : readNodes t rs = some (t', tail)) :
    ∃ v, Model ω t' v ∧ Agrees d v t.size := by
  induction rs generalizing t d with
  | nil =>
    simp only [readNodes, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨d, m, fun _ _ => rfl⟩
  | cons r rs ih =>
    rw [readNodes] at h
    split at h
    · dsimp only at h
      split at h
      next p =>
        obtain ⟨w, mw, agree⟩ := ih (m.grow p) h
        refine ⟨w, mw, ?_⟩
        intro i lt
        exact (extend_old lt).symm.trans (agree i (by rw [add, Array.size_push]; exact Nat.lt_succ_of_lt lt))
      contradiction
    · cases h; exact ⟨d, m, fun _ _ => rfl⟩

theorem authorize_scoped (size : g.size ≤ 64)
    (valid : ∀ a ∈ g, formula t a.statement = true ∧ identify t a.identity = true)
    (h : authorize t g rs = some s) : Scoped s ∧ s.nodes = t := by
  induction rs generalizing g with
  | nil => contradiction
  | cons r rs ih =>
    rw [authorize] at h
    split at h
    next a =>
      split at h
      next b =>
        apply ih _ _ h
        · rw [Array.size_push]; exact b.2.1
        · intro e he
          rcases Array.mem_push.mp he with old | rfl
          · exact valid e old
          · exact ⟨a.2.2.2, b.2.2.1⟩
      split at h
      next b =>
        cases h
        exact ⟨⟨a.2.2.2, b.2.1, b.2.2.1, size, valid⟩, rfl⟩
      contradiction
    contradiction

theorem load_total (h : load rs = some s) :
    Scoped s ∧ ∀ ω, ∃ d, Model ω s.nodes d := by
  unfold load at h
  split at h
  · contradiction
  next t suffix p =>
    obtain ⟨scope, eq⟩ := authorize_scoped (g := #[]) (by decide) (by simp) h
    refine ⟨scope, fun ω => ?_⟩
    rw [eq]
    obtain ⟨w, mw, _⟩ := read_extends (empty_model ω) p
    exact ⟨w, mw⟩

theorem model_unique (m : Model ω t d) (n : Model ω t v) : d = v := by
  have all : ∀ k, Agrees d v k := by
    intro k
    induction k with
    | zero => intro i h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro i lt
      have le := Nat.le_of_lt_succ lt
      exact (m.eval i).trans ((meaning_congr (m.ordered i)
        (fun j hj => ih j (Nat.lt_of_lt_of_le hj le))).trans (n.eval i).symm)
  funext i
  exact all (i+1) i (Nat.lt_succ_self _)

def Requires (d : Den) (gs : Grants) (mask : Nat) :=
  ∀ k g, hit mask k = true → gs[k]? = some g → ∀ ρ, (d g.statement ρ).2

def Valid (s : Request) (mask : Nat) :=
  ∀ ω d, Model ω s.nodes d → Requires d s.grants mask → Entails d s.domain s.observation

theorem requires_extend (a : Agrees d v s.nodes.size) (scope : Scoped s)
    (h : Requires d s.grants used) : Requires v s.grants used := by
  intro k b e f ρ
  have bound := formula_lt (scope.valid b (Array.mem_of_getElem? f)).1
  rw [← a _ bound]
  exact h k b e f ρ

theorem closed_entails (p : Valid s 0) (m : Model ω s.nodes d) :
    Entails d s.domain s.observation := by
  apply p _ _ m
  intro k _ h
  rw [hit_zero] at h
  contradiction

end OathKernel
