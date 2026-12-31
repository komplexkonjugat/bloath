import OathKernel.Compile

/- A public formula uses external predicate 0, data input 0, and may
   quantify private predicates. No representation claim requires the
   formula to be valid or have a proof. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {b : Bool} {r n j : Nat} {t v : Table} {rs : List Row} {a : Row}
  {F : Predicate → Predicate}

theorem hide_slot {i : Nat} (e : a.expr = .hide i j) : a.op = 19 ∧ a.b = j := by
  unfold Row.expr at e
  split at e
  · contradiction
  split at e <;> try contradiction
  all_goals split at e <;> try contradiction
  rename_i h _
  exact ⟨h,(Head.hide.inj e).2⟩

theorem Block.one (u : Block 1 t rs v) (start : OneName t 0) : OneName v 0 := by
  induction u with
  | nil => exact start
  | @next t a _ _ ok _ ih =>
    apply ih
    intro i p j e
    by_cases h : i = t.size
    · rw [h,hd,new_peek] at e
      obtain ⟨tag,rfl⟩ := hide_slot e
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ok.names.2.2.2.2 (.inr tag)))
    rw [hd, old_peek h] at e
    exact start _ _ _ e

def InSyntax (r : Nat) (F : Predicate → Predicate) :=
  ∃ rs t i, Block r #[] rs t ∧ formula t i ∧ (∀ j, absent t i j) ∧
    ∀ p x, denotes (semantics rs) i p x ↔ F p x

theorem Native.syntax (h : Native b r n F) : InSyntax r F := by
  obtain ⟨rs,t,i,u,f,fr,_,read⟩ := h.rows
  exact ⟨rs,t,i,u,f,fr,fun p x => read (initial.service p) (initial.env p x)⟩

theorem one_exact (F : Predicate → Predicate) : InSyntax 1 F ↔ Height 1 F := by
  constructor
  · rintro ⟨rs,t,i,u,_,_,ok⟩
    have start : OneName #[] 0 := by
      intro k a j eq
      rw [hd, out_peek (by simp)] at eq
      contradiction
    exact (stack_covers u.models (one_within u.models (u.one start) i).1).congr ok
  exact fun h => (stack_registers h (by decide)).syntax

theorem two_exact (F : Predicate → Predicate) : InSyntax 2 F ↔ ∃ k, Describes k F := by
  constructor
  · rintro ⟨rs,t,i,u,f,_,ok⟩
    exact ⟨_,(table_covered u.models t.size i (formula_lt f) _ (Nat.le_refl _) initial).2.congr ok⟩
  exact fun ⟨_,h⟩ => (two_registers h).syntax

theorem two_needed :
    Native false 2 2 (publicQuery true 1) ∧ ¬InSyntax 1 (publicQuery true 1) :=
  ⟨two_registers (represent_at true 1 .input .input),
    fun h => height_limit 1 ((one_exact _).mp h) zeroPred (fun _ => .rfl)⟩

def setupRows : List Row := [{op := 0}, {op := 7}]
def startTable := add (add #[] .nil) .top
def publicRows (rs : List Row) (i : Nat) := setupRows ++ rs ++ [{op := 17,a := 1,b := i}]

theorem setup_ok (r : Nat) : Block r #[] setupRows startTable := by
  exact .next ⟨.inl (by decide),rfl,by simp [Few],fun _ => by simp [Row.small]⟩
    (.next ⟨.inl (by decide),rfl,by simp [Few],fun _ => by simp [Row.small]⟩ .nil)

theorem public_load {i : Nat} (u : Block r startTable rs t) (f : formula t i) :
    load (publicRows rs i) = some ⟨t,#[],1,i,0⟩ := by
  have a : formula t 1 := by rw [formula, hd, u.keep (by decide)]; rfl
  have e : identify t 0 := by
    rw [identify,value,fv,hd,u.keep (by decide)]
    rfl
  rw [load, publicRows, ((setup_ok r).join u).more]
  simp [readNodes,authorize,a,f,e]

theorem public_size {i : Nat} (u : Block r startTable rs t) (f : formula t i)
    (le : (publicRows rs i).length ≤ cap) : Small (publicRows rs i) := by
  have b := (setup_ok r).join u
  have e : (setupRows ++ rs).length ≤ cap := by
    rw [publicRows, List.length_append] at le
    exact Nat.le_trans (Nat.le_add_right ..) le
  have c : t.size ≤ cap := by rw [b.size,Array.size_empty,Nat.zero_add]; exact e
  have word := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (formula_lt f)) c)
  intro a ha
  rcases List.mem_append.mp ha with m|m
  · exact b.small (by rw [Array.size_empty,Nat.zero_add]; exact e) _ m
  have eq := List.mem_singleton.mp m
  subst a
  change i < 65536 at word
  simp [Row.small, word]

theorem Native.pin (h : Native b r n F) :
    ∃ rs t i, Block r startTable rs t ∧ Limited b [] n t i ∧ (∀ j, absent t i j) ∧
      load (publicRows rs i) = some ⟨t,#[],1,i,0⟩ ∧
      (∀ ω ρ, (semantics (publicRows rs i) ω i ρ).2 ↔ F (ω 0) (reg false ρ)) ∧
      ((publicRows rs i).length ≤ cap →
        decode (statement (publicRows rs i)) = some (publicRows rs i)) := by
  obtain ⟨rs,t,i,u,p⟩ := h startTable
  have f := p.now.typed
  have e := public_load u f
  exact ⟨rs,t,i,u,p.now.rank,fun _ => p.now.scope _ (by simp),e,
    fun ω => p.now.reads (semantics_model e ω).1,
    fun le => framing.mpr ⟨public_size u f le,rfl⟩⟩

end OathKernel
