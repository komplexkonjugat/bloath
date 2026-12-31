import OathKernel.Registers

/- Rank-preserving construction of ordinary expression rows for every
   classified code, including its default cases on malformed inputs. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

variable {b : Bool} {r n j : Nat} {vs : List Nat} {c : Tree}

theorem Form.older (s : Slots b r n (j::vs)) {f : Env → Tree} (p : Val r f) :
    Form r b (j::vs) n (fun ω ρ => lookup ω ρ.2 vs (f ρ)) := by
  cases vs with
  | nil => exact .external p
  | cons i vs =>
    have mem : i ∈ j::i::vs := .tail _ List.mem_cons_self
    exact .probe p mem (s.small _ mem) s.cap

theorem Form.agree (s : Slots b r n (j::vs)) :
    Form r b (j::vs) n (fun ω ρ => Extends (lookup ω ρ.2 vs) (ρ.2 j)) := by
  have f := Val.reg (r := r) false
  have h := Form.read s ((Val.constant (key 1)).pair f)
  apply ((h.iff (Form.older s f)).all false).congr
  intro ω ρ
  simp only [reg_self]; rfl

def RelativeEval (b : Bool) (n : Nat) (vs : List Nat) (c : Tree) : Relative :=
  fun ω v => evaluate b c n (localScope b ω v vs)

def BuildsCode (b : Bool) (r : Nat) (c : Tree) :=
  ∀ n vs, Slots b r n vs → Compiles b r n vs (RelativeEval b n vs c)

theorem BuildsCode.down (h : BuildsCode b r c) (s : Slots b r n vs) :
    Compiles b r n vs (fun ω v => enterAt b (evaluate b c) n (localScope b ω v vs)) := by
  cases n with
  | zero => exact Compiles.bot
  | succ n =>
    obtain ⟨j,lt,a,t⟩ := s.next
    intro i
    apply (((Form.agree t).and (h _ _ t i)).hide lt s.cap).congr
    intro ω ρ
    have own (q : Predicate) : updateVar ρ.2 j q j = q := by simp [updateVar]
    simp only [RelativeEval, enterAt, bindRel, reg, lookup_free _ _ a, own, scope_add _ _ a,
      scope_current]

theorem BuildsCode.up (h : BuildsCode b r c) (s : Slots b r n vs) :
    Compiles b r n vs (fun ω v => leaveAt c (evaluate b c) n (localScope b ω v vs)) := by
  cases vs with
  | nil => exact Compiles.bot
  | cons j vs =>
    cases b
    · exact Compiles.bot
    exact fun i => (h _ _ s.prev.2 i).pop s.prev.1

theorem builds_code (b : Bool) (r : Nat) (c : Tree) : BuildsCode b r c := by
  induction c using classify.induct with
  | case1 => exact fun _ _ _ => Compiles.bot
  | case2 op =>
    intro n vs s
    have tag (a : Nat) := Compiles.test (b := b) (r := r) (n := n) (vs := vs) op (key a)
    apply (((tag 0).and .equal).or ((tag 1).and (.read s))).congr
    intro ω v x
    rw [RelativeEval, evaluate, scope_current]
    rfl
  | case3 op a d ih₁ ih₂ =>
    intro n vs s
    have tag (z : Nat) := Compiles.test (b := b) (r := r) (n := n) (vs := vs) op (key z)
    have l := ih₁ n vs s
    have u := ih₂ n vs s
    have ret := (tag 7).and (ih₁.up s)
    have rest := ((tag 5).and (u.pull a)).or ((tag 6).and (ih₁.down s))
    have out := ((tag 0).and (l.and u)).or (((tag 1).and (l.or u)).or
      (((tag 2).and (l.imp u)).or (((tag 3).and l.all).or (((tag 4).and l.ex).or rest))))
    exact out.or ret

def Native (b : Bool) (r n : Nat) (F : Predicate → Predicate) :=
  Form r b [] n (fun ω ρ => F (ω 0) (reg false ρ))

variable {F : Predicate → Predicate}

theorem two_registers (h : Describes n F) : Native false 2 n F := by
  obtain ⟨a,ok⟩ := (base_slice ..).mpr h
  have s : Slots false 2 n [] :=
    ⟨by decide,fun _ e => by contradiction,by intro; contradiction, fun _ => rfl⟩
  exact (builds_code false 2 a n [] s false).congr (fun _ _ => ok _ _)

theorem stack_registers (h : Height n F) (le : n ≤ 64) : Native true n n F := by
  obtain ⟨a,ok⟩ := h
  have s : Slots true n n [] :=
    ⟨le,fun _ e => by contradiction,fun _ => rfl, by intro; contradiction⟩
  exact (builds_code true n a n [] s false).congr (fun _ _ => ok _ _)

theorem Block.models {t : Table} {rs : List Row} (h : Block r #[] rs t) (ω : Relations) :
    Model ω t (semantics rs ω) := by
  have e := h.more []
  rw [List.append_nil,readNodes] at e
  exact (interpret_model (empty_model ω) e).1

theorem Native.rows (h : Native b r n F) :
    ∃ rs t i, Block r #[] rs t ∧ formula t i ∧ (∀ j, absent t i j) ∧ Limited b [] n t i ∧
      ∀ ω ρ, (semantics rs ω i ρ).2 ↔ F (ω 0) (reg false ρ) := by
  obtain ⟨rs,t,i,u,v⟩ := h #[]
  exact ⟨rs,t,i,u,v.now.typed,fun _ => v.now.scope _ (by simp),v.now.rank,
    fun ω => v.now.reads (u.models ω)⟩

theorem native_depth (h : Native false r n F) : Describes n F := by
  obtain ⟨rs,t,i,u,f,_,rank,read⟩ := h.rows
  exact (table_covered u.models t.size i (formula_lt f) n (rank _) initial).2.congr
    (fun p x => read (initial.service p) (initial.env p x))

theorem native_height (h : Native true r n F) : Height n F := by
  obtain ⟨rs,t,i,u,_,_,rank,read⟩ := h.rows
  exact (stack_covers u.models rank).congr (fun p x => read (initial.service p) (initial.env p x))

theorem depth_exact (n : Nat) (F : Predicate → Predicate) :
    Describes n F ↔ Native false 2 n F := ⟨two_registers,native_depth⟩

theorem height_exact (le : n ≤ 64) (F : Predicate → Predicate) :
    Height n F ↔ Native true n n F := ⟨fun h => stack_registers h le,native_height⟩

end OathKernel
