import Oath.Wasm.LLVM.Optimized.Source

/- A vector choice extends the valuation once per lane. Each extension must
   preserve the previous choices, the suspended frame and the entire
   canonical input. The resumed v128 is exactly the word chosen by Step. -/
namespace Oath.Wasm.LLVM.Optimized
open BIR.Generic (FP Produced)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def Q.answers (i : Nat) : Q :=
  ⟨.reply .f32 (i+3),.reply .f32 (i+2),.reply .f32 (i+1),.reply .f32 i⟩

def Q.facts (x : Q) (i : Nat) : Facts :=
  [.produced .f32 x.a (i+3),.produced .f32 x.b (i+2),.produced .f32 x.c (i+1),.produced .f32 x.d i]

def Q.free (x : Q) (u : W) (Γ : Facts) (i j : Nat) :=
  Γ.all (Fact.fresh i) && u.fresh i && x.raw.fresh i && (x.atLane j).fresh i

def Q.space (x : Q) (u : W) (Γ : Facts) (i : Nat) :=
  x.ok && x.free u Γ i 3 && x.free u (.produced .f32 x.d i::Γ) (i+1) 2 &&
    x.free u (.produced .f32 x.c (i+1)::.produced .f32 x.d i::Γ) (i+2) 1 &&
    x.free u ((x.facts i).tail ++ Γ) (i+3) 0

def assign (ρ : Env) (i a j : Nat) := E.extend ρ i (laneBits 32 a j)

theorem Q.assignOne {x : Q} {u : W} {Γ : Facts} {ρ : Env} {i j a : Nat}
    (h : x.ok) (ok : TrueAt Γ ρ) (choice : Productions .f32 .v128 (x.raw.eval ρ) a)
    (free : x.free u Γ i j) (lt : j < 4) :
    TrueAt (.produced .f32 (x.atLane j) i::Γ) (assign ρ i a j) ∧
      u.cursor (assign ρ i a j) = u.cursor ρ ∧
      Productions .f32 .v128 (x.raw.eval (assign ρ i a j)) a := by
  simp only [Q.free,Bool.and_eq_true_iff] at free
  obtain ⟨⟨⟨old,machine⟩,raw⟩,lane⟩ := free
  have picked : Produced .f32 (laneBits 32 (x.raw.eval ρ) j) (laneBits 32 a j) := choice.2 j lt
  rw [Q.lane ρ h j lt] at picked
  refine ⟨ok.extend old lane (Nat.mod_lt _ (by decide)) picked,W.stable _ _ _ machine,?_⟩
  rw [assign,E.stable _ _ _ raw]
  exact choice

theorem Q.reassemble (ρ : Env) (i a : Nat) (bound : a < 2^128) :
    let σ := assign (assign (assign (assign ρ i a 3) (i+1) a 2) (i+2) a 1) (i+3) a 0
    (answers i).raw.eval σ = a := by
  intro σ
  have ok : (answers i).ok := by
    simp only [ok,answers,E.hi]
    decide
  have lanes : ∀ j, j < 4 → ((answers i).atLane j).eval σ = laneBits 32 a j := by
    have a1 : i+1 ≠ i := Nat.succ_ne_self _
    have a2 : i+2 ≠ i := Ne.symm (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
    have a3 : i+3 ≠ i := Ne.symm (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
    have b2 : i+2 ≠ i+1 := Nat.succ_ne_self _
    have b3 : i+3 ≠ i+1 := fun e => a2 (Nat.succ.inj e)
    have c3 : i+3 ≠ i+2 := Nat.succ_ne_self _
    apply four <;>
      simp only [answers,atLane,σ,assign,E.eval,E.extend,FP.width,laneBits,
        a1,a2,a3,b2,b3,c3,ite_false,ite_true,Nat.mod_mod]
  have eq := low_ext 128 ((answers i).raw.eval σ) a fun j hj => by
    have k : j/32 < 4 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
    have point := (Q.lane σ ok _ k).trans (lanes _ k)
    have lt := Nat.mod_lt j (by decide : 0 < 32)
    have d := congrArg (fun v => BIR.Generic.digit v (j%32)) point
    simp only [digit_lane _ _ _ lt,Nat.div_add_mod] at d
    exact d
  rwa [Nat.mod_eq_of_lt (packed σ ok).2,Nat.mod_eq_of_lt bound] at eq

theorem Q.extend {x : Q} {u : W} {Γ : Facts} {ρ : Env} {i a : Nat}
    (h : x.space u Γ i) (ok : TrueAt Γ ρ) (choice : Productions .f32 .v128 (x.raw.eval ρ) a) :
    ∃ σ, σ.arg = ρ.arg ∧ TrueAt (x.facts i ++ Γ) σ ∧
      (u.push ⟨.v128,(answers i).raw⟩).eval σ = (u.cursor ρ).push (word .v128 a) := by
  simp only [space,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨raw,d⟩,c⟩,b⟩,e⟩ := h
  obtain ⟨od,sd,cd⟩ := assignOne raw ok choice d (by decide)
  obtain ⟨oc,sc,cc⟩ := assignOne raw od cd c (by decide)
  obtain ⟨ob,sb,cb⟩ := assignOne raw oc cc b (by decide)
  obtain ⟨oa,sa,_⟩ := assignOne raw ob cb e (by decide)
  refine ⟨assign (assign (assign (assign ρ i a 3) (i+1) a 2) (i+2) a 1) (i+3) a 0,rfl,oa,?_⟩
  change (u.cursor _).push (word .v128 ((answers i).raw.eval _)) = _
  rw [sa,sb,sc,sd,reassemble ρ i a choice.1]

def Calc.ready (out : Types) (s : W) (r : Calc) :=
  (r.plan s blank).ready out && match r with
    | .exact _ => true
    | .produce q => q.ok
    | .double d => d.ok

theorem Calc.uniform {out : Types} {s : W} {r : Calc} (h : r.ready out s) (ρ : Env) :
    (r.plan s ρ).ready out := by
  obtain ⟨ok,small⟩ := Bool.and_eq_true_iff.mp h
  cases r with
  | exact v => exact (W.fits out (s.push v) ρ).trans ok
  | double d =>
    refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true (D.packed ρ (x := d) small).2⟩
    have same := callers_uniform (s.frame::s.callers) ρ blank s.store.module s.out [.v128]
    simp only [List.map_cons] at same
    simp only [W.cursor,same]
    exact (Bool.and_eq_true_iff.mp ok).1
  | produce q =>
    refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true (Q.packed ρ (x := q) small).2⟩
    have same := callers_uniform (s.frame::s.callers) ρ blank s.store.module s.out [.v128]
    simp only [List.map_cons] at same
    simp only [W.cursor,same]
    exact (Bool.and_eq_true_iff.mp ok).1

def issueVector (s : W) (k : Nat) (arg : VectorArg) :
    Build fun r : W × Calc => ∀ ρ,
      issue ((s.code (.simd k arg::s.frame.code)).eval ρ) = some (r.2.plan r.1 ρ) := do
  let e ← vectorRule s k arg
  let pre := s.code (.simd k arg::s.frame.code)
  if h : s.store.poisoned = false ∧ (pre.eval blank).typed ∧ e.val.2.ready s.out e.val.1 then
    return ⟨e.val,by
      intro ρ
      have raw : dispatch (pre.eval ρ) = some (e.val.2.plan e.val.1 ρ) := by
        have healthy : (pre.eval ρ).store.poisoned = false := h.1
        rw [dispatch,healthy]
        exact e.property ρ
      change issue (pre.eval ρ) = _
      rw [issue,ite_eq_left ((pre.uniform ρ blank).trans h.2.1)]
      exact Option.filter_eq_some_iff.mpr ⟨raw,Calc.uniform h.2.2 ρ⟩⟩
  else none

end Oath.Wasm.LLVM.Optimized
