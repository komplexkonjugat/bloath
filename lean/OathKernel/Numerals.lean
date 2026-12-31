import OathKernel.Majorant
import OathKernel.Specialize

/- The generated input, not its value, pays one row per successor.
   The seed of a single fold on fork nil nil binds the numeral at the
   input of a fixed program. The program itself is built only once. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {t v w : Table} {rs ss : List Row} {i j k : Nat} {ω : Relations} {d : Den}
  {F : Tree → Tree} {f : Nat → Nat}

theorem Holds.zero (e : hd t i = .nil) : Holds t i (fun _ => .nil) := by
  constructor
  · rw [value,e]
  intro v rs ω d later m ρ
  rw [m.atHead (head_mono later.read e)]
  rfl

theorem append_numeral (empty : hd t 1 = .nil) (n : Nat) :
    ∃ rs v i, Writes t rs v ∧ rs.length = n ∧ Holds v i (fun _ => units n) := by
  induction n with
  | zero => exact ⟨[],t,1,.nil,rfl,Holds.zero empty⟩
  | succ n ih =>
    obtain ⟨rs,v,i,b,len,p⟩ := ih
    have z := (Holds.zero empty).later b
    let r : Row := {op := 2,a := 1,b := i}
    have ok : arity v r.expr = true := Bool.and_eq_true_iff.mpr ⟨z.data,p.data⟩
    have ext : Writes v [r] (add v r.expr) := .push (.inr (.inr (.inl rfl))) (of_decide_eq_true rfl)
      ok (fun fit => by simp [r,Row.small,small_slot p fit]) .nil
    refine ⟨_,_,v.size,b.join ext,by rw [List.length_append,len]; rfl,?_,?_⟩
    · rw [value,hd,new_peek]; rfl
    intro w ss ω d later m ρ
    rw [latest later m]
    change Tree.fork (d 1 ρ).1 (d i ρ).1 = _
    rw [z.eval (ext.join later) m,p.eval (ext.join later) m]
    rfl

theorem apply_numeral (empty : hd t 1 = .nil)
    (one : Holds t j (fun _ => highBit))
    (prog : Holds t k (fun ρ => F (ρ.1 0).right.right)) (n : Nat) :
    ∃ rs v i, Writes t rs v ∧ rs.length = n+1 ∧ Holds v i (fun _ => F (units n)) := by
  obtain ⟨rs,v,i,b,len,p⟩ := append_numeral empty n
  have flag := one.later b
  have step := prog.later b
  let r : Row := {op := 6,a := j,b := i,c := k}
  have ok : arity v r.expr = true := by
    change (value v j && value v i && value v k && decide (0 < 64)) = true
    rw [flag.data,p.data,step.data]; rfl
  have ext : Writes v [r] (add v r.expr) :=
    .push (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))) (of_decide_eq_true rfl) ok
      (fun fit => by simp [r,Row.small,small_slot p fit,small_slot flag fit,small_slot step fit]) .nil
  refine ⟨_,_,v.size,b.join ext,by rw [List.length_append,len]; rfl,?_,?_⟩
  · rw [value,hd,new_peek]; rfl
  intro w ss ω d later m ρ
  rw [latest later m]
  change Tree.fold (d i ρ).1 (fun a => (d k (set ρ 0 a)).1) (d j ρ).1 = _
  rw [flag.eval (ext.join later) m,p.eval (ext.join later) m]
  change (d k (set ρ 0 (.fork highBit (.fork (units n) (units n))))).1 = _
  exact step.eval (ext.join later) m _

theorem numerical_family (h : Numeric f) :
    ∃ c, ∀ n : Nat, ∃ rs v i, Writes drainBase rs v ∧ rs.length = n+c ∧
      Holds v i (fun _ => units (f n)) := by
  obtain ⟨F,expr,spec⟩ := primitive_expr h
  obtain ⟨ps,u,j,l,flag⟩ := built_fork built_zero built_zero drainBase
  obtain ⟨qs,t,k,b,prog⟩ := expr _ (built_right (built_right built_input)) u
  have base := l.join b
  have empty : hd t 1 = .nil := head_mono base.read (p := .nil) (i := 1) rfl
  refine ⟨(ps++qs).length+1,?_⟩
  intro n
  obtain ⟨rs,v,i,a,len,p⟩ := apply_numeral empty (flag.later b) prog n
  have e : F (units n) = units (f n) := spec n
  rw [e] at p
  exact ⟨_,_,i,base.join a,by rw [List.length_append,len,Nat.add_left_comm],p⟩

theorem Holds.final {g : Env → Tree} (p : Holds t i g)
    (read : readNodes #[] rs = some (t,[])) (later : readNodes t ss = some (v,[]))
    (m : Model ω v d) (ρ : Env) : (d i ρ).1 = g ρ := by
  obtain ⟨u,n,_⟩ := read_extends (empty_model ω) read
  obtain ⟨_,q,e⟩ := read_extends n later
  rw [model_unique m q,← e i (value_lt p.data)]
  exact p.eval .nil n ρ

end OathKernel
